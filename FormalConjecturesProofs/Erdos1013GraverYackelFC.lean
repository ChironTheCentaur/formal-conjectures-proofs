/-
Copyright 2026 The Formal Conjectures Authors.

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

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Erdős Problem 1013: the Graver–Yackel lower bound for `h₃(k)`

`h3 k` is the least `n` such that some triangle-free graph on `n` vertices has chromatic number
`k`. We prove `erdos_1013.variants.graver_yackel`:
`h₃(k) ≥ c · (log k / log log k) · k²` for all large `k` (with `c = 1/121`).

In fact we prove the stronger `k² log k ≤ 121 · h₃(k)`. Route:

* **Nonemptiness.** Mycielski's construction gives, for every `k ≥ 1`, a triangle-free graph of
  chromatic number exactly `k`, so `h3 k` is attained (`h3_mem`).
* **Independent sets.** A Shearer-type weight argument (`shearer`): in a triangle-free graph,
  every vertex set `S` contains an independent set of size at least `∑_{u ∈ S} w(deg_S u)` with
  `w d = H_{d+1} / (2(d+1))`. The weight satisfies the discrete convexity and local inequality
  `(d+1) w d ≤ 1 + d(d-1)(w(d-1) - w d)` that make the deletion-averaging step work.
  Combined with the neighbourhood of a max-degree vertex this gives `α ≥ √(log s/8) · √m`
  for `m > s` vertices (`indep_large`).
* **Colouring.** Greedy extraction of those independent sets gives
  `χ ≤ s + (2/β) √n` (`colorsWith_sqrt`); with `s = n^{1/3}` this is `χ ≤ 11 √(n / log n)`
  (`chi_sq_log_le`).

References: J. E. Graver and J. Yackel, *Some graph theoretic results associated with Ramsey's
theorem*, J. Combin. Theory 4 (1968); J. B. Shearer, *A note on the independence number of
triangle-free graphs*, Discrete Math. 46 (1983), and *II*, J. Combin. Theory Ser. B 53 (1991);
J. Mycielski, *Sur le coloriage des graphs*, Colloq. Math. 3 (1955).
-/

@[expose] public section

open SimpleGraph Finset Filter Asymptotics

namespace Erdos1013


section Mycielski

variable {V : Type*} (G : SimpleGraph V)

/-- The relation generating the Mycielskian on `Option (V ⊕ V)`:
`some (inl v)` is the copy of `v`, `some (inr v)` its shadow, `none` the apex. -/
def mycRel : Option (V ⊕ V) → Option (V ⊕ V) → Prop
  | some (Sum.inl a), some (Sum.inl b) => G.Adj a b
  | some (Sum.inl a), some (Sum.inr b) => G.Adj a b
  | none, some (Sum.inr _) => True
  | _, _ => False

/-- The Mycielskian of `G`. -/
def myc : SimpleGraph (Option (V ⊕ V)) := SimpleGraph.fromRel (mycRel G)

variable {G}

@[simp] lemma myc_ll (a b : V) : (myc G).Adj (some (.inl a)) (some (.inl b)) ↔ G.Adj a b := by
  simp only [myc, fromRel_adj, mycRel, ne_eq, Option.some.injEq, Sum.inl.injEq]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact h.symm
  · intro h; exact ⟨fun e => h.ne e, Or.inl h⟩

@[simp] lemma myc_lr (a b : V) : (myc G).Adj (some (.inl a)) (some (.inr b)) ↔ G.Adj a b := by
  simp [myc, mycRel]

@[simp] lemma myc_rl (a b : V) : (myc G).Adj (some (.inr a)) (some (.inl b)) ↔ G.Adj b a := by
  simp [myc, mycRel]

@[simp] lemma myc_rr (a b : V) : ¬ (myc G).Adj (some (.inr a)) (some (.inr b)) := by
  simp [myc, mycRel]

@[simp] lemma myc_nr (b : V) : (myc G).Adj none (some (.inr b)) := by
  simp [myc, mycRel]

@[simp] lemma myc_rn (b : V) : (myc G).Adj (some (.inr b)) none := by
  simp [myc, mycRel]

@[simp] lemma myc_nl (b : V) : ¬ (myc G).Adj none (some (.inl b)) := by
  simp [myc, mycRel]

@[simp] lemma myc_ln (b : V) : ¬ (myc G).Adj (some (.inl b)) none := by
  simp [myc, mycRel]

@[simp] lemma myc_nn : ¬ (myc G).Adj none none := by
  simp [myc]

lemma cliqueFree_three_iff' {W : Type*} (H : SimpleGraph W) :
    H.CliqueFree 3 ↔ ∀ a b c, H.Adj a b → H.Adj a c → H.Adj b c → False := by
  classical
  constructor
  · intro h a b c hab hac hbc
    exact h {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  · intro h s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    exact h a b c hab hac hbc

lemma myc_cliqueFree (hG : G.CliqueFree 3) : (myc G).CliqueFree 3 := by
  rw [cliqueFree_three_iff'] at hG ⊢
  intro a b c hab hac hbc
  rcases a with _ | a | a <;> rcases b with _ | b | b <;> rcases c with _ | c | c <;>
    simp_all
  all_goals solve_by_elim (maxDepth := 8) [SimpleGraph.Adj.symm]

lemma myc_colorable {k : ℕ} (h : G.Colorable k) : (myc G).Colorable (k + 1) := by
  obtain ⟨C⟩ := h
  refine ⟨Coloring.mk (fun x => match x with
    | none => Fin.last k
    | some (.inl v) => (C v).castSucc
    | some (.inr v) => (C v).castSucc) ?_⟩
  intro x y hxy
  rcases x with _ | x | x <;> rcases y with _ | y | y <;> simp_all [Fin.castSucc_ne_last,
    (Fin.castSucc_ne_last _).symm]
  all_goals first
    | exact C.valid hxy
    | exact C.valid hxy.symm

lemma colorable_of_myc {k : ℕ} (h : (myc G).Colorable (k + 1)) : G.Colorable k := by
  obtain ⟨C⟩ := h
  set a : ℕ := (C none : ℕ) with ha
  have hu : ∀ v, (C (some (.inr v)) : ℕ) ≠ a := by
    intro v e
    exact C.valid (myc_rn (G := G) v) (Fin.ext e)
  let g : V → ℕ := fun v => if (C (some (.inl v)) : ℕ) = a then C (some (.inr v)) else
    C (some (.inl v))
  have hg_ne : ∀ v, g v ≠ a := by
    intro v; simp only [g]; split_ifs with h
    · exact hu v
    · exact h
  have hg_le : ∀ v, g v ≤ k := by
    intro v; simp only [g]; split_ifs <;> exact Nat.lt_succ_iff.mp (Fin.is_lt _)
  have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Fin.is_lt _)
  have hg_valid : ∀ p q, G.Adj p q → g p ≠ g q := by
    intro p q hpq
    have h1 : (C (some (.inl p)) : ℕ) ≠ C (some (.inl q)) := fun e =>
      C.valid ((myc_ll p q).mpr hpq) (Fin.ext e)
    have h2 : (C (some (.inr p)) : ℕ) ≠ C (some (.inl q)) := fun e =>
      C.valid ((myc_rl p q).mpr hpq.symm) (Fin.ext e)
    have h3 : (C (some (.inl p)) : ℕ) ≠ C (some (.inr q)) := fun e =>
      C.valid ((myc_lr p q).mpr hpq) (Fin.ext e)
    simp only [g]
    split_ifs with hp hq hq <;> omega
  let φ : ℕ → ℕ := fun x => if x < a then x else x - 1
  rw [colorable_iff_exists_bdd_nat_coloring]
  refine ⟨Coloring.mk (fun v => φ (g v)) ?_, ?_⟩
  · intro p q hpq e
    have := hg_valid p q hpq
    have hp := hg_ne p
    have hq := hg_ne q
    simp only [φ] at e
    split_ifs at e <;> omega
  · intro v
    have := hg_ne v
    have := hg_le v
    simp only [Coloring.mk, RelHom.coeFn_mk, φ]
    split_ifs <;> omega

end Mycielski

lemma transport {W : Type*} [Fintype W] [Nonempty W] (M : SimpleGraph W) (k : ℕ)
    (hM : M.CliqueFree 3) (hc : M.Colorable (k + 1)) (hn : ¬ M.Colorable k) :
    ∃ n, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.Colorable (k + 1) ∧ ¬ G.Colorable k := by
  let e := Fintype.equivFin W
  refine ⟨Fintype.card W, M.map e.toEmbedding, ?_, ?_, ?_⟩
  · rwa [cliqueFree_map_iff]
  · exact hc.of_hom (Iso.map e M).symm.toHom
  · exact fun h => hn (h.of_hom (Iso.map e M).toHom)

lemma exists_triangleFree (k : ℕ) :
    ∃ n, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.Colorable (k + 1) ∧ ¬ G.Colorable k := by
  induction k with
  | zero =>
    refine ⟨1, ⊥, cliqueFree_bot (by norm_num), ?_, ?_⟩
    · exact ⟨Coloring.mk (fun _ => 0) (by simp)⟩
    · rw [colorable_zero_iff]; exact fun h => h.false 0
  | succ k ih =>
    obtain ⟨n, G, hG, hc, hn⟩ := ih
    exact transport (myc G) (k + 1) (myc_cliqueFree hG) (myc_colorable hc)
      (fun h => hn (colorable_of_myc h))



/-- Real harmonic numbers `Hr n = ∑_{i<n} 1/(i+1)`. -/
noncomputable def Hr (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((i : ℝ) + 1)

lemma Hr_succ (n : ℕ) : Hr (n + 1) = Hr n + 1 / ((n : ℝ) + 1) := by
  simp [Hr, sum_range_succ]

lemma Hr_nonneg (n : ℕ) : 0 ≤ Hr n := sum_nonneg fun i _ => by positivity

lemma one_le_Hr (n : ℕ) : 1 ≤ Hr (n + 1) := by
  rw [Hr_succ]
  induction n with
  | zero => simp [Hr]
  | succ n ih =>
    rw [Hr_succ]
    have h1 : 0 ≤ Hr n := Hr_nonneg n
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have : (0 : ℝ) ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
    have h2 : Hr n + 1 / ((n : ℝ) + 1) ≥ 1 := ih
    linarith

lemma three_halves_le_Hr (n : ℕ) : 3 / 2 ≤ Hr (n + 2) := by
  induction n with
  | zero => norm_num [Hr, sum_range_succ]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, Hr_succ]
    have : (0 : ℝ) ≤ 1 / (((n + 2 : ℕ) : ℝ) + 1) := by positivity
    linarith

lemma Hr_le (n : ℕ) : Hr (n + 1) ≤ 1 + n / 2 := by
  induction n with
  | zero => norm_num [Hr]
  | succ n ih =>
    rw [Hr_succ]
    push_cast
    have : 1 / ((n : ℝ) + 1 + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    linarith

lemma log_le_Hr (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ Hr n := by
  have := log_add_one_le_harmonic n
  have e : (harmonic n : ℝ) = Hr n := by
    simp [harmonic, Hr, one_div]
  push_cast at this
  linarith

/-- The Shearer-type weight `w d = H_{d+1} / (2 (d+1))`. -/
noncomputable def w (d : ℕ) : ℝ := Hr (d + 1) / (2 * ((d : ℝ) + 1))

/-- The weight gap `G d = w (d-1) - w d` (with `G 0 = 0`). -/
noncomputable def gap (d : ℕ) : ℝ := w (d - 1) - w d

lemma gap_formula (d : ℕ) (hd : 1 ≤ d) :
    gap d = (Hr (d + 1) - 1) / (2 * (d : ℝ) * ((d : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simp only [gap, w, Nat.add_sub_cancel]
  rw [show m + 1 + 1 = (m + 1) + 1 by rfl, Hr_succ (m + 1)]
  push_cast
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
  field_simp
  ring

lemma gap_nonneg (d : ℕ) : 0 ≤ gap d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [gap]
  rw [gap_formula d hd]
  have := one_le_Hr d
  apply div_nonneg (by linarith); positivity

lemma w_succ_le (d : ℕ) : w (d + 1) ≤ w d := by
  have := gap_nonneg (d + 1)
  simp only [gap, Nat.add_sub_cancel] at this
  linarith

lemma w_anti {a b : ℕ} (h : a ≤ b) : w b ≤ w a := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (w_succ_le b).trans ih

lemma gap_succ_le (d : ℕ) (hd : 1 ≤ d) : gap (d + 1) ≤ gap d := by
  rw [gap_formula d hd, gap_formula (d + 1) (by omega)]
  rw [Hr_succ (d + 1)]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hH := three_halves_le_Hr m
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have e : (1 : ℝ) / ((m : ℝ) + 1 + 1 + 1) * ((m : ℝ) + 1 + 1 + 1) = 1 := by
    field_simp
  set H := Hr (m + 1 + 1)
  set t := (1 : ℝ) / ((m : ℝ) + 1 + 1 + 1)
  nlinarith [mul_nonneg hm hm, mul_nonneg (mul_nonneg hm hm) hm]

lemma gap_anti {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) : gap b ≤ gap a := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (gap_succ_le b (ha.trans hab)).trans ih

/-- Discrete convexity of `w`. -/
lemma w_convex {a b : ℕ} (h : a ≤ b) : w b + ((b : ℝ) - a) * gap b ≤ w a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have e : w b = w (b + 1) + gap (b + 1) := by simp [gap]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have : a = 0 := by omega
      subst this; simp [e]
    · have hg := gap_succ_le b hb
      have hba : (0 : ℝ) ≤ (b : ℝ) - a := by
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hg hba]

/-- The local inequality `(d+1) w d ≤ 1 + d (d-1) gap d`. -/
lemma w_local (d : ℕ) : ((d : ℝ) + 1) * w d ≤ 1 + (d : ℝ) * ((d : ℝ) - 1) * gap d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num [w, Hr]
  rw [gap_formula d hd]
  have hH := Hr_le d
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have e1 : ((d : ℝ) + 1) * w d = Hr (d + 1) / 2 := by
    simp only [w]; field_simp
  have e2 : (d : ℝ) * ((d : ℝ) - 1) * ((Hr (d + 1) - 1) / (2 * (d : ℝ) * ((d : ℝ) + 1)))
      = ((d : ℝ) - 1) * (Hr (d + 1) - 1) / (2 * ((d : ℝ) + 1)) := by
    field_simp
  rw [e1, e2]
  have h1 := one_le_Hr d
  have hp : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
  rw [show (1 : ℝ) + ((d : ℝ) - 1) * (Hr (d + 1) - 1) / (2 * ((d : ℝ) + 1))
      = (2 * ((d : ℝ) + 1) + ((d : ℝ) - 1) * (Hr (d + 1) - 1)) / (2 * ((d : ℝ) + 1)) by
    field_simp, le_div_iff₀ hp]
  nlinarith

section Shearer

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree of `v` inside `S`. -/
def dg (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card

/-- `S` with the closed neighbourhood of `v` removed. -/
def rest (S : Finset V) (v : V) : Finset V := S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)

/-- Common neighbours of `v` and `u` inside `S`. -/
def cn (S : Finset V) (v u : V) : ℕ := (S.filter (fun x => G.Adj v x ∧ G.Adj u x)).card

variable {G}


lemma dg_rest_add {S : Finset V} {v u : V} (hu : u ∈ rest G S v) :
    dg G (rest G S v) u + cn G S v u = dg G S u := by
  simp only [rest, mem_filter] at hu
  obtain ⟨-, huv, hnadj⟩ := hu
  unfold dg cn
  rw [← card_filter_add_card_filter_not (fun x => G.Adj v x) (s := S.filter (G.Adj u)),
    add_comm]
  congr 1
  · congr 1; ext x; simp only [mem_filter]; tauto
  · congr 1; ext x; simp only [rest, mem_filter]
    constructor
    · rintro ⟨⟨hx, -, h⟩, hux⟩; exact ⟨⟨hx, hux⟩, h⟩
    · rintro ⟨⟨hx, hux⟩, h⟩
      refine ⟨⟨hx, ?_, h⟩, hux⟩
      rintro rfl; exact hnadj hux.symm

/-- Convexity applied at each surviving vertex. -/
lemma rest_sum_ge (S : Finset V) (v : V) :
    ∑ u ∈ rest G S v, (w (dg G S u) + (cn G S v u : ℝ) * gap (dg G S u)) ≤
      ∑ u ∈ rest G S v, w (dg G (rest G S v) u) := by
  apply sum_le_sum
  intro u hu
  have h := dg_rest_add hu
  have hc := w_convex (a := dg G (rest G S v) u) (b := dg G S u) (by omega)
  have : ((dg G S u : ℕ) : ℝ) - (dg G (rest G S v) u : ℕ) = cn G S v u := by
    rw [← h]; push_cast; ring
  rw [this] at hc
  linarith

lemma card_nonadj {S : Finset V} {u : V} (hu : u ∈ S) :
    ((S.filter (fun v => u ≠ v ∧ ¬ G.Adj v u)).card : ℝ) = S.card - dg G S u - 1 := by
  have h := card_filter_add_card_filter_not (fun v => u ≠ v ∧ ¬ G.Adj v u) (s := S)
  have h2 : S.filter (fun v => ¬ (u ≠ v ∧ ¬ G.Adj v u)) = insert u (S.filter (G.Adj u)) := by
    ext x; simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hx, h⟩
      by_cases e : u = x
      · exact Or.inl e.symm
      · exact Or.inr ⟨hx, (not_not.mp fun h' => h ⟨e, h'⟩).symm⟩
    · rintro (rfl | ⟨hx, hux⟩)
      · exact ⟨hu, fun h => h.1 rfl⟩
      · exact ⟨hx, fun h => h.2 hux.symm⟩
  rw [h2, card_insert_of_notMem (by simp)] at h
  unfold dg
  have : ((S.filter (fun v => u ≠ v ∧ ¬ G.Adj v u)).card : ℝ) +
      ((S.filter (G.Adj u)).card + 1 : ℕ) = S.card := by exact_mod_cast h
  push_cast at this
  linarith

lemma cn_eq_zero_of_adj (hG : G.CliqueFree 3) {S : Finset V} {v u : V} (h : G.Adj v u) :
    cn G S v u = 0 := by
  unfold cn
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro x - ⟨hvx, hux⟩
  exact hG {v, u, x} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h, hvx, hux⟩)

lemma sum_cn {S : Finset V} {u : V} (hu : u ∈ S) :
    ∑ v ∈ S, (if u ≠ v then (cn G S v u : ℝ) else 0) =
      ∑ x ∈ S, (if G.Adj u x then (dg G S x : ℝ) - 1 else 0) := by
  have e1 : ∀ v, (cn G S v u : ℝ) = ∑ x ∈ S, if G.Adj v x ∧ G.Adj u x then (1 : ℝ) else 0 := by
    intro v; unfold cn; rw [sum_boole]
  calc ∑ v ∈ S, (if u ≠ v then (cn G S v u : ℝ) else 0)
      = ∑ v ∈ S, ∑ x ∈ S, (if u ≠ v then (if G.Adj v x ∧ G.Adj u x then (1 : ℝ) else 0)
          else 0) := by
        apply sum_congr rfl; intro v _
        split_ifs
        · exact e1 v
        · simp
    _ = ∑ x ∈ S, ∑ v ∈ S, (if G.Adj u x then (if u ≠ v ∧ G.Adj v x then (1 : ℝ) else 0)
          else 0) := by
        rw [sum_comm]
        apply sum_congr rfl; intro x _; apply sum_congr rfl; intro v _
        split_ifs <;> tauto
    _ = _ := by
        apply sum_congr rfl; intro x hx
        split_ifs with hux
        · rw [sum_boole]
          have : S.filter (fun v => u ≠ v ∧ G.Adj v x) = (S.filter (G.Adj x)).erase u := by
            ext a; simp only [mem_filter, mem_erase]
            constructor
            · rintro ⟨ha, hua, hax⟩; exact ⟨fun e => hua e.symm, ha, hax.symm⟩
            · rintro ⟨hau, ha, hxa⟩; exact ⟨ha, fun e => hau e.symm, hxa.symm⟩
          rw [this, card_erase_of_mem (mem_filter.mpr ⟨hu, hux.symm⟩)]
          have : 1 ≤ (S.filter (G.Adj x)).card :=
            card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hux.symm⟩⟩
          unfold dg
          push_cast [Nat.cast_sub this]
          ring
        · simp

omit [DecidableEq V] in
lemma sum_adj_eq (S : Finset V) (u : V) (f : ℝ) :
    ∑ x ∈ S, (if G.Adj u x then f else 0) = (dg G S u : ℝ) * f := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl

omit [DecidableEq V] in
lemma one_le_dg {S : Finset V} {u x : V} (hx : x ∈ S) (h : G.Adj u x) : 1 ≤ dg G S u :=
  card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, h⟩⟩

omit [DecidableEq V] in
lemma rearrange (S : Finset V) :
    ∑ u ∈ S, gap (dg G S u) * ((dg G S u : ℝ) * ((dg G S u : ℝ) - 1)) ≤
      ∑ u ∈ S, ∑ x ∈ S, (if G.Adj u x then gap (dg G S u) * ((dg G S x : ℝ) - 1) else 0) := by
  set d := dg G S
  have hL : ∑ u ∈ S, gap (d u) * ((d u : ℝ) * ((d u : ℝ) - 1)) =
      ∑ u ∈ S, ∑ x ∈ S, (if G.Adj u x then gap (d u) * ((d u : ℝ) - 1) else 0) := by
    apply sum_congr rfl; intro u _
    rw [sum_adj_eq]; ring
  rw [hL, ← sub_nonneg, ← sum_sub_distrib]
  set D := ∑ u ∈ S, (∑ x ∈ S, (if G.Adj u x then gap (d u) * ((d x : ℝ) - 1) else 0) -
      ∑ x ∈ S, (if G.Adj u x then gap (d u) * ((d u : ℝ) - 1) else 0))
  have hD : D = ∑ u ∈ S, ∑ x ∈ S, (if G.Adj u x then gap (d u) * ((d x : ℝ) - d u) else 0) := by
    apply sum_congr rfl; intro u _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro x _
    split_ifs <;> ring
  have hD' : D = ∑ u ∈ S, ∑ x ∈ S, (if G.Adj u x then gap (d x) * ((d u : ℝ) - d x) else 0) := by
    rw [hD, sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro x _
    by_cases h : G.Adj u x
    · simp [h, h.symm]
    · have h' : ¬ G.Adj x u := fun h' => h h'.symm
      simp [h, h']
  have h2 : D + D = ∑ u ∈ S, ∑ x ∈ S,
      (if G.Adj u x then (gap (d u) - gap (d x)) * ((d x : ℝ) - d u) else 0) := by
    nth_rw 1 [hD]; rw [hD']
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
    split_ifs <;> ring
  have h3 : 0 ≤ D + D := by
    rw [h2]
    apply sum_nonneg; intro u hu; apply sum_nonneg; intro x hx
    split_ifs with h
    · have hu1 : 1 ≤ d u := one_le_dg hx h
      have hx1 : 1 ≤ d x := one_le_dg hu h.symm
      rcases le_total (d u) (d x) with hle | hle
      · have := gap_anti hu1 hle
        have : ((d u : ℕ) : ℝ) ≤ d x := by exact_mod_cast hle
        apply mul_nonneg <;> linarith
      · have := gap_anti hx1 hle
        have : ((d x : ℕ) : ℝ) ≤ d u := by exact_mod_cast hle
        apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
    · exact le_rfl
  linarith

lemma avg (hG : G.CliqueFree 3) (S : Finset V) :
    ∑ _v ∈ S, ∑ u ∈ S, w (dg G S u) ≤
      ∑ v ∈ S, (1 + ∑ u ∈ rest G S v, w (dg G (rest G S v) u)) := by
  set d := dg G S
  have step1 : ∀ v ∈ S, 1 + ∑ u ∈ S, ((if u ≠ v ∧ ¬ G.Adj v u then w (d u) else 0) +
      (if u ≠ v then (cn G S v u : ℝ) * gap (d u) else 0)) ≤
      1 + ∑ u ∈ rest G S v, w (dg G (rest G S v) u) := by
    intro v _
    have e : ∑ u ∈ S, ((if u ≠ v ∧ ¬ G.Adj v u then w (d u) else 0) +
        (if u ≠ v then (cn G S v u : ℝ) * gap (d u) else 0)) =
        ∑ u ∈ S, (if u ≠ v ∧ ¬ G.Adj v u then w (d u) + (cn G S v u : ℝ) * gap (d u) else 0) := by
      apply sum_congr rfl; intro u _
      by_cases h1 : u ≠ v
      · by_cases h2 : G.Adj v u
        · simp [h1, h2, cn_eq_zero_of_adj hG h2]
        · simp [h1, h2]
      · simp [h1]
    have h0 : ∑ u ∈ S, (if u ≠ v ∧ ¬ G.Adj v u then w (d u) + (cn G S v u : ℝ) * gap (d u)
        else 0) = ∑ u ∈ rest G S v, (w (d u) + (cn G S v u : ℝ) * gap (d u)) := by
      rw [rest, sum_filter]
    have := rest_sum_ge (G := G) S v
    linarith
  refine le_trans ?_ (sum_le_sum step1)
  have hA : ∑ v ∈ S, ∑ u ∈ S, (if u ≠ v ∧ ¬ G.Adj v u then w (d u) else 0) =
      ∑ u ∈ S, w (d u) * ((S.card : ℝ) - d u - 1) := by
    rw [sum_comm]; apply sum_congr rfl; intro u hu
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_nonadj hu, mul_comm]
  have hB : ∑ v ∈ S, ∑ u ∈ S, (if u ≠ v then (cn G S v u : ℝ) * gap (d u) else 0) =
      ∑ u ∈ S, ∑ x ∈ S, (if G.Adj u x then gap (d u) * ((d x : ℝ) - 1) else 0) := by
    rw [sum_comm]; apply sum_congr rfl; intro u hu
    have : ∀ v, (if u ≠ v then (cn G S v u : ℝ) * gap (d u) else 0) =
        (if u ≠ v then (cn G S v u : ℝ) else 0) * gap (d u) := by
      intro v; split_ifs <;> simp
    simp_rw [this]
    rw [← sum_mul, sum_cn hu, sum_mul]
    apply sum_congr rfl; intro x _
    split_ifs <;> ring
  have hR := rearrange (G := G) S
  have hloc : ∀ u ∈ S, (S.card : ℝ) * w (d u) ≤
      1 + w (d u) * ((S.card : ℝ) - d u - 1) + gap (d u) * ((d u : ℝ) * ((d u : ℝ) - 1)) := by
    intro u _
    have := w_local (d u)
    nlinarith
  calc ∑ _v ∈ S, ∑ u ∈ S, w (d u) = ∑ u ∈ S, (S.card : ℝ) * w (d u) := by
        rw [sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ ∑ u ∈ S, (1 + w (d u) * ((S.card : ℝ) - d u - 1) +
          gap (d u) * ((d u : ℝ) * ((d u : ℝ) - 1))) := sum_le_sum hloc
    _ = (S.card : ℝ) + ∑ u ∈ S, w (d u) * ((S.card : ℝ) - d u - 1) +
          ∑ u ∈ S, gap (d u) * ((d u : ℝ) * ((d u : ℝ) - 1)) := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (S.card : ℝ) + ∑ v ∈ S, ∑ u ∈ S, (if u ≠ v ∧ ¬ G.Adj v u then w (d u) else 0) +
          ∑ v ∈ S, ∑ u ∈ S, (if u ≠ v then (cn G S v u : ℝ) * gap (d u) else 0) := by
        rw [hA, hB]; linarith
    _ = ∑ v ∈ S, (1 + ∑ u ∈ S, ((if u ≠ v ∧ ¬ G.Adj v u then w (d u) else 0) +
          (if u ≠ v then (cn G S v u : ℝ) * gap (d u) else 0))) := by
        simp_rw [sum_add_distrib]
        rw [sum_const, nsmul_eq_mul, mul_one]
        ring

/-- Shearer-type bound: a triangle-free graph has an independent subset of `S` of size at least
`∑_{u ∈ S} w (deg_S u)`. -/
theorem shearer (hG : G.CliqueFree 3) (S : Finset V) :
    ∃ I ⊆ S, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧ ∑ u ∈ S, w (dg G S u) ≤ I.card := by
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨∅, subset_refl _, by simp, by simp⟩
  obtain ⟨v, hv, hle⟩ := exists_le_of_sum_le hS (avg hG S)
  have hlt : (rest G S v).card < n := by
    rw [← h]
    apply card_lt_card
    refine ⟨filter_subset _ _, fun hsub => ?_⟩
    have := hsub hv
    simp [rest] at this
  obtain ⟨I, hIS, hI, hIc⟩ := ih _ hlt (rest G S v) rfl
  have hvI : v ∉ I := fun hvI => by simpa [rest] using hIS hvI
  refine ⟨insert v I, ?_, ?_, ?_⟩
  · exact insert_subset hv (hIS.trans (filter_subset _ _))
  · intro a ha b hb
    rw [mem_insert] at ha hb
    have hr : ∀ x ∈ I, ¬ G.Adj v x := fun x hx => by
      have := hIS hx; simp only [rest, mem_filter] at this; exact this.2.2
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact G.irrefl
    · exact hr b hb
    · exact fun h => hr a ha h.symm
    · exact hI a ha b hb
  · rw [card_insert_of_notMem hvI]
    push_cast
    linarith

end Shearer

section Coloring

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `S` can be properly coloured with colours `< N`. -/
def ColorsWith (G : SimpleGraph V) (S : Finset V) (N : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → f a ≠ f b) ∧ ∀ a ∈ S, f a < N

omit [DecidableRel G.Adj] in
lemma colorsWith_add {S I : Finset V} {N : ℕ}
    (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) (h : ColorsWith G (S \ I) N) :
    ColorsWith G S (N + 1) := by
  obtain ⟨f, hf, hfN⟩ := h
  refine ⟨fun a => if a ∈ I then N else f a, ?_, ?_⟩
  · intro a ha b hb hab
    by_cases haI : a ∈ I <;> by_cases hbI : b ∈ I <;> simp only [haI, hbI, ite_true, ite_false]
    · exact absurd hab (hI a haI b hbI)
    · exact (hfN b (mem_sdiff.mpr ⟨hb, hbI⟩)).ne'
    · exact (hfN a (mem_sdiff.mpr ⟨ha, haI⟩)).ne
    · exact hf a (mem_sdiff.mpr ⟨ha, haI⟩) b (mem_sdiff.mpr ⟨hb, hbI⟩) hab
  · intro a ha
    by_cases haI : a ∈ I <;> simp only [haI, ite_true, ite_false]
    · omega
    · have := hfN a (mem_sdiff.mpr ⟨ha, haI⟩); omega

omit [DecidableRel G.Adj] in
lemma colorsWith_card (S : Finset V) : ColorsWith G S S.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a S ha ih =>
    rw [card_insert_of_notMem ha]
    apply colorsWith_add (I := {a}) (by simp)
    rwa [show insert a S \ {a} = S from by aesop]

lemma sqrt_step {m a K β : ℝ} (hβ : 0 < β) (hK : K = 2 / β) (hm : 0 < m) (ha : β * Real.sqrt m ≤ a)
    (ham : a ≤ m) : K * Real.sqrt (m - a) + 1 ≤ K * Real.sqrt m := by
  set r := Real.sqrt m with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hm
  have hrr : r * r = m := Real.mul_self_sqrt hm.le
  set t := a / (2 * r)
  have ht : t * (2 * r) = a := by simp only [t]; field_simp
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have ht0 : 0 ≤ t := by positivity
  have htr : t ≤ r := by
    have : a ≤ r * r := hrr ▸ ham
    nlinarith
  have h1 : Real.sqrt (m - a) ≤ r - t := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h2 : 1 ≤ K * t := by
    rw [hK]
    rw [show 2 / β * t = a / (β * r) by simp only [t]; field_simp]
    rw [le_div_iff₀ (by positivity)]; linarith
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hK0]

omit [DecidableRel G.Adj] in
/-- Greedy extraction of large independent sets. -/
lemma colorsWith_sqrt {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β)
    (hyp : ∀ T : Finset V, s < T.card →
      ∃ I ⊆ T, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧ β * Real.sqrt T.card ≤ I.card)
    (S : Finset V) : ∃ N : ℕ, (N : ℝ) ≤ s + 2 / β * Real.sqrt S.card ∧ ColorsWith G S N := by
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
  by_cases hm : (m : ℝ) ≤ s
  · refine ⟨m, ?_, h ▸ colorsWith_card S⟩
    have : 0 ≤ 2 / β * Real.sqrt m := by positivity
    linarith
  push Not at hm
  obtain ⟨I, hIS, hI, hIc⟩ := hyp S (h ▸ hm)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt hs hm
  have hIpos : (0 : ℝ) < I.card := by
    rw [h] at hIc
    exact lt_of_lt_of_le (by positivity) hIc
  have hlt : (S \ I).card < m := by
    rw [card_sdiff_of_subset hIS, h]
    have : 0 < I.card := by exact_mod_cast hIpos
    have : I.card ≤ m := h ▸ card_le_card hIS
    omega
  obtain ⟨N, hN, hc⟩ := ih _ hlt (S \ I) rfl
  refine ⟨N + 1, ?_, colorsWith_add hI hc⟩
  have hIm : (I.card : ℝ) ≤ m := by exact_mod_cast h ▸ card_le_card hIS
  have hcard : ((S \ I).card : ℝ) = m - I.card := by
    rw [card_sdiff_of_subset hIS, Nat.cast_sub (h ▸ card_le_card hIS), h]
  rw [hcard] at hN
  rw [h] at hIc
  have := sqrt_step hβ rfl hm0 hIc hIm
  push_cast
  linarith

end Coloring

section Indep

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a triangle-free graph every set `T` with more than `s` vertices (`log s ≥ 8`) contains an
independent set of size at least `√(log s / 8) · √|T|`. -/
lemma indep_large (hG : G.CliqueFree 3) {s : ℝ} (hs0 : 0 < s) (hs : 8 ≤ Real.log s)
    (T : Finset V) (hT : s < T.card) :
    ∃ I ⊆ T, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧
      Real.sqrt (Real.log s / 8) * Real.sqrt T.card ≤ I.card := by
  set β := Real.sqrt (Real.log s / 8) with hβdef
  set m : ℝ := ((T.card : ℕ) : ℝ) with hmdef
  have hm0 : 0 < m := hs0.trans hT
  have hTne : T.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < ((T.card : ℕ) : ℝ) := hm0
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    have : 1 ≤ T.card := card_pos.mpr hTne
    rw [hmdef]; exact_mod_cast this
  have hβ1 : 1 ≤ β := by
    rw [hβdef, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hβsq : β ^ 2 = Real.log s / 8 := Real.sq_sqrt (by linarith)
  have hLs : Real.log s < Real.log m := Real.log_lt_log hs0 hT
  set r := Real.sqrt m with hr
  have hr1 : 1 ≤ r := by rw [hr, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hm1
  have hrsq : r ^ 2 = m := Real.sq_sqrt hm0.le
  set x := β * r with hx
  have hx1 : 1 ≤ x := by nlinarith
  obtain ⟨u, hu, huΔ⟩ := exists_mem_eq_sup T hTne (dg G T)
  set Δ := T.sup (dg G T)
  by_cases hΔ : x ≤ Δ
  · refine ⟨T.filter (G.Adj u), filter_subset _ _, ?_, ?_⟩
    · intro a ha b hb hab
      simp only [mem_filter] at ha hb
      exact hG {u, a, b} (is3Clique_triple_iff.mpr ⟨ha.2, hb.2, hab⟩)
    · have : (T.filter (G.Adj u)).card = Δ := by rw [huΔ]; rfl
      rw [this]; exact hΔ
  push Not at hΔ
  obtain ⟨I, hIT, hI, hIc⟩ := shearer hG T
  refine ⟨I, hIT, hI, ?_⟩
  set D0 := ⌊x⌋₊
  have hD0 : (D0 : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hD0' : x < (D0 : ℝ) + 1 := Nat.lt_floor_add_one x
  have hdeg : ∀ v ∈ T, dg G T v ≤ D0 := by
    intro v hv
    have h1 : dg G T v ≤ Δ := le_sup (f := dg G T) hv
    have h2 : Δ ≤ D0 := Nat.le_floor hΔ.le
    omega
  have hsum : m * w D0 ≤ ∑ v ∈ T, w (dg G T v) := by
    rw [hmdef, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => w_anti (hdeg v hv)
  -- the key numerical inequality
  have hlogx : Real.log m / 2 ≤ Real.log x := by
    rw [hx, Real.log_mul (by positivity) (by positivity), hr, Real.log_sqrt hm0.le]
    have : 0 ≤ Real.log β := Real.log_nonneg hβ1
    linarith
  have hlogD : Real.log x ≤ Real.log ((D0 : ℝ) + 1 + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hH := log_le_Hr (D0 + 1)
  push_cast at hH
  have hrm : r ≤ m := by nlinarith
  have hLs0 : 0 ≤ Real.log s := by linarith
  have hx2 : x ^ 2 = Real.log s / 8 * m := by rw [hx, mul_pow, hβsq, hrsq]
  have hββ : β ≤ β ^ 2 := by nlinarith
  have h2x : 2 * x ≤ Real.log m / 4 * m := by
    have : 2 * x ≤ 2 * β ^ 2 * r := by rw [hx]; nlinarith
    rw [hβsq] at this
    have : Real.log s / 8 * r ≤ Real.log m / 8 * m :=
      mul_le_mul (by linarith) hrm (by linarith) (by linarith)
    nlinarith
  have hmain : 2 * x * (x + 1) ≤ m * Real.log x := by nlinarith
  have hwD : w D0 = Hr (D0 + 1) / (2 * ((D0 : ℝ) + 1)) := rfl
  have hfin : x ≤ m * w D0 := by
    rw [hwD, mul_div_assoc', le_div_iff₀ (by positivity)]
    have : x * (2 * ((D0 : ℝ) + 1)) ≤ 2 * x * (x + 1) := by nlinarith
    nlinarith
  linarith

end Indep

/-- $h_3(k)$ is the least $n$ such that some triangle-free graph on $n$ vertices has chromatic
number $k$. Triangle-free graphs of every chromatic number exist (Mycielski), so the set is
nonempty and `sInf` is a true minimum. -/
noncomputable def h3 (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}

lemma h3_mem {k : ℕ} (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (h3 k)), G.CliqueFree 3 ∧ G.chromaticNumber = k := by
  obtain ⟨n, G, hG, hc, hn⟩ := exists_triangleFree (k - 1)
  have hne : {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}.Nonempty := by
    refine ⟨n, G, hG, ?_⟩
    have := (chromaticNumber_eq_iff_colorable_not_colorable (G := G) (n := k - 1)).mpr ⟨hc, hn⟩
    rw [this]
    have e : k - 1 + 1 = k := by omega
    exact_mod_cast congrArg (Nat.cast : ℕ → ℕ∞) e
  exact Nat.sInf_mem hne

/-- The quantitative core: a triangle-free graph on `n` vertices with chromatic number `k`
satisfies `k² log n ≤ 121 n`, once `log n ≥ 24` and `log n ≤ n^{1/3}`. -/
lemma chi_sq_log_le {n k : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3)
    (hk : G.chromaticNumber = k) (hL : 24 ≤ Real.log n)
    (hLt : Real.log n ≤ (n : ℝ) ^ ((1 : ℝ) / 3)) :
    (k : ℝ) ^ 2 * Real.log n ≤ 121 * n := by
  classical
  set L := Real.log (n : ℝ)
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [L, h] at hL; linarith
    · exact_mod_cast h
  set t := (n : ℝ) ^ ((1 : ℝ) / 3) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hn0 _
  have ht3 : t ^ 3 = n := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hlogt : Real.log t = L / 3 := by
    rw [ht, Real.log_rpow hn0]; ring
  have hs : 8 ≤ Real.log t := by rw [hlogt]; linarith
  set β := Real.sqrt (Real.log t / 8) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨N, hN, f, hf, hfN⟩ := colorsWith_sqrt (G := G) ht0.le hβ0
    (fun T hT => indep_large hG ht0 hs T hT) (univ : Finset (Fin n))
  have hcol : G.Colorable N := by
    rw [colorable_iff_exists_bdd_nat_coloring]
    exact ⟨Coloring.mk f (fun {a b} hab => hf a (mem_univ a) b (mem_univ b) hab),
      fun v => hfN v (mem_univ v)⟩
  have hkN : (k : ℝ) ≤ N := by
    have := hcol.chromaticNumber_le
    rw [hk] at this
    exact_mod_cast this
  rw [card_univ, Fintype.card_fin] at hN
  -- simplify `2 / β * √L`
  have hL0 : 0 ≤ L := by linarith
  have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0
  have hβsq : β * β = L / 24 := by
    rw [hβ, Real.mul_self_sqrt (by linarith), hlogt]; ring
  have hsqLpos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hcoef : (2 / β * Real.sqrt L) ^ 2 = 96 := by
    rw [div_mul_eq_mul_div, div_pow, mul_pow, sq, sq (Real.sqrt L), hsqL, sq β, hβsq]
    field_simp; ring
  have hcoef' : 2 / β * Real.sqrt L ≤ 10 := by
    have : 0 ≤ 2 / β * Real.sqrt L := by positivity
    nlinarith
  have hsqn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hsqn0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have htL : t * Real.sqrt L ≤ Real.sqrt n := by
    have h1 : (t * Real.sqrt L) ^ 2 ≤ (Real.sqrt n) ^ 2 := by
      rw [mul_pow, sq (Real.sqrt L), hsqL, sq (Real.sqrt n), hsqn, ← ht3]
      have : t ^ 2 * L ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left hLt (by positivity)
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hsqn0 (by norm_num)).mp h1
  have hkL : (k : ℝ) * Real.sqrt L ≤ 11 * Real.sqrt n := by
    have h1 : (k : ℝ) * Real.sqrt L ≤ (t + 2 / β * Real.sqrt n) * Real.sqrt L :=
      mul_le_mul_of_nonneg_right (hkN.trans hN) hsqLpos.le
    have h2 : (t + 2 / β * Real.sqrt n) * Real.sqrt L =
        t * Real.sqrt L + (2 / β * Real.sqrt L) * Real.sqrt n := by ring
    have h3 : (2 / β * Real.sqrt L) * Real.sqrt n ≤ 10 * Real.sqrt n :=
      mul_le_mul_of_nonneg_right hcoef' hsqn0
    linarith
  have hk0 : 0 ≤ (k : ℝ) * Real.sqrt L := by positivity
  have := mul_self_le_mul_self hk0 hkL
  have e1 : (k : ℝ) * Real.sqrt L * ((k : ℝ) * Real.sqrt L) = (k : ℝ) ^ 2 * L := by
    calc _ = (k : ℝ) ^ 2 * (Real.sqrt L * Real.sqrt L) := by ring
      _ = _ := by rw [hsqL]
  have e2 : 11 * Real.sqrt n * (11 * Real.sqrt n) = 121 * n := by
    calc _ = 121 * (Real.sqrt n * Real.sqrt n) := by ring
      _ = _ := by rw [hsqn]
  linarith

/--
Graver and Yackel [GrYa68] proved
$$h_3(k)\gg \frac{\log k}{\log\log k}k^2.$$
-/
theorem erdos_1013.variants.graver_yackel :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      c * (Real.log k / Real.log (Real.log k)) * k ^ 2 ≤ (h3 k : ℝ) := by
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).bound one_pos
  obtain ⟨X, hX⟩ := eventually_atTop.mp hlo
  refine ⟨1 / 121, by norm_num, eventually_atTop.mpr ⟨⌈max X (Real.exp 24)⌉₊, ?_⟩⟩
  intro k hk
  have hkX : max X (Real.exp 24) ≤ k := Nat.ceil_le.mp hk
  have hkX1 : X ≤ k := le_of_max_le_left hkX
  have hkX2 : Real.exp 24 ≤ k := le_of_max_le_right hkX
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := le_trans (by linarith [Real.add_one_le_exp (24 : ℝ)]) hkX2
    exact_mod_cast this
  obtain ⟨G, hG, hχ⟩ := h3_mem hk1
  have hkn : k ≤ h3 k := by
    have h := G.colorable_of_fintype.chromaticNumber_le
    rw [hχ, Fintype.card_fin] at h
    exact_mod_cast h
  have hkn' : (k : ℝ) ≤ h3 k := by exact_mod_cast hkn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hlogk : 24 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]; exact hkX2
  have hlogkn : Real.log k ≤ Real.log (h3 k) := Real.log_le_log hk0 hkn'
  have hLt : Real.log (h3 k) ≤ (h3 k : ℝ) ^ ((1 : ℝ) / 3) := by
    have := hX (h3 k) (hkX1.trans hkn')
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at this
    exact (le_abs_self _).trans this
  have hmain := chi_sq_log_le G hG hχ (by linarith) hLt
  have hll : 1 ≤ Real.log (Real.log k) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hq : Real.log k / Real.log (Real.log k) ≤ Real.log k :=
    div_le_self (by linarith) hll
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
  calc 1 / 121 * (Real.log k / Real.log (Real.log k)) * (k : ℝ) ^ 2
      ≤ 1 / 121 * Real.log (h3 k) * (k : ℝ) ^ 2 := by gcongr; linarith
    _ = ((k : ℝ) ^ 2 * Real.log (h3 k)) / 121 := by ring
    _ ≤ h3 k := by linarith

end Erdos1013
