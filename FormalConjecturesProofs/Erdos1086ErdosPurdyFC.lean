module

public import Mathlib
public import FormalConjecturesProofs.Geometry2dDefs

/-!
# Erdős Problem 1086: the Erdős–Purdy lower bound

*Reference:* [erdosproblems.com/1086](https://www.erdosproblems.com/1086);
[ErPu71] Erdős, P. and Purdy, G., *Some extremal problems in geometry*. J. Combinatorial
Theory Ser. A 10 (1971), 246-252.

Upstream statement: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/1086.lean`, theorem `erdos_1086.variants.erdos_purdy_lower`.
Definitions and the signature are copied verbatim (the `@[category]`/`@[AMS]` attributes and the
`sorry`-valued `erdos_1086.answer` are omitted).

## Proof

The lattice construction of [ErPu71]. Put `M = k!`, so every `d ≤ k` divides `M`. Count pairs
`(v, w)` of integer vectors in `[-L, L]²` with `det (v, w) = M`: for each `d ≤ k` take
`v = d • (α, β)` with `(α, β)` coprime in `[R/16, R]²`, `R = ⌊L / 8d⌋`; the solutions `w` of
`α w₂ - β w₁ = M / d` form an arithmetic progression with step `(α, β)`, and about
`L / α ≳ d` of them lie in the box. Coprime pairs have positive density (union bound over
common divisors, `∑_{m ≥ 2} 1/m² ≤ 3/4`), so `d` contributes `≳ L² / d` pairs, and summing gives
`≳ L² H_k`. Translating by the `≳ L²` base points of a `(3L+1)²` grid yields `≳ L⁴ H_k`
triangles of area `M / 2`. Choosing `L ≈ √n / 4` and `k = ⌊√(log n)⌋` (so `k! ≤ n e^{-√log n}`)
gives `g n ≳ n² log k ≳ n² log log n`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Asymptotics
open scoped EuclideanGeometry

namespace Erdos1086

open scoped Classical in
/-- The number of triangles with vertices in `P` and area `a`: the `3`-element subsets of `P`
whose vertices `p, q, r` satisfy `|triangle_area p q r| = a`. -/
noncomputable def triangleAreaCount (P : Finset ℝ²) (a : ℝ) : ℕ :=
  ((P.powersetCard 3).filter fun T =>
    ∃ p q r : ℝ², T = {p, q, r} ∧ |EuclideanGeometry.triangle_area p q r| = a).card

/-- $g(n)$: the maximum, over all sets of $n$ points in the plane and all areas $a > 0$, of the
number of triangles of area $a$ with vertices in the set. Only positive areas count, since every
collinear triple has area $0$. The set of values is nonempty and bounded by $\binom{n}{3}$, so
`sSup` is a true maximum. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (P : Finset ℝ²) (a : ℝ), P.card = n ∧ 0 < a ∧ triangleAreaCount P a = m}

/-- A set of `n` points has at most $\binom{n}{3}$ triangles of any given area. -/
theorem triangleAreaCount_le (P : Finset ℝ²) (a : ℝ) :
    triangleAreaCount P a ≤ P.card.choose 3 := by
  classical
  unfold triangleAreaCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_powersetCard 3 P).le

/-- A set of points has at most `g n` triangles of any given positive area. -/
theorem triangleAreaCount_le_g (P : Finset ℝ²) {a : ℝ} (ha : 0 < a) :
    triangleAreaCount P a ≤ g P.card := by
  refine le_csSup ⟨P.card.choose 3, ?_⟩ ⟨P, a, rfl, ha, rfl⟩
  rintro m ⟨Q, b, hQ, -, rfl⟩
  exact hQ ▸ triangleAreaCount_le Q b

namespace PurdyConstruction

open Finset

/-- `∑_{m=2}^{N} 1/m² ≤ 3/4 - 1/N` for `N ≥ 2`. -/
lemma sum_inv_sq_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ m ∈ Icc 2 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 / 4 - 1 / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have key : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma sum_inv_sq_le' (N : ℕ) : ∑ m ∈ Icc 2 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 / 4 := by
  rcases Nat.lt_or_ge N 2 with h | h
  · rw [Finset.Icc_eq_empty (by omega)]; norm_num
  · have := sum_inv_sq_le N h
    have : (0:ℝ) ≤ 1 / N := by positivity
    linarith

/-- The good coprime pairs. -/
def C (R : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 R ×ˢ Icc 1 R).filter
    (fun ab => Nat.Coprime ab.1 ab.2 ∧ R ≤ 16 * ab.1 ∧ R ≤ 16 * ab.2)

lemma card_C (R : ℕ) : (R : ℝ) ^ 2 ≤ 8 * (C R).card := by
  set S := Icc 1 R ×ˢ Icc 1 R with hS
  have hScard : S.card = R ^ 2 := by simp [hS, sq]
  let B1 := S.filter (fun ab => 16 * ab.1 < R)
  let B2 := S.filter (fun ab => 16 * ab.2 < R)
  let NC := (Icc 2 R).biUnion (fun m => S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2))
  have hsub : S ⊆ C R ∪ B1 ∪ B2 ∪ NC := by
    intro ab hab
    by_cases h1 : 16 * ab.1 < R
    · simp [B1, hab, h1]
    by_cases h2 : 16 * ab.2 < R
    · simp [B2, hab, h2]
    by_cases hc : Nat.Coprime ab.1 ab.2
    · simp only [C, mem_union, mem_filter]
      left; left; left
      exact ⟨hab, hc, by omega, by omega⟩
    · simp only [mem_union]
      right
      have hab' := hab
      simp only [hS, mem_product, mem_Icc] at hab'
      simp only [NC, mem_biUnion, mem_filter, mem_Icc]
      refine ⟨Nat.gcd ab.1 ab.2, ⟨?_, ?_⟩, hab, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
      · by_contra hlt
        have : Nat.gcd ab.1 ab.2 ≤ 1 := by omega
        have h0 : Nat.gcd ab.1 ab.2 ≠ 0 := by
          intro h0; rw [Nat.gcd_eq_zero_iff] at h0; omega
        exact hc (by unfold Nat.Coprime; omega)
      · exact (Nat.gcd_le_left _ (by omega)).trans hab'.1.2
  -- bounds on the pieces
  have hB1 : 16 * (B1.card : ℝ) ≤ (R : ℝ) ^ 2 := by
    have : B1 ⊆ Icc 1 ((R - 1) / 16) ×ˢ Icc 1 R := by
      intro ab hab
      simp only [B1, hS, mem_filter, mem_product, mem_Icc] at hab ⊢
      refine ⟨⟨hab.1.1.1, ?_⟩, hab.1.2⟩
      apply (Nat.le_div_iff_mul_le (by norm_num)).2; omega
    have hc := card_le_card this
    simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hc
    have h2 : 16 * ((R - 1) / 16) ≤ R := by omega
    have : 16 * B1.card ≤ R * R := by nlinarith
    have : (16 * B1.card : ℝ) ≤ R * R := by exact_mod_cast this
    nlinarith
  have hB2 : 16 * (B2.card : ℝ) ≤ (R : ℝ) ^ 2 := by
    have : B2 ⊆ Icc 1 R ×ˢ Icc 1 ((R - 1) / 16) := by
      intro ab hab
      simp only [B2, hS, mem_filter, mem_product, mem_Icc] at hab ⊢
      refine ⟨hab.1.1, ⟨hab.1.2.1, ?_⟩⟩
      apply (Nat.le_div_iff_mul_le (by norm_num)).2; omega
    have hc := card_le_card this
    simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hc
    have h2 : 16 * ((R - 1) / 16) ≤ R := by omega
    have : 16 * B2.card ≤ R * R := by nlinarith
    have : (16 * B2.card : ℝ) ≤ R * R := by exact_mod_cast this
    nlinarith
  have hNC : 4 * (NC.card : ℝ) ≤ 3 * (R : ℝ) ^ 2 := by
    have h1 : NC.card ≤ ∑ m ∈ Icc 2 R, (S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2)).card :=
      card_biUnion_le
    have h2 : ∀ m ∈ Icc 2 R, ((S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2)).card : ℝ)
        ≤ (R : ℝ) ^ 2 * (1 / (m : ℝ) ^ 2) := by
      intro m hm
      have hm2 : 2 ≤ m := (mem_Icc.1 hm).1
      have hsub : S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2) ⊆
          ((Icc 1 (R / m)) ×ˢ (Icc 1 (R / m))).image (fun xy => (m * xy.1, m * xy.2)) := by
        intro ab hab
        simp only [hS, mem_filter, mem_product, mem_Icc] at hab
        obtain ⟨⟨⟨ha1, ha2⟩, hb1, hb2⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hab
        simp only [mem_image, mem_product, mem_Icc, Prod.exists]
        refine ⟨x, y, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
        · rcases Nat.eq_zero_or_pos x with h | h
          · subst h; simp at hx; omega
          · exact h
        · apply (Nat.le_div_iff_mul_le (by omega)).2; rw [mul_comm]; omega
        · rcases Nat.eq_zero_or_pos y with h | h
          · subst h; simp at hy; omega
          · exact h
        · apply (Nat.le_div_iff_mul_le (by omega)).2; rw [mul_comm]; omega
        · ext <;> simp [hx, hy]
      have hc := (card_le_card hsub).trans card_image_le
      simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hc
      have hq : ((R / m : ℕ) : ℝ) ≤ (R : ℝ) / m := Nat.cast_div_le
      have hc' : ((S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2)).card : ℝ) ≤
          ((R / m : ℕ) : ℝ) * ((R / m : ℕ) : ℝ) := by exact_mod_cast hc
      have h0 : (0:ℝ) ≤ ((R / m : ℕ) : ℝ) := by positivity
      calc _ ≤ ((R / m : ℕ) : ℝ) * ((R / m : ℕ) : ℝ) := hc'
        _ ≤ ((R : ℝ) / m) * ((R : ℝ) / m) := mul_le_mul hq hq h0 (by positivity)
        _ = _ := by ring
    have h3 : (NC.card : ℝ) ≤ (R : ℝ) ^ 2 * ∑ m ∈ Icc 2 R, (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [mul_sum]
      calc (NC.card : ℝ) ≤ ((∑ m ∈ Icc 2 R,
            (S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2)).card : ℕ) : ℝ) := by exact_mod_cast h1
        _ = ∑ m ∈ Icc 2 R, ((S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2)).card : ℝ) := by
            push_cast; rfl
        _ ≤ _ := sum_le_sum h2
    have := sum_inv_sq_le' R
    nlinarith [sq_nonneg (R : ℝ)]
  have hcard := card_le_card hsub
  have hu : (C R ∪ B1 ∪ B2 ∪ NC).card ≤ (C R).card + B1.card + B2.card + NC.card := by
    calc _ ≤ (C R ∪ B1 ∪ B2).card + NC.card := card_union_le _ _
      _ ≤ (C R ∪ B1).card + B2.card + NC.card := by gcongr; exact card_union_le _ _
      _ ≤ _ := by gcongr; exact card_union_le _ _
  have : (R ^ 2 : ℕ) ≤ (C R).card + B1.card + B2.card + NC.card := hScard ▸ hcard.trans hu
  have : (R : ℝ) ^ 2 ≤ (C R).card + B1.card + B2.card + NC.card := by exact_mod_cast this
  linarith


def box (L : ℕ) : Finset (ℤ × ℤ) := Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L

def cr (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

noncomputable def r0 (c α β : ℤ) : ℤ := -c * Int.gcdB α β
noncomputable def q0 (c α β : ℤ) : ℤ := (c + β * r0 c α β) / α
noncomputable def ta (L : ℕ) (c α β : ℤ) : ℝ := ((-(c : ℝ) / β - L / 16) - r0 c α β) / α
noncomputable def tT (L : ℕ) (c α β : ℤ) : Finset ℤ :=
  Ico ⌈ta L c α β⌉ (⌈ta L c α β⌉ + ⌊(L : ℝ) / (8 * α)⌋)
noncomputable def wt (c α β t : ℤ) : ℤ × ℤ := (r0 c α β + α * t, q0 c α β + β * t)

lemma alpha_mul_q0 (c α β : ℤ) (hcop : Int.gcd α β = 1) :
    α * q0 c α β = c + β * r0 c α β := by
  unfold q0
  apply Int.mul_ediv_cancel'
  have h := Int.gcd_eq_gcd_ab α β
  rw [hcop] at h
  refine ⟨c * Int.gcdA α β, ?_⟩
  unfold r0
  have : c = c * (α * Int.gcdA α β + β * Int.gcdB α β) := by rw [← h]; ring
  linear_combination this

lemma cr_wt (c α β t : ℤ) (hcop : Int.gcd α β = 1) :
    α * (wt c α β t).2 - β * (wt c α β t).1 = c := by
  have := alpha_mul_q0 c α β hcop
  simp only [wt]
  linear_combination this

lemma card_tT (L : ℕ) (c α β : ℤ) (hα : 0 < α) (h8 : 8 * α ≤ L) :
    (L : ℝ) / (16 * α) ≤ (tT L c α β).card := by
  unfold tT
  rw [Int.card_Ico, add_sub_cancel_left]
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have h1 : (1 : ℝ) ≤ (L : ℝ) / (8 * α) := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by linarith : 1 * (8 * α : ℤ) ≤ L)
  have hf := Int.floor_le ((L : ℝ) / (8 * α))
  have hf2 := Int.lt_floor_add_one ((L : ℝ) / (8 * α))
  have hpos : (0 : ℤ) ≤ ⌊(L : ℝ) / (8 * α)⌋ := Int.floor_nonneg.2 (by linarith)
  have : ((⌊(L : ℝ) / (8 * α)⌋.toNat : ℕ) : ℝ) = (⌊(L : ℝ) / (8 * α)⌋ : ℝ) := by
    rw [show ((⌊(L : ℝ) / (8 * α)⌋.toNat : ℕ) : ℝ) = (((⌊(L : ℝ) / (8 * α)⌋.toNat : ℕ) : ℤ) : ℝ) by
      norm_cast, Int.toNat_of_nonneg hpos]
  rw [this]
  have e : (L : ℝ) / (16 * α) = (L : ℝ) / (8 * α) / 2 := by field_simp; ring
  rw [e]
  have hone : (1 : ℝ) ≤ (⌊(L : ℝ) / (8 * α)⌋ : ℝ) := by
    exact_mod_cast Int.le_floor.2 (by exact_mod_cast h1)
  linarith

/-- The points produced lie in the box. -/
lemma wt_mem (L : ℕ) (c α β : ℤ) (hcop : Int.gcd α β = 1) (hα : 0 < α) (hβ : 0 < β) (hβα : β ≤ 16 * α)
    (hc0 : 0 ≤ c) (hc : (c : ℝ) / β ≤ L / 2) (t : ℤ) (ht : t ∈ tT L c α β) :
    wt c α β t ∈ box L := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  unfold tT at ht
  rw [mem_Ico] at ht
  have ht1 : ta L c α β ≤ (t : ℝ) := (Int.ceil_le.1 ht.1)
  have ht2 : (t : ℝ) ≤ ta L c α β + (L : ℝ) / (8 * α) := by
    have h := ht.2
    have h' : (t : ℝ) + 1 ≤ ⌈ta L c α β⌉ + ⌊(L : ℝ) / (8 * α)⌋ := by exact_mod_cast h
    have := Int.ceil_lt_add_one (ta L c α β)
    have := Int.floor_le ((L : ℝ) / (8 * α))
    linarith
  -- w1 = r + α t ∈ [x_c - L/16, x_c + L/16]
  set x := (r0 c α β : ℝ) + α * t with hx
  have hx1 : -(c : ℝ) / β - L / 16 ≤ x := by
    have : α * ta L c α β = -(c : ℝ) / β - L / 16 - r0 c α β := by
      unfold ta; field_simp
    have := mul_le_mul_of_nonneg_left ht1 hα'.le
    linarith
  have hx2 : x ≤ -(c : ℝ) / β + L / 16 := by
    have : α * (ta L c α β + (L : ℝ) / (8 * α)) = -(c : ℝ) / β - L / 16 - r0 c α β + L / 8 := by
      unfold ta; field_simp
    have := mul_le_mul_of_nonneg_left ht2 hα'.le
    linarith
  have hcnn : (0 : ℝ) ≤ (c : ℝ) / β := by
    have : (0:ℝ) ≤ c := by exact_mod_cast hc0
    positivity
  have hneg : -(c : ℝ) / β = -((c : ℝ) / β) := by ring
  -- second coordinate
  have hq : (α : ℝ) * (q0 c α β : ℝ) = c + β * (r0 c α β : ℝ) := by
    exact_mod_cast alpha_mul_q0 c α β hcop
  set y := (q0 c α β : ℝ) + β * t with hydef
  have hy : (α : ℝ) * y = c + β * x := by rw [hydef, hx]; linear_combination hq
  have hβc : (β : ℝ) * (-(c : ℝ) / β) = -c := by field_simp
  have hbx1 : -(c : ℝ) - β * (L / 16) ≤ β * x := by
    have := mul_le_mul_of_nonneg_left hx1 hβ'.le
    nlinarith
  have hbx2 : β * x ≤ -(c : ℝ) + β * (L / 16) := by
    have := mul_le_mul_of_nonneg_left hx2 hβ'.le
    nlinarith
  have hβα' : (β : ℝ) ≤ 16 * α := by exact_mod_cast hβα
  have hL0 : (0 : ℝ) ≤ L := by positivity
  have hy1 : -(L : ℝ) ≤ y := by
    by_contra hcon
    push Not at hcon
    have : (α : ℝ) * y < α * (-(L : ℝ)) := mul_lt_mul_of_pos_left hcon hα'
    nlinarith
  have hy2 : y ≤ (L : ℝ) := by
    by_contra hcon
    push Not at hcon
    have : (α : ℝ) * (L : ℝ) < α * y := mul_lt_mul_of_pos_left hcon hα'
    nlinarith
  have hx1' : -(L : ℝ) ≤ x := by linarith
  have hx2' : x ≤ (L : ℝ) := by linarith
  simp only [box, wt, mem_product, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have : ((-(L : ℤ) : ℤ) : ℝ) ≤ ((r0 c α β + α * t : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((r0 c α β + α * t : ℤ) : ℝ) ≤ ((L : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((-(L : ℤ) : ℤ) : ℝ) ≤ ((q0 c α β + β * t : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((q0 c α β + β * t : ℤ) : ℝ) ≤ ((L : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this


def Q (L : ℕ) (M : ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (box L ×ˢ box L).filter (fun vw => cr vw.1 vw.2 = M)

/-- The index set of the construction. -/
noncomputable def I (L k M : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ × ℕ, ℤ) :=
  (Icc 1 k).sigma (fun d => (C (L / (8 * d))).sigma
    (fun ab => tT L ((M / d : ℕ) : ℤ) ab.1 ab.2))

noncomputable def F (M : ℕ) (x : Σ _ : ℕ, Σ _ : ℕ × ℕ, ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((((x.1 * x.2.1.1 : ℕ) : ℤ), ((x.1 * x.2.1.2 : ℕ) : ℤ)),
    wt ((M / x.1 : ℕ) : ℤ) x.2.1.1 x.2.1.2 x.2.2)

lemma mem_C_facts {L d : ℕ} {ab : ℕ × ℕ} (hab : ab ∈ C (L / (8 * d))) :
    1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ ab.1 ≤ L / (8 * d) ∧ ab.2 ≤ L / (8 * d) ∧
      Nat.Coprime ab.1 ab.2 ∧ L / (8 * d) ≤ 16 * ab.1 ∧ L / (8 * d) ≤ 16 * ab.2 := by
  simp only [C, mem_filter, mem_product, mem_Icc] at hab
  exact ⟨hab.1.1.1, hab.1.2.1, hab.1.1.2, hab.1.2.2, hab.2.1, hab.2.2.1, hab.2.2.2⟩

lemma R_lower {L k d : ℕ} (hk : 8 * k ≤ L) (hd : d ∈ Icc 1 k) : (L : ℝ) / (16 * d) ≤ ((L / (8 * d) : ℕ) : ℝ) := by
  have hd1 : 1 ≤ d := (mem_Icc.1 hd).1
  have hdk : d ≤ k := (mem_Icc.1 hd).2
  have h8 : 8 * d ≤ L := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  have hlt := Nat.lt_div_mul_add (a := L) (b := 8 * d) (by omega)
  have hone : 1 ≤ L / (8 * d) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h1 : (L : ℝ) < (L / (8 * d) : ℕ) * (8 * d) + 8 * d := by exact_mod_cast hlt
  have h2 : (1 : ℝ) ≤ (L / (8 * d) : ℕ) := by exact_mod_cast hone
  rw [div_le_iff₀ (by positivity)]
  nlinarith

section
variable (L k M : ℕ) (hdiv : ∀ d ∈ Icc 1 k, d ∣ M) (hk : 8 * k ≤ L)
  (hM : 512 * (M : ℝ) ≤ (L : ℝ) ^ 2)
include hdiv hk hM

lemma F_mapsTo : Set.MapsTo (F M) (I L k M) (Q L M) := by
  rintro ⟨d, ab, t⟩ hx
  simp only [I, coe_sigma, Set.mem_sigma_iff, mem_coe] at hx
  obtain ⟨hd, hab, ht⟩ := hx
  obtain ⟨ha1, hb1, haR, hbR, hcop, hRa, hRb⟩ := mem_C_facts hab
  have hd1 : 1 ≤ d := (mem_Icc.1 hd).1
  have hdk : d ≤ k := (mem_Icc.1 hd).2
  have hdM := hdiv d hd
  have hRL : d * (L / (8 * d)) ≤ L := by
    have := Nat.div_mul_le_self L (8 * d)
    nlinarith
  have hcop' : Int.gcd (ab.1 : ℤ) (ab.2 : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hcop
  have hLpos : (0 : ℝ) < L := by
    have : 8 ≤ L := by omega
    exact_mod_cast (by omega : 0 < L)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  have hcreal : (((M / d : ℕ) : ℤ) : ℝ) = (M : ℝ) / d := by
    rw [Int.cast_natCast]; exact Nat.cast_div hdM (by positivity)
  have hβ' : (0 : ℝ) < ab.2 := by exact_mod_cast hb1
  have hcβ : (((M / d : ℕ) : ℤ) : ℝ) / ((ab.2 : ℤ) : ℝ) ≤ L / 2 := by
    rw [hcreal]
    have hR := R_lower hk hd
    have hRb' : (((L / (8 * d)) : ℕ) : ℝ) ≤ 16 * (ab.2 : ℝ) := by exact_mod_cast hRb
    push_cast
    rw [div_div, div_le_iff₀ (by positivity)]
    have : (L : ℝ) / (16 * d) ≤ 16 * ab.2 := hR.trans hRb'
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  unfold F Q
  refine mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, ?_⟩
  · simp only [box, mem_product, mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
    · have : d * ab.1 ≤ L := le_trans (Nat.mul_le_mul_left d haR) hRL
      exact_mod_cast this
    · have : d * ab.2 ≤ L := le_trans (Nat.mul_le_mul_left d hbR) hRL
      exact_mod_cast this
  · apply wt_mem L _ _ _ hcop' (by exact_mod_cast ha1) (by exact_mod_cast hb1)
      (by exact_mod_cast (by omega : ab.2 ≤ 16 * ab.1)) (by positivity) hcβ t ht
  · have h := cr_wt ((M / d : ℕ) : ℤ) ab.1 ab.2 t hcop'
    simp only [cr, Nat.cast_mul]
    have hMd : ((M / d : ℕ) : ℤ) * d = M := by exact_mod_cast Nat.div_mul_cancel hdM
    linear_combination (d : ℤ) * h + hMd

omit hdiv hk hM in
lemma F_injOn : Set.InjOn (F M) (I L k M) := by
  rintro ⟨d, ⟨a, b⟩, t⟩ hx ⟨d', ⟨a', b'⟩, t'⟩ hx' heq
  simp only [I, coe_sigma, Set.mem_sigma_iff, mem_coe] at hx hx'
  obtain ⟨hd, hab, ht⟩ := hx
  obtain ⟨hd', hab', ht'⟩ := hx'
  obtain ⟨ha1, hb1, -, -, hcop, -, -⟩ := mem_C_facts hab
  obtain ⟨ha1', hb1', -, -, hcop', -, -⟩ := mem_C_facts hab'
  simp only [F, Prod.mk.injEq] at heq
  obtain ⟨⟨h1, h2⟩, h3⟩ := heq
  have h1' : d * a = d' * a' := by exact_mod_cast h1
  have h2' : d * b = d' * b' := by exact_mod_cast h2
  have hdd : d = d' := by
    have e1 : Nat.gcd (d * a) (d * b) = d := by rw [Nat.gcd_mul_left, hcop, mul_one]
    have e2 : Nat.gcd (d' * a') (d' * b') = d' := by rw [Nat.gcd_mul_left, hcop', mul_one]
    rw [← e1, ← e2, h1', h2']
  subst hdd
  have hd1 : 1 ≤ d := (mem_Icc.1 hd).1
  have haa : a = a' := Nat.eq_of_mul_eq_mul_left (by omega) h1'
  have hbb : b = b' := Nat.eq_of_mul_eq_mul_left (by omega) h2'
  subst haa; subst hbb
  simp only [wt, Prod.mk.injEq] at h3
  have : (a : ℤ) * t = a * t' := by linarith [h3.1]
  have htt : t = t' := Int.eq_of_mul_eq_mul_left (by exact_mod_cast (by omega : a ≠ 0)) this
  subst htt
  rfl

omit hdiv hM in
lemma card_I : (L : ℝ) ^ 2 * (harmonic k : ℝ) / 2048 ≤ (I L k M).card := by
  rw [I, card_sigma]
  push_cast
  rw [harmonic_eq_sum_Icc]
  push_cast
  rw [mul_sum, sum_div]
  apply sum_le_sum
  intro d hd
  rw [card_sigma]
  push_cast
  have hd1 : 1 ≤ d := (mem_Icc.1 hd).1
  have hdk : d ≤ k := (mem_Icc.1 hd).2
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  set R := L / (8 * d) with hRdef
  have hR := R_lower hk hd
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le (by
    have : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity) hR
  have hRL : 8 * R ≤ L := by
    have := Nat.div_mul_le_self L (8 * d)
    nlinarith
  have h1 : ∀ ab ∈ C R, (L : ℝ) / (16 * R) ≤ ((tT L ((M / d : ℕ) : ℤ) ab.1 ab.2).card : ℝ) := by
    intro ab hab
    obtain ⟨ha1, -, haR, -, -, -, -⟩ := mem_C_facts hab
    have h8 : 8 * (ab.1 : ℤ) ≤ L := by exact_mod_cast (by omega : 8 * ab.1 ≤ L)
    have := card_tT L ((M / d : ℕ) : ℤ) ab.1 ab.2 (by exact_mod_cast ha1) h8
    refine le_trans ?_ this
    have ha' : (0:ℝ) < ab.1 := by exact_mod_cast ha1
    have haR' : (ab.1 : ℝ) ≤ R := by exact_mod_cast haR
    push_cast
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h2 := sum_le_sum h1
  rw [sum_const, nsmul_eq_mul] at h2
  have h3 := card_C R
  refine le_trans ?_ h2
  -- (L^2 * d⁻¹)/2048 ≤ |C R| * L/(16 R)
  have hL0 : (0 : ℝ) ≤ L := by positivity
  have e : ((C R).card : ℝ) * ((L : ℝ) / (16 * R)) = ((C R).card : ℝ) * L / (16 * R) := by ring
  rw [e, le_div_iff₀ (by positivity)]
  have hR' : (L : ℝ) ≤ 16 * d * R := by
    rw [div_le_iff₀ (by positivity)] at hR; linarith
  have : (L : ℝ) ^ 2 * (d : ℝ)⁻¹ / 2048 * (16 * R) = L * (L / d) * R / 128 := by
    field_simp; ring
  rw [this]
  have hLd : (L : ℝ) / d ≤ 16 * R := by rw [div_le_iff₀ hd']; linarith
  have := mul_le_mul_of_nonneg_left hLd hL0
  nlinarith [mul_le_mul_of_nonneg_right h3 hL0]

lemma card_Q : (L : ℝ) ^ 2 * (harmonic k : ℝ) / 2048 ≤ (Q L M).card := by
  refine (card_I L k M hk).trans ?_
  exact_mod_cast card_le_card_of_injOn (F M) (F_mapsTo L k M hdiv hk hM) (F_injOn L k M)

end


lemma triangle_area_eq' (a b c : ℝ²) :
    EuclideanGeometry.triangle_area a b c =
      ((a 0 - c 0) * (b 1 - c 1) - (b 0 - c 0) * (a 1 - c 1)) / 2 := by
  unfold EuclideanGeometry.triangle_area
  rw [Orientation.areaForm_to_volumeForm]
  have h : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation =
      Module.Oriented.positiveOrientation := rfl
  rw [Module.Oriented.positiveOrientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) h]
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis]

noncomputable def E (z : ℤ × ℤ) : ℝ² := !₂[(z.1 : ℝ), (z.2 : ℝ)]

@[simp] lemma E_zero (z : ℤ × ℤ) : E z 0 = z.1 := by simp [E]
@[simp] lemma E_one (z : ℤ × ℤ) : E z 1 = z.2 := by simp [E]

lemma E_inj : Function.Injective E := by
  intro z z' h
  have h0 := congrArg (fun f : ℝ² => f 0) h
  have h1 := congrArg (fun f : ℝ² => f 1) h
  simp only [E_zero, E_one, Int.cast_inj] at h0 h1
  exact Prod.ext h0 h1

def Pbase (L : ℕ) : Finset (ℤ × ℤ) := Icc (L : ℤ) (2 * L) ×ˢ Icc (L : ℤ) (2 * L)

noncomputable def Grid (L : ℕ) : Finset ℝ² := (Icc (0 : ℤ) (3 * L) ×ˢ Icc (0 : ℤ) (3 * L)).image E

lemma card_Grid (L : ℕ) : (Grid L).card ≤ (3 * L + 1) ^ 2 := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [card_product, Int.card_Icc]
  have : (3 * (L : ℤ) + 1 - 0).toNat = 3 * L + 1 := by omega
  rw [this, sq]

noncomputable def tri (x : (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ))) : Finset ℝ² :=
  {E x.1, E (x.1 + x.2.1), E (x.1 + x.2.2)}

lemma mem_Grid {L : ℕ} {p v : ℤ × ℤ} (hp : p ∈ Pbase L) (hv : v ∈ box L) :
    E (p + v) ∈ Grid L := by
  simp only [Pbase, box, mem_product, mem_Icc] at hp hv
  refine mem_image.2 ⟨p + v, ?_, rfl⟩
  simp only [mem_product, mem_Icc, Prod.fst_add, Prod.snd_add]
  omega

open scoped Classical in
lemma tri_mem {L : ℕ} {M : ℤ} (hM : 0 < M) {x : (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ))}
    (hx : x ∈ Pbase L ×ˢ Q L M) :
    tri x ∈ ((Grid L).powersetCard 3).filter (fun T =>
      ∃ p q r : ℝ², T = {p, q, r} ∧ |EuclideanGeometry.triangle_area p q r| = (M : ℝ) / 2) := by
  obtain ⟨p, v, w⟩ := x
  simp only [mem_product, Q, mem_filter] at hx
  obtain ⟨hp, ⟨hv, hw⟩, hcr⟩ := hx
  have hp0 : (0 : ℤ × ℤ) ∈ box L := by
    simp only [box, mem_product, mem_Icc, Prod.fst_zero, Prod.snd_zero]; omega
  have hpG : E p ∈ Grid L := by simpa using mem_Grid hp hp0
  have hvne : v ≠ 0 := by rintro rfl; simp [cr] at hcr; omega
  have hwne : w ≠ 0 := by rintro rfl; simp [cr] at hcr; omega
  have hvw : v ≠ w := by rintro rfl; simp [cr] at hcr; linarith [mul_comm v.1 v.2]
  rw [mem_filter, mem_powersetCard]
  refine ⟨⟨?_, ?_⟩, ⟨E p, E (p + v), E (p + w), rfl, ?_⟩⟩
  · intro z hz
    simp only [tri, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hpG
    · exact mem_Grid hp hv
    · exact mem_Grid hp hw
  · rw [tri, card_eq_three]
    refine ⟨E p, E (p + v), E (p + w), ?_, ?_, ?_, rfl⟩
    · intro h; exact hvne (by simpa using E_inj h)
    · intro h; exact hwne (by simpa using E_inj h)
    · intro h; exact hvw (by simpa using E_inj h)
  · rw [triangle_area_eq']
    simp only [E_zero, E_one, Prod.fst_add, Prod.snd_add, Int.cast_add]
    simp only [cr] at hcr
    have : ((p.1 : ℝ) - (p.1 + w.1)) * ((p.2 : ℝ) + v.2 - (p.2 + w.2)) -
        ((p.1 : ℝ) + v.1 - (p.1 + w.1)) * ((p.2 : ℝ) - (p.2 + w.2)) = M := by
      have : ((v.1 * w.2 - v.2 * w.1 : ℤ) : ℝ) = M := by exact_mod_cast hcr
      push_cast at this
      linear_combination this
    rw [this, abs_of_pos (by positivity)]

lemma count_lower (L : ℕ) (M : ℤ) (hM : 0 < M) :
    (Pbase L ×ˢ Q L M).card ≤ 27 * triangleAreaCount (Grid L) ((M : ℝ) / 2) := by
  classical
  have h := card_le_mul_card_image (Pbase L ×ˢ Q L M) 27 (f := tri) ?_
  · refine h.trans (Nat.mul_le_mul_left _ ?_)
    unfold triangleAreaCount
    apply card_le_card
    intro T hT
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hT
    have := tri_mem hM hx
    rw [mem_filter] at this ⊢
    exact this
  · intro T hT
    obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hT
    have h3 : (tri x0).card = 3 := (mem_powersetCard.1 (mem_filter.1 (tri_mem hM hx0)).1).2
    let φ : (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)) → ℝ² × ℝ² × ℝ² :=
      fun x => (E x.1, E (x.1 + x.2.1), E (x.1 + x.2.2))
    have hle := card_le_card_of_injOn φ
      (s := (Pbase L ×ˢ Q L M).filter (fun x => tri x = tri x0))
      (t := tri x0 ×ˢ tri x0 ×ˢ tri x0) ?_ ?_
    · rw [card_product, card_product, h3] at hle
      exact hle
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx
      rw [← hx.2]
      simp [φ, tri]
    · intro x _ y _ hxy
      simp only [φ, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      have e1 := E_inj h1
      have e2 := E_inj h2
      have e3 := E_inj h3
      rw [e1] at e2 e3
      have e2' := add_left_cancel e2
      have e3' := add_left_cancel e3
      exact Prod.ext e1 (Prod.ext e2' e3')


lemma triangleAreaCount_mono {P P' : Finset ℝ²} (h : P ⊆ P') (a : ℝ) :
    triangleAreaCount P a ≤ triangleAreaCount P' a := by
  classical
  unfold triangleAreaCount
  exact card_le_card (filter_subset_filter _ (powersetCard_mono h))

lemma main_bound (L k n : ℕ) (hk : 8 * k ≤ L) (hM : 512 * (k.factorial : ℝ) ≤ (L : ℝ) ^ 2)
    (hn : (3 * L + 1) ^ 2 ≤ n) :
    (L : ℝ) ^ 4 * Real.log (k + 1) / 55296 ≤ g n := by
  have hdiv : ∀ d ∈ Icc 1 k, d ∣ k.factorial := fun d hd =>
    Nat.dvd_factorial (mem_Icc.1 hd).1 (mem_Icc.1 hd).2
  have hQ := card_Q L k k.factorial hdiv hk hM
  have hMpos : (0 : ℤ) < (k.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos k
  have hc := count_lower L (k.factorial : ℤ) hMpos
  obtain ⟨t, hGt, htn⟩ := Infinite.exists_superset_card_eq (Grid L) n ((card_Grid L).trans hn)
  have ha : (0 : ℝ) < ((k.factorial : ℤ) : ℝ) / 2 := by
    have : (0 : ℝ) < ((k.factorial : ℤ) : ℝ) := by exact_mod_cast hMpos
    positivity
  have h1 := triangleAreaCount_mono hGt (((k.factorial : ℤ) : ℝ) / 2)
  have h2 := triangleAreaCount_le_g t ha
  rw [htn] at h2
  have hPb : (Pbase L).card = (L + 1) ^ 2 := by
    rw [Pbase, card_product, Int.card_Icc]
    have : (2 * (L : ℤ) + 1 - L).toNat = L + 1 := by omega
    rw [this, sq]
  rw [card_product, hPb] at hc
  have hchain : ((L + 1) ^ 2 * (Q L (k.factorial : ℤ)).card : ℝ) ≤ 27 * (g n : ℝ) := by
    have : (L + 1) ^ 2 * (Q L (k.factorial : ℤ)).card ≤ 27 * g n :=
      hc.trans (Nat.mul_le_mul_left _ (h1.trans h2))
    exact_mod_cast this
  have hH : Real.log (k + 1) ≤ (harmonic k : ℝ) := by
    have := log_add_one_le_harmonic k
    push_cast at this
    exact this
  have hQ' : (L : ℝ) ^ 2 * Real.log (k + 1) / 2048 ≤ (Q L (k.factorial : ℤ)).card := by
    refine le_trans ?_ hQ
    have : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hH this
    linarith
  have hL1 : (L : ℝ) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ L := by positivity
    nlinarith
  have hlog : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  have hQnn : (0 : ℝ) ≤ (L : ℝ) ^ 2 * Real.log (k + 1) / 2048 := by positivity
  have : (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 * Real.log (k + 1) / 2048) ≤
      ((L : ℝ) + 1) ^ 2 * (Q L (k.factorial : ℤ)).card :=
    mul_le_mul hL1 hQ' hQnn (by positivity)
  nlinarith


lemma exp_eleven : (32768 : ℝ) ≤ Real.exp 11 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 11 = Real.exp 1 ^ 11 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have : (2.7 : ℝ) ^ 11 ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) (by linarith) 11
  have h2 : (32768 : ℝ) ≤ (2.7 : ℝ) ^ 11 := by norm_num
  linarith

lemma factorial_bound (y : ℝ) (hy : 121 ≤ y) :
    32768 * ((⌊√y⌋₊).factorial : ℝ) ≤ Real.exp y := by
  set k := ⌊√y⌋₊
  have hy0 : 0 ≤ y := by linarith
  have hs11 : 11 ≤ √y := by
    rw [show (11 : ℝ) = √121 by rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hy
  have hks : (k : ℝ) ≤ √y := Nat.floor_le (Real.sqrt_nonneg y)
  have hspos : 0 < √y := by linarith
  have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have h2 : (k : ℝ) ^ k ≤ (√y) ^ k := pow_le_pow_left₀ (by positivity) hks k
  have h3 : (√y) ^ k = Real.exp (k * Real.log √y) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hlogs : 0 ≤ Real.log √y := Real.log_nonneg (by linarith)
  have hlogs2 : Real.log √y ≤ √y - 1 := Real.log_le_sub_one_of_pos hspos
  have h4 : (k : ℝ) * Real.log √y ≤ √y * (√y - 1) :=
    mul_le_mul hks hlogs2 hlogs (by positivity)
  have h5 : √y * (√y - 1) = y - √y := by
    rw [mul_sub, Real.mul_self_sqrt hy0, mul_one]
  have h6 : Real.exp (k * Real.log √y) ≤ Real.exp (y - √y) := by
    rw [Real.exp_le_exp]; linarith
  have h7 : 32768 * Real.exp (y - √y) ≤ Real.exp y := by
    have : Real.exp y = Real.exp (y - √y) * Real.exp √y := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have : (32768 : ℝ) ≤ Real.exp √y :=
      exp_eleven.trans (Real.exp_le_exp.2 hs11)
    nlinarith [Real.exp_pos (y - √y)]
  nlinarith [Real.exp_pos (y - √y)]

end PurdyConstruction

/--
Erdős and Purdy [ErPu71] proved
$$n^2\log\log n \ll g(n) \ll n^{5/2}.$$

This is the lower bound.
-/
theorem erdos_1086.variants.erdos_purdy_lower :
    (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (Real.log n)) =O[atTop] fun n : ℕ ↦ (g n : ℝ) := by
  have hlog : ∀ᶠ n : ℕ in atTop, (121 : ℝ) ≤ Real.log n :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 121).mono
      (fun n h => by simpa using h)
  have hbig : ∀ᶠ n : ℕ in atTop, 2 ^ 26 ≤ n := eventually_ge_atTop _
  refine Asymptotics.IsBigO.of_bound 452984832 ?_
  filter_upwards [hlog, hbig] with n hn1 hn2
  set y := Real.log (n : ℝ) with hy
  set k := ⌊√y⌋₊ with hkdef
  set s := Nat.sqrt n with hsdef
  set L := s / 4 with hLdef
  have hn' : (2 : ℝ) ^ 26 ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith [show (0:ℝ) < 2 ^ 26 by norm_num]
  have hsqn : (8192 : ℝ) ≤ √(n : ℝ) := by
    rw [show (8192 : ℝ) = √((2 : ℝ) ^ 26) by
      rw [show ((2 : ℝ) ^ 26) = 8192 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hn'
  have hsq_sq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hnpos.le
  -- `s` versus `√n`
  have hs1 : √(n : ℝ) < s + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have := Nat.lt_succ_sqrt' n
    exact_mod_cast this
  have hs2 : (s : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hL4 : s < 4 * L + 4 := by omega
  have hL4' : (s : ℝ) < 4 * L + 4 := by exact_mod_cast hL4
  have hL : √(n : ℝ) / 8 ≤ L := by linarith
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : 1 ≤ L := by
    have : (0 : ℝ) < L := hLpos
    exact_mod_cast this
  have hn3 : (3 * L + 1) ^ 2 ≤ n := by
    have : 3 * L + 1 ≤ s := by omega
    calc (3 * L + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left this 2
      _ ≤ n := Nat.sqrt_le' n
  -- `8k ≤ L`
  have hy0 : 0 ≤ y := by linarith
  have hylog : y ≤ 2 * √(n : ℝ) := by
    have := Real.log_le_rpow_div (x := (n : ℝ)) hnpos.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this
    linarith
  have hyn : y ≤ (√(n : ℝ) / 64) ^ 2 := by
    have : (√(n : ℝ) / 64) ^ 2 = n / 4096 := by
      rw [div_pow, Real.sq_sqrt hnpos.le]; norm_num
    rw [this]
    nlinarith
  have hsy : √y ≤ √(n : ℝ) / 64 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hyn
  have hks : (k : ℝ) ≤ √y := Nat.floor_le (Real.sqrt_nonneg y)
  have hk8 : 8 * k ≤ L := by
    have : (8 * k : ℝ) ≤ L := by linarith
    exact_mod_cast this
  -- `512 k! ≤ L²`
  have hfac := PurdyConstruction.factorial_bound y hn1
  rw [hy, Real.exp_log hnpos] at hfac
  have hL2 : (n : ℝ) / 64 ≤ (L : ℝ) ^ 2 := by
    have : (√(n : ℝ) / 8) ^ 2 = n / 64 := by
      rw [div_pow, Real.sq_sqrt hnpos.le]; norm_num
    rw [← this]
    exact pow_le_pow_left₀ (by positivity) hL 2
  have hM : 512 * (k.factorial : ℝ) ≤ (L : ℝ) ^ 2 := by linarith
  have hmain := PurdyConstruction.main_bound L k n hk8 hM hn3
  -- `log (k+1) ≥ (1/2) log y`
  have hk1 : √y ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hy121 : (1 : ℝ) ≤ y := by linarith
  have hsypos : 0 < √y := Real.sqrt_pos.2 (by linarith)
  have hlogk : Real.log y / 2 ≤ Real.log ((k : ℝ) + 1) := by
    have := Real.log_le_log hsypos hk1
    rw [Real.log_sqrt hy0] at this
    exact this
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy121
  have hL4b : (n : ℝ) ^ 2 / 4096 ≤ (L : ℝ) ^ 4 := by
    have : (L : ℝ) ^ 4 = ((L : ℝ) ^ 2) ^ 2 := by ring
    rw [this]
    have := pow_le_pow_left₀ (by positivity) hL2 2
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have hprod : (n : ℝ) ^ 2 / 4096 * (Real.log y / 2) ≤ (L : ℝ) ^ 4 * Real.log ((k : ℝ) + 1) :=
    mul_le_mul hL4b hlogk (by positivity) (by positivity)
  have hmain' : (L : ℝ) ^ 4 * Real.log ((k : ℝ) + 1) ≤ 55296 * g n := by
    linarith
  nlinarith

end Erdos1086
