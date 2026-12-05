module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic

/-!
# Erdős Problem 105: line blocking

Upstream: `FormalConjectures/ErdosProblems/105.lean` (google-deepmind/formal-conjectures
@ 5df6107b116f).

* `Erdos105.erdos_105.variants.hickerson` is proved. The counterexample is the integer
  configuration with 8 points in `A` and 6 points in `B` obtained from Core_65536's `n - 4`
  counterexample (erdosproblems.com forum, thread 105, 24 July 2026) by deleting two points of `A`.
  Every line through two points of `A` contains a point of `B`, which is checked by exact integer
  arithmetic.
* `Erdos105.erdos_105.variants.beck_szemeredi_trotter` is reduced to Beck's theorem
  (`erdos_105.variants.beck_szemeredi_trotter_of_mainBound`). The hypothesis `BeckMainBound` is the
  statement `Erdos211.MainBound` of upstream `FormalConjectures/ErdosProblems/211.lean`, with
  `IsLine` and `determinedLines` unfolded so that this module stays standalone.
-/

@[expose] public section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos105

/-! ### Hickerson: the statement fails with `n - 2` -/

/-- An integer point as a point of the plane. -/
noncomputable def lbPt (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]

lemma lbPt_injective : Function.Injective lbPt := by
  intro p q h
  have h0 := congrArg (fun v : ℝ² => v 0) h
  have h1 := congrArg (fun v : ℝ² => v 1) h
  simp [lbPt] at h0 h1
  exact Prod.ext h0 h1

/-- A vanishing integer determinant puts the third point on the line through the first two. -/
lemma lbPt_mem_line (a b c : ℤ × ℤ) (hab : a ≠ b)
    (h : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) = 0) :
    lbPt c ∈ line[ℝ, lbPt a, lbPt b] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have hR : ((b.1 - a.1 : ℤ) : ℝ) * ((c.2 - a.2 : ℤ) : ℝ) -
      ((b.2 - a.2 : ℤ) : ℝ) * ((c.1 - a.1 : ℤ) : ℝ) = 0 := by
    exact_mod_cast h
  push_cast at hR
  by_cases hx : b.1 = a.1
  · have hy : b.2 ≠ a.2 := fun hy => hab (Prod.ext hx.symm hy.symm)
    have hyR : ((b.2 : ℝ) - a.2) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hy)
    have hxR : (b.1 : ℝ) = a.1 := by exact_mod_cast hx
    have hc : (c.1 : ℝ) = a.1 := by
      rw [hxR] at hR
      have : ((b.2 : ℝ) - a.2) * ((c.1 : ℝ) - a.1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hyR
      · linarith
    refine ⟨((c.2 : ℝ) - a.2) / ((b.2 : ℝ) - a.2), ?_⟩
    ext i
    fin_cases i
    · simp [lbPt, AffineMap.lineMap_apply, hxR, hc]
    · simp [lbPt, AffineMap.lineMap_apply]
      field_simp
      ring
  · have hxR : ((b.1 : ℝ) - a.1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx)
    refine ⟨((c.1 : ℝ) - a.1) / ((b.1 : ℝ) - a.1), ?_⟩
    ext i
    fin_cases i
    · simp [lbPt, AffineMap.lineMap_apply]
      field_simp
      ring
    · simp [lbPt, AffineMap.lineMap_apply]
      field_simp
      linear_combination (-1 : ℝ) * hR

/-- A nonzero integer determinant makes three points non-collinear. -/
lemma lbPt_not_collinear (a b c : ℤ × ℤ)
    (h : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) :
    ¬ Collinear ℝ ({lbPt a, lbPt b, lbPt c} : Set ℝ²) := by
  intro hcol
  have hab : lbPt a ≠ lbPt b := by
    intro he
    have := lbPt_injective he
    subst this
    simp at h
  have hm := hcol.mem_affineSpan_of_mem_of_ne (p₃ := lbPt c) (by simp) (by simp) (by simp) hab
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hm
  obtain ⟨r, hr⟩ := hm
  have h0 := congrArg (fun v : ℝ² => v 0) hr
  have h1 := congrArg (fun v : ℝ² => v 1) hr
  simp [lbPt, AffineMap.lineMap_apply] at h0 h1
  apply h
  have : ((b.1 : ℝ) - a.1) * ((c.2 : ℝ) - a.2) - ((b.2 : ℝ) - a.2) * ((c.1 : ℝ) - a.1) = 0 := by
    rw [← h0, ← h1]; ring
  exact_mod_cast this

/-- The 8 points of `A`. -/
def hickA : List (ℤ × ℤ) :=
  [(168, 0), (280, 560), (280, 140), (420, 630), (360, 240), (504, 672), (280, -280), (420, 0)]

/-- The 6 blocking points of `B`. -/
def hickB : List (ℤ × ℤ) :=
  [(0, 420), (840, 3360), (336, 336), (280, 0), (420, 315), (-840, -2520)]

lemma hick_block : ∀ p ∈ hickA, ∀ q ∈ hickA, p ≠ q → ∃ c ∈ hickB,
    (q.1 - p.1) * (c.2 - p.2) - (q.2 - p.2) * (c.1 - p.1) = 0 := by
  decide

/--
A construction of Hickerson shows that this fails with $n-2$.
-/
theorem erdos_105.variants.hickerson : ¬ ∀ A B : Finset ℝ², Disjoint A B →
    A.card = B.card + 2 → ¬ Collinear ℝ (A : Set ℝ²) →
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] := by
  intro h
  have hd : Disjoint (hickA.toFinset.image lbPt) (hickB.toFinset.image lbPt) := by
    rw [Finset.disjoint_image lbPt_injective]; decide
  have hc : (hickA.toFinset.image lbPt).card = (hickB.toFinset.image lbPt).card + 2 := by
    rw [Finset.card_image_of_injective _ lbPt_injective,
      Finset.card_image_of_injective _ lbPt_injective]
    decide
  have hn : ¬ Collinear ℝ ((hickA.toFinset.image lbPt : Finset ℝ²) : Set ℝ²) := by
    intro hcol
    apply lbPt_not_collinear (168, 0) (280, 560) (280, 140) (by decide)
    apply hcol.subset
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [Finset.mem_coe, Finset.mem_image]
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, by decide, rfl⟩
    · exact ⟨_, by decide, rfl⟩
    · exact ⟨_, by decide, rfl⟩
  obtain ⟨p, hp, q, hq, hpq, hb⟩ := h _ _ hd hc hn
  rw [Finset.mem_image] at hp hq
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  rw [List.mem_toFinset] at hp' hq'
  have hne : p' ≠ q' := fun e => hpq (congrArg lbPt e)
  obtain ⟨c, hcB, hcr⟩ := hick_block p' hp' q' hq' hne
  exact hb (lbPt c) (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hcB))
    (lbPt_mem_line p' q' c hne hcr)

/-! ### Beck, Szemerédi–Trotter: reduction to Beck's theorem -/

open scoped Classical in
/-- Beck's theorem in the form of `Erdos211.MainBound` (upstream
`FormalConjectures/ErdosProblems/211.lean`), with `IsLine L` unfolded to
`Module.finrank ℝ L.direction = 1` and `determinedLines s` unfolded to
`s.offDiag.image fun p => line[ℝ, p.1, p.2]`. -/
def BeckMainBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ), 1 ≤ k → k < n →
    ∀ s : Finset ℝ², s.card = n →
      (∀ L : AffineSubspace ℝ ℝ², Module.finrank ℝ L.direction = 1 →
        (s.filter fun p => p ∈ L).card ≤ n - k) →
      c * (k : ℝ) * (n : ℝ) ≤ ((s.offDiag.image fun p => line[ℝ, p.1, p.2]).card : ℝ)

open scoped Classical

lemma lb_finrank_line {a b : ℝ²} (hab : a ≠ b) :
    Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

lemma lb_line_eq {a b : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : Module.finrank ℝ L.direction = 1) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact (lb_finrank_line hab).trans hL.symm

/-- Two lines through two common distinct points coincide. -/
lemma lb_line_eq_line {a b c d : ℝ²} (hab : a ≠ b) (hc : c ∈ line[ℝ, a, b])
    (hd : d ∈ line[ℝ, a, b]) (hcd : c ≠ d) : line[ℝ, c, d] = line[ℝ, a, b] :=
  lb_line_eq (lb_finrank_line hab) hc hd hcd

/-- A set with at most two points is collinear. -/
lemma lb_three_le_card {A : Finset ℝ²} (hA : ¬ Collinear ℝ (A : Set ℝ²)) : 3 ≤ A.card := by
  by_contra hlt
  push Not at hlt
  apply hA
  rcases Nat.lt_succ_iff.mp hlt |>.lt_or_eq with h | h
  · rcases Nat.lt_succ_iff.mp h |>.lt_or_eq with h' | h'
    · have : A = ∅ := Finset.card_eq_zero.mp (by omega)
      subst this
      exact (collinear_pair ℝ (0 : ℝ²) 0).subset (by simp)
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h'
      exact (collinear_pair ℝ x x).subset (by simp)
  · obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.mp h
    simpa using collinear_pair ℝ x y

/-- If every line through two points of `A` meets `B`, and `a ∈ A` lies off a line `L`, then
`B` has at least as many points as `A` has on `L`: the lines from `a` to the points of `A ∩ L`
are distinct, and two distinct lines through `a` meet only at `a ∉ B`. -/
lemma lb_card_le_of_off_line {A B : Finset ℝ²} (hAB : Disjoint A B)
    (hblock : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∃ b ∈ B, b ∈ line[ℝ, p, q])
    {L : AffineSubspace ℝ ℝ²} {a : ℝ²} (ha : a ∈ A) (haL : a ∉ L) :
    (A.filter fun p => p ∈ L).card ≤ B.card := by
  have hsel : ∀ s ∈ A.filter (fun p => p ∈ L), ∃ b ∈ B, b ∈ line[ℝ, a, s] := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have has : a ≠ s := fun e => haL (e ▸ hs.2)
    exact hblock a ha s hs.1 has
  choose! f hfB hfl using hsel
  refine Finset.card_le_card_of_injOn f (fun s hs => hfB s hs) ?_
  intro s hs t ht hst
  by_contra hne
  rw [Finset.mem_coe, Finset.mem_filter] at hs ht
  have has : a ≠ s := fun e => haL (e ▸ hs.2)
  have hat : a ≠ t := fun e => haL (e ▸ ht.2)
  set b := f s with hb
  have hbs : b ∈ line[ℝ, a, s] := hfl s (Finset.mem_filter.mpr hs)
  have hbt : b ∈ line[ℝ, a, t] := hst ▸ hfl t (Finset.mem_filter.mpr ht)
  have hbA : b ≠ a := by
    intro e
    have hbB : b ∈ B := hfB s (Finset.mem_filter.mpr hs)
    exact Finset.disjoint_left.mp hAB ha (e ▸ hbB)
  have h1 : line[ℝ, a, b] = line[ℝ, a, s] :=
    lb_line_eq_line has (left_mem_affineSpan_pair ℝ a s) hbs hbA.symm
  have h2 : line[ℝ, a, b] = line[ℝ, a, t] :=
    lb_line_eq_line hat (left_mem_affineSpan_pair ℝ a t) hbt hbA.symm
  have htmem : t ∈ line[ℝ, a, s] := h1 ▸ h2 ▸ right_mem_affineSpan_pair ℝ a t
  have h3 : line[ℝ, s, t] = line[ℝ, a, s] :=
    lb_line_eq_line has (right_mem_affineSpan_pair ℝ a s) htmem hne
  have haST : a ∈ line[ℝ, s, t] := h3 ▸ left_mem_affineSpan_pair ℝ a s
  exact haL (affineSpan_pair_le_of_mem_of_mem hs.2 ht.2 haST)

/-- A point `b ∉ A` lies on at most `|A| / 2` of the lines determined by `A`: those lines
cut `A` into disjoint pieces of size at least two. -/
lemma lb_lines_through_le {A : Finset ℝ²} {b : ℝ²} (hb : b ∉ A) :
    2 * ((A.offDiag.image fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]).filter fun L => b ∈ L).card ≤ A.card := by
  set T := (A.offDiag.image fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]).filter fun L => b ∈ L
  have hdisj : (T : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => A.filter fun p => p ∈ L) := by
    intro L hL M hM hLM
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxL hxM
    rw [Finset.mem_filter] at hxL hxM
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hL hM
    obtain ⟨⟨⟨p, q⟩, hpq, rfl⟩, hbL⟩ := hL
    obtain ⟨⟨⟨p', q'⟩, hpq', rfl⟩, hbM⟩ := hM
    rw [Finset.mem_offDiag] at hpq hpq'
    have hxb : x ≠ b := fun e => hb (e ▸ hxL.1)
    apply hLM
    rw [← lb_line_eq_line hpq.2.2 hxL.2 hbL hxb, lb_line_eq_line hpq'.2.2 hxM.2 hbM hxb]
  have hsum : ∑ L ∈ T, (A.filter fun p => p ∈ L).card ≤ A.card := by
    rw [← Finset.card_biUnion hdisj]
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨L, -, hx⟩ := hx
    exact (Finset.mem_filter.mp hx).1
  have htwo : ∀ L ∈ T, 2 ≤ (A.filter fun p => p ∈ L).card := by
    intro L hL
    rw [Finset.mem_filter, Finset.mem_image] at hL
    obtain ⟨⟨⟨p, q⟩, hpq, rfl⟩, -⟩ := hL
    rw [Finset.mem_offDiag] at hpq
    have hsub : ({p, q} : Finset ℝ²) ⊆ A.filter fun x => x ∈ line[ℝ, p, q] := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨hpq.1, left_mem_affineSpan_pair ℝ _ _⟩
      · exact ⟨hpq.2.1, right_mem_affineSpan_pair ℝ _ _⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hpq.2.2] at this
  calc 2 * T.card = ∑ _L ∈ T, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ L ∈ T, (A.filter fun p => p ∈ L).card := Finset.sum_le_sum htwo
    _ ≤ A.card := hsum

/-- If `B` blocks every line determined by `A`, then `2 |D(A)| ≤ |B| |A|`. -/
lemma lb_lines_le {A B : Finset ℝ²} (hAB : Disjoint A B)
    (hblock : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∃ b ∈ B, b ∈ line[ℝ, p, q]) :
    2 * (A.offDiag.image fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]).card ≤ B.card * A.card := by
  set D := A.offDiag.image fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]
  have hcover : D ⊆ B.biUnion fun b => D.filter fun L => b ∈ L := by
    intro L hL
    have hL' := hL
    rw [Finset.mem_image] at hL'
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := hL'
    rw [Finset.mem_offDiag] at hpq
    obtain ⟨b, hbB, hbL⟩ := hblock p hpq.1 q hpq.2.1 hpq.2.2
    rw [Finset.mem_biUnion]
    exact ⟨b, hbB, Finset.mem_filter.mpr ⟨hL, hbL⟩⟩
  calc 2 * D.card ≤ 2 * ∑ b ∈ B, (D.filter fun L => b ∈ L).card :=
        Nat.mul_le_mul_left 2 ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = ∑ b ∈ B, 2 * (D.filter fun L => b ∈ L).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _b ∈ B, A.card := by
        apply Finset.sum_le_sum
        intro b hbB
        exact lb_lines_through_le (fun hbA => Finset.disjoint_left.mp hAB hbA hbB)
    _ = B.card * A.card := by rw [Finset.sum_const, smul_eq_mul]

/--
A result independently proved by Beck [Be83] and Szemerédi and Trotter [SzTr83] (see [211])
implies it is true with $n-3$ replaced by $cn$ for some constant $c>0$.

Here: the statement of `erdos_105.variants.beck_szemeredi_trotter`, derived from Beck's theorem
`BeckMainBound` (`Erdos211.MainBound`).
-/
theorem erdos_105.variants.beck_szemeredi_trotter_of_mainBound (hBeck : BeckMainBound) :
    ∃ c > (0 : ℝ),
    ∀ A B : Finset ℝ², Disjoint A B → (B.card : ℝ) ≤ c * A.card →
      ¬ Collinear ℝ (A : Set ℝ²) →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] := by
  obtain ⟨c₀, hc₀, hB⟩ := hBeck
  refine ⟨min (c₀ / 2) (1 / 2), lt_min (by positivity) (by norm_num), ?_⟩
  intro A B hAB hcard hA
  by_contra hne
  have hblock : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∃ b ∈ B, b ∈ line[ℝ, p, q] := by
    intro p hp q hq hpq
    by_contra hnb
    push Not at hnb
    exact hne ⟨p, hp, q, hq, hpq, hnb⟩
  have hn3 := lb_three_le_card hA
  set n := A.card with hn
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hc_half : (B.card : ℝ) ≤ n / 2 :=
    hcard.trans (by nlinarith [min_le_right (c₀ / 2) (1 / 2 : ℝ)])
  by_cases hrich : ∃ L : AffineSubspace ℝ ℝ², Module.finrank ℝ L.direction = 1 ∧
      n < 2 * (A.filter fun p => p ∈ L).card
  · obtain ⟨L, hLline, hL⟩ := hrich
    have hoff : ∃ a ∈ A, a ∉ L := by
      by_contra hall
      push Not at hall
      apply hA
      rw [collinear_iff_finrank_le_one]
      have hle : vectorSpan ℝ (A : Set ℝ²) ≤ L.direction := by
        rw [AffineSubspace.direction]
        exact vectorSpan_mono ℝ (fun x hx => hall x hx)
      exact (Submodule.finrank_mono hle).trans hLline.le
    obtain ⟨a, ha, haL⟩ := hoff
    have h1 := lb_card_le_of_off_line hAB hblock ha haL
    have h2 : (n : ℝ) < 2 * (B.card : ℝ) := by
      have : n < 2 * B.card := by omega
      exact_mod_cast this
    linarith
  · push Not at hrich
    set k := n - n / 2 with hk
    have hk1 : 1 ≤ k := by omega
    have hkn : k < n := by omega
    have hlines : ∀ L : AffineSubspace ℝ ℝ², Module.finrank ℝ L.direction = 1 →
        (A.filter fun p => p ∈ L).card ≤ n - k := by
      intro L hL
      have := hrich L hL
      omega
    have hbeck := hB n k hk1 hkn A rfl hlines
    have hD := lb_lines_le hAB hblock
    have hDR : 2 * ((A.offDiag.image fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]).card : ℝ) ≤
        (B.card : ℝ) * n := by exact_mod_cast hD
    have h2k : (n : ℝ) ≤ 2 * (k : ℝ) := by
      have : n ≤ 2 * k := by omega
      exact_mod_cast this
    have hBc : (B.card : ℝ) ≤ c₀ / 2 * n :=
      hcard.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hn0 : (0 : ℝ) < n := by linarith
    have : c₀ * (k : ℝ) * n ≤ c₀ / 4 * n * n := by nlinarith
    nlinarith [mul_pos hc₀ (mul_pos hn0 hn0)]

end Erdos105
