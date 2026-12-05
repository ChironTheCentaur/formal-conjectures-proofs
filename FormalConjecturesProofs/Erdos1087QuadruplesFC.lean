module

public import Mathlib
public import FormalConjecturesProofs.Geometry2dDefs

/-!
# Erdős Problem 1087: the Erdős–Purdy bounds for degenerate quadruples

*Reference:* [erdosproblems.com/1087](https://www.erdosproblems.com/1087);
[ErPu71] Erdős, P. and Purdy, G., *Some extremal problems in geometry*. J. Combinatorial
Theory Ser. A 10 (1971), 246-252.

Upstream statement: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/1087.lean`, theorems `erdos_1087.variants.lower` and
`erdos_1087.variants.upper`. Definitions and signatures are copied verbatim (the
`@[category]`/`@[AMS]` attributes and the open `erdos_1087` are omitted). `distanceSet` and
`distinctDistances` are copied verbatim from `FormalConjecturesForMathlib/Geometry/Metric.lean`
at the same commit, placed in the `Erdos1087` namespace.

## Upper bound `f n ≤ √10 · n^{7/2}`

A degenerate `4`-set contains two distinct pairs at equal distance. Either the pairs are
disjoint (`|ab| = |cd|`, the set is `{a,b,c,d}`), or they share a point (`|ab| = |ac|`, the set
is `{a,b,c,e}` for a free fourth point `e`).

* Two circles with distinct centres meet in at most two points
  (`eq_of_dist_eq_of_dist_eq_of_finrank_eq_two`), so for every radius `r` the bipartite
  "distance `r`" relation on `P × P` has no `K_{2,3}`; the standard Cauchy–Schwarz double count
  (`kst`) gives `N_r² ≤ 3 n³` for the number `N_r` of ordered pairs at distance `r`.
  Hence `#{(a,b,c,d) : |ab| = |cd|}² ≤ 3 n⁷`.
* For distinct apexes `a ≠ a'`, a pair `(b, c)`, `b ≠ c`, with both apexes on the perpendicular
  bisector of `bc` is determined by `b` (again two circles), so the same double count gives
  `T² ≤ 2 n⁵` for the number `T` of isosceles triples, and `(n T)² ≤ 2 n⁷`.

## Lower bound `f n ≫ n³ log n`

The integer grid `[0,7X) × [0,6X)`. For an apex `a ∈ [2X,4X)²`, `1 ≤ d ≤ X`, a coprime pair
`(x, y) ∈ [1, X/d]²` and `1 ≤ k ≤ d`, put `P = d(x,y)`, `Q = k(-y,x)`, `b = a + P + Q`,
`c = a + P - Q`. Then `|ab| = |ac|` (as `P ⊥ Q`), and the parameters are recovered from
`(a, b, c)` (`d = gcd(dx, dy)`). Adding a fourth point `e` from the strip `[6X,7X) × [0,6X)`
gives a degenerate `4`-set, each one reached at most `4⁴` times. Coprime pairs have density
`≥ 1/4` (union bound over common divisors, `∑_{m≥2} 1/m² ≤ 3/4`), and `2d⌊X/d⌋ ≥ X`, so the
number of parameters is `≥ 24 X⁴ · (X²/16) · H_X ≥ (3/2) X⁶ log (X+1)`. With
`X = ⌊√n⌋ / 7` this is `≫ n³ log n`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Asymptotics
open scoped EuclideanGeometry

namespace Erdos1087

open scoped Finset

section MetricDefs

variable {X : Type*} [MetricSpace X]

/-- The set of distances determined by a finite set of points in a metric space. -/
noncomputable def distanceSet (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

/--
Given a finite set of points in a metric space, we define the number of distinct distances
between pairs of points.
-/
noncomputable def distinctDistances (points : Finset X) : ℕ :=
  #(distanceSet points)

end MetricDefs

/-- A finite set of points has a repeated distance if two of its pairs of points are the same
distance apart, that is, if it determines fewer distinct distances than it has pairs. -/
def HasRepeatedDistance (S : Finset ℝ²) : Prop :=
  distinctDistances S < S.card.choose 2

open scoped Classical in
/-- The number of degenerate four-element subsets of `P`, that is, those in which two of the six
pairwise distances are equal. -/
noncomputable def degenerateCount (P : Finset ℝ²) : ℕ :=
  ((P.powersetCard 4).filter HasRepeatedDistance).card

/-- $f(n)$: the maximum, over all sets of $n$ points in the plane, of the number of degenerate
four-element subsets. The set of values is nonempty and bounded by $\binom{n}{4}$, so `sSup` is
a true maximum. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ degenerateCount P = m}

/-- A set of `n` points has at most $\binom{n}{4}$ degenerate four-element subsets. -/
theorem degenerateCount_le (P : Finset ℝ²) : degenerateCount P ≤ P.card.choose 4 := by
  classical
  unfold degenerateCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_powersetCard 4 P).le

/-- A set of points has at most `f n` degenerate four-element subsets. -/
theorem degenerateCount_le_f (P : Finset ℝ²) : degenerateCount P ≤ f P.card := by
  refine le_csSup ⟨P.card.choose 4, ?_⟩ ⟨P, rfl, rfl⟩
  rintro m ⟨Q, hQ, rfl⟩
  exact hQ ▸ degenerateCount_le Q

/-! ## Upper bound -/

section Upper

open Finset

/-- `#{(x, y) ∈ X × Y | R x y} = ∑_{x ∈ X} #{y ∈ Y | R x y}`. -/
lemma card_filter_product {α β : Type*} (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    #((X ×ˢ Y).filter fun p => R p.1 p.2) = ∑ x ∈ X, #(Y.filter fun y => R x y) := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

/-- The Kővári–Sós–Turán double count: if any two distinct `y, y' ∈ Y` have at most `K` common
neighbours in `X`, then `N² ≤ |X| (N + K |Y|²)` for the number `N` of related pairs. -/
lemma kst {α β : Type*} [DecidableEq β] (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] (K : ℕ)
    (hK : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → #(X.filter fun x => R x y ∧ R x y') ≤ K) :
    #((X ×ˢ Y).filter fun p => R p.1 p.2) ^ 2 ≤
      #X * (#((X ×ˢ Y).filter fun p => R p.1 p.2) + K * #Y ^ 2) := by
  set N := #((X ×ˢ Y).filter fun p => R p.1 p.2) with hN
  have hN' : N = ∑ x ∈ X, #(Y.filter fun y => R x y) := card_filter_product X Y R
  have hsq : ∀ x ∈ X, #(Y.filter fun y => R x y) ^ 2 =
      #(Y.filter fun y => R x y) + #(Y.offDiag.filter fun q => R x q.1 ∧ R x q.2) := by
    intro x _
    have he : Y.offDiag.filter (fun q => R x q.1 ∧ R x q.2) =
        (Y.filter fun y => R x y).offDiag := by
      ext q; simp only [mem_filter, mem_offDiag]; tauto
    rw [he, offDiag_card]
    have : #(Y.filter fun y => R x y) ≤ #(Y.filter fun y => R x y) * #(Y.filter fun y => R x y) :=
      Nat.le_mul_self _
    rw [sq]; omega
  have hswap : ∑ x ∈ X, #(Y.offDiag.filter fun q => R x q.1 ∧ R x q.2) =
      ∑ q ∈ Y.offDiag, #(X.filter fun x => R x q.1 ∧ R x q.2) := by
    simp only [card_filter]
    exact sum_comm
  have hoff : ∑ q ∈ Y.offDiag, #(X.filter fun x => R x q.1 ∧ R x q.2) ≤ K * #Y ^ 2 := by
    calc _ ≤ ∑ _q ∈ Y.offDiag, K := by
          apply sum_le_sum
          intro q hq
          rw [mem_offDiag] at hq
          exact hK q.1 hq.1 q.2 hq.2.1 hq.2.2
      _ = #Y.offDiag * K := by rw [sum_const, smul_eq_mul]
      _ ≤ #Y ^ 2 * K := by
          gcongr
          rw [offDiag_card, sq]; omega
      _ = K * #Y ^ 2 := mul_comm _ _
  calc N ^ 2 = (∑ x ∈ X, #(Y.filter fun y => R x y)) ^ 2 := by rw [hN']
    _ ≤ #X * ∑ x ∈ X, #(Y.filter fun y => R x y) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = #X * (N + ∑ q ∈ Y.offDiag, #(X.filter fun x => R x q.1 ∧ R x q.2)) := by
        rw [sum_congr rfl hsq, sum_add_distrib, ← hN', hswap]
    _ ≤ #X * (N + K * #Y ^ 2) := by gcongr

/-- Two circles with distinct centres in the plane share at most two points. -/
lemma card_le_two_of_two_circles (s : Finset ℝ²) {c₁ c₂ : ℝ²} (hc : c₁ ≠ c₂) (r₁ r₂ : ℝ)
    (hs : ∀ p ∈ s, dist p c₁ = r₁ ∧ dist p c₂ = r₂) : #s ≤ 2 := by
  by_contra h
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := (Finset.two_lt_card (s := s)).1 (by omega)
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
      hc hab (hs a ha).1 (hs b hb).1 (hs c hc').1 (hs a ha).2 (hs b hb).2 (hs c hc').2 with h | h
  · exact hac h.symm
  · exact hbc h.symm

/-- Ordered pairs of `P` at distance `r`: at most `√3 · n^{3/2}`. -/
lemma unit_distance_sq (P : Finset ℝ²) (r : ℝ) :
    #((P ×ˢ P).filter fun q => dist q.1 q.2 = r) ^ 2 ≤ 3 * #P ^ 3 := by
  have h := kst P P (fun c d => dist c d = r) 2 (by
    intro d _ d' _ hdd'
    apply card_le_two_of_two_circles _ hdd' r r
    intro p hp
    simp only [mem_filter] at hp
    exact hp.2)
  have hle : #((P ×ˢ P).filter fun q => dist q.1 q.2 = r) ≤ #P * #P :=
    (card_filter_le _ _).trans (by rw [card_product])
  set N := #((P ×ˢ P).filter fun q => dist q.1 q.2 = r)
  calc N ^ 2 ≤ #P * (N + 2 * #P ^ 2) := h
    _ ≤ #P * (#P * #P + 2 * #P ^ 2) := by gcongr
    _ = 3 * #P ^ 3 := by ring

/-- The isosceles triples `((b, c), a)` with `b ≠ c` and `|ab| = |ac|`. -/
noncomputable def isoTriples (P : Finset ℝ²) : Finset ((ℝ² × ℝ²) × ℝ²) :=
  ((P ×ˢ P) ×ˢ P).filter fun q => q.1.1 ≠ q.1.2 ∧ dist q.2 q.1.1 = dist q.2 q.1.2

/-- At most `√2 · n^{5/2}` isosceles triples. -/
lemma isoTriples_sq (P : Finset ℝ²) : #(isoTriples P) ^ 2 ≤ 2 * #P ^ 5 := by
  have h := kst (P ×ˢ P) P (fun bc a => bc.1 ≠ bc.2 ∧ dist a bc.1 = dist a bc.2) #P (by
    intro a _ a' _ haa'
    apply card_le_card_of_injOn Prod.fst
    · intro q hq
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq
      exact hq.1.1
    · intro q hq q' hq' hqq
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq hq'
      obtain ⟨b, c⟩ := q
      obtain ⟨b', c'⟩ := q'
      simp only at hqq hq hq'
      subst hqq
      by_contra hne
      have hcc : c ≠ c' := fun h => hne (by rw [h])
      rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
          finrank_euclideanSpace_fin haa' hq.2.1.1 (r₁ := dist b a) (r₂ := dist b a') (p := c') rfl
          (by rw [dist_comm c a, ← hq.2.1.2, dist_comm])
          (by rw [dist_comm c' a, ← hq'.2.1.2, dist_comm])
          rfl (by rw [dist_comm c a', ← hq.2.2.2, dist_comm])
          (by rw [dist_comm c' a', ← hq'.2.2.2, dist_comm]) with h | h
      · exact hq'.2.1.1 h.symm
      · exact hcc h.symm)
  have hle : #(isoTriples P) ≤ #P * #P * #P :=
    (card_filter_le _ _).trans (by rw [card_product, card_product])
  have heq : isoTriples P =
      ((P ×ˢ P) ×ˢ P).filter fun p => p.1.1 ≠ p.1.2 ∧ dist p.2 p.1.1 = dist p.2 p.1.2 := rfl
  rw [← heq, card_product] at h
  set T := #(isoTriples P)
  calc T ^ 2 ≤ #P * #P * (T + #P * #P ^ 2) := h
    _ ≤ #P * #P * (#P * #P * #P + #P * #P ^ 2) := by gcongr
    _ = 2 * #P ^ 5 := by ring

/-- The pairs of pairs at equal distance. -/
noncomputable def eqPairs (P : Finset ℝ²) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
  ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2

lemma eqPairs_sq (P : Finset ℝ²) : #(eqPairs P) ^ 2 ≤ 3 * #P ^ 7 := by
  have h1 : #(eqPairs P) = ∑ x ∈ P ×ˢ P, #((P ×ˢ P).filter fun y => dist y.1 y.2 = dist x.1 x.2) := by
    rw [eqPairs, card_filter_product (P ×ˢ P) (P ×ˢ P)
      (fun x y => dist x.1 x.2 = dist y.1 y.2)]
    refine sum_congr rfl fun x _ => ?_
    congr 1; ext y; simp [eq_comm]
  rw [h1]
  calc _ ≤ #(P ×ˢ P) * ∑ x ∈ P ×ˢ P,
        #((P ×ˢ P).filter fun y => dist y.1 y.2 = dist x.1 x.2) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ #(P ×ˢ P) * ∑ _x ∈ P ×ˢ P, 3 * #P ^ 3 := by
        gcongr with x _
        exact unit_distance_sq P _
    _ = 3 * #P ^ 7 := by rw [sum_const, smul_eq_mul, card_product]; ring

/-- The quadruples `(((b, c), a), e)` with an isosceles triple and a free fourth point. -/
noncomputable def isoQuads (P : Finset ℝ²) : Finset (((ℝ² × ℝ²) × ℝ²) × ℝ²) :=
  isoTriples P ×ˢ P

lemma isoQuads_sq (P : Finset ℝ²) : #(isoQuads P) ^ 2 ≤ 2 * #P ^ 7 := by
  rw [isoQuads, card_product, mul_pow]
  calc _ ≤ 2 * #P ^ 5 * #P ^ 2 := by gcongr; exact isoTriples_sq P
    _ = _ := by ring

/-- At most `5` distinct values among `5`. -/
lemma card_five_le {α : Type*} [DecidableEq α] (a b c d e : α) : #({a, b, c, d, e} : Finset α) ≤ 5 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

/-- The distances of a `4`-point set are among its six pairwise distances. -/
lemma distanceSet_four_subset (p q r s : ℝ²) :
    distanceSet ({p, q, r, s} : Finset ℝ²) ⊆
      {dist p q, dist p r, dist p s, dist q r, dist q s, dist r s} := by
  intro t ht
  simp only [distanceSet, mem_image, mem_offDiag, mem_insert, mem_singleton] at ht
  obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩ := ht
  simp only at hx hy hxy ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp [dist_comm] <;> exact absurd rfl hxy

/-- Six pairwise distinct values give `6` distinct distances. -/
lemma six_le_distinctDistances (p q r s : ℝ²)
    (h : ({dist p q, dist p r, dist p s, dist q r, dist q s, dist r s} : Finset ℝ).card = 6)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    6 ≤ distinctDistances ({p, q, r, s} : Finset ℝ²) := by
  rw [← h, distinctDistances]
  apply card_le_card
  intro t ht
  simp only [distanceSet, mem_image, mem_offDiag, mem_insert, mem_singleton]
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(p, q), by simp [hpq]⟩
  · exact ⟨(p, r), by simp [hpr]⟩
  · exact ⟨(p, s), by simp [hps]⟩
  · exact ⟨(q, r), by simp [hqr]⟩
  · exact ⟨(q, s), by simp [hqs]⟩
  · exact ⟨(r, s), by simp [hrs]⟩

/-- Equality of two listings of the same four points. -/
local macro "perm4" : tactic => `(tactic| (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h])))

open scoped Classical in
/-- Every degenerate `4`-subset of `P` is the point set of an equal-distance pair of pairs or of
an isosceles triple with a fourth point. -/
lemma degenerate_subset (P : Finset ℝ²) :
    (P.powersetCard 4).filter HasRepeatedDistance ⊆
      (eqPairs P).image (fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℝ²)) ∪
      (isoQuads P).image (fun q => ({q.1.2, q.1.1.1, q.1.1.2, q.2} : Finset ℝ²)) := by
  intro S hS
  simp only [mem_filter, mem_powersetCard] at hS
  obtain ⟨⟨hSP, hS4⟩, hrep⟩ := hS
  obtain ⟨p, t1, hpt, rfl, ht1⟩ := card_eq_succ.1 hS4
  obtain ⟨q, t2, hqt, rfl, ht2⟩ := card_eq_succ.1 ht1
  obtain ⟨r, t3, hrt, rfl, ht3⟩ := card_eq_succ.1 ht2
  obtain ⟨s, rfl⟩ := card_eq_one.1 ht3
  simp only [mem_insert, mem_singleton, not_or] at hpt hqt hrt
  obtain ⟨hpq, hpr, hps⟩ := hpt
  obtain ⟨hqr, hqs⟩ := hqt
  have hrs := hrt
  have hP : p ∈ P ∧ q ∈ P ∧ r ∈ P ∧ s ∈ P := by
    refine ⟨hSP ?_, hSP ?_, hSP ?_, hSP ?_⟩ <;> simp
  obtain ⟨hp, hq, hr, hs⟩ := hP
  -- the two kinds of witnesses
  have caseA : ∀ x y z w : ℝ², x ∈ P → y ∈ P → z ∈ P → w ∈ P → dist x y = dist z w →
      ({x, y, z, w} : Finset ℝ²) = {p, q, r, s} →
      ({p, q, r, s} : Finset ℝ²) ∈
        (eqPairs P).image (fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℝ²)) ∪
        (isoQuads P).image (fun q => ({q.1.2, q.1.1.1, q.1.1.2, q.2} : Finset ℝ²)) := by
    intro x y z w hx hy hz hw hd he
    refine mem_union_left _ (mem_image.2 ⟨((x, y), (z, w)), ?_, he⟩)
    simp [eqPairs, hx, hy, hz, hw, hd]
  have caseB : ∀ a b c e : ℝ², a ∈ P → b ∈ P → c ∈ P → e ∈ P → b ≠ c → dist a b = dist a c →
      ({a, b, c, e} : Finset ℝ²) = {p, q, r, s} →
      ({p, q, r, s} : Finset ℝ²) ∈
        (eqPairs P).image (fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℝ²)) ∪
        (isoQuads P).image (fun q => ({q.1.2, q.1.1.1, q.1.1.2, q.2} : Finset ℝ²)) := by
    intro a b c e ha hb hc he hbc hd hS
    refine mem_union_right _ (mem_image.2 ⟨(((b, c), a), e), ?_, hS⟩)
    simp [isoQuads, isoTriples, ha, hb, hc, he, hbc, hd]
  by_contra hG
  have n1 : dist p q ≠ dist p r := fun h =>
    hG (caseB p q r s hp hq hr hs hqr h (by perm4))
  have n2 : dist p q ≠ dist p s := fun h =>
    hG (caseB p q s r hp hq hs hr hqs h (by perm4))
  have n3 : dist p q ≠ dist q r := fun h =>
    hG (caseB q p r s hq hp hr hs hpr (by rw [dist_comm]; exact h) (by perm4))
  have n4 : dist p q ≠ dist q s := fun h =>
    hG (caseB q p s r hq hp hs hr hps (by rw [dist_comm]; exact h) (by perm4))
  have n5 : dist p q ≠ dist r s := fun h =>
    hG (caseA p q r s hp hq hr hs h (by perm4))
  have n6 : dist p r ≠ dist p s := fun h =>
    hG (caseB p r s q hp hr hs hq hrs h (by perm4))
  have n7 : dist p r ≠ dist q r := fun h =>
    hG (caseB r p q s hr hp hq hs hpq (by rw [dist_comm, h, dist_comm]) (by perm4))
  have n8 : dist p r ≠ dist q s := fun h =>
    hG (caseA p r q s hp hr hq hs h (by perm4))
  have n9 : dist p r ≠ dist r s := fun h =>
    hG (caseB r p s q hr hp hs hq hps (by rw [dist_comm]; exact h) (by perm4))
  have n10 : dist p s ≠ dist q r := fun h =>
    hG (caseA p s q r hp hs hq hr h (by perm4))
  have n11 : dist p s ≠ dist q s := fun h =>
    hG (caseB s p q r hs hp hq hr hpq (by rw [dist_comm, h, dist_comm]) (by perm4))
  have n12 : dist p s ≠ dist r s := fun h =>
    hG (caseB s p r q hs hp hr hq hpr (by rw [dist_comm, h, dist_comm]) (by perm4))
  have n13 : dist q r ≠ dist q s := fun h =>
    hG (caseB q r s p hq hr hs hp hrs h (by perm4))
  have n14 : dist q r ≠ dist r s := fun h =>
    hG (caseB r q s p hr hq hs hp hqs (by rw [dist_comm]; exact h) (by perm4))
  have n15 : dist q s ≠ dist r s := fun h =>
    hG (caseB s q r p hs hq hr hp hqr (by rw [dist_comm, h, dist_comm]) (by perm4))
  have h6 : ({dist p q, dist p r, dist p s, dist q r, dist q s, dist r s} : Finset ℝ).card = 6 := by
    rw [card_insert_of_notMem (by simp [n1, n2, n3, n4, n5]),
      card_insert_of_notMem (by simp [n6, n7, n8, n9]),
      card_insert_of_notMem (by simp [n10, n11, n12]),
      card_insert_of_notMem (by simp [n13, n14]),
      card_insert_of_notMem (by simp [n15]), card_singleton]
  have := six_le_distinctDistances p q r s h6 hpq hpr hps hqr hqs hrs
  rw [HasRepeatedDistance, hS4] at hrep
  have h42 : Nat.choose 4 2 = 6 := by decide
  omega

open scoped Classical in
theorem degenerateCount_sq_le (P : Finset ℝ²) : degenerateCount P ^ 2 ≤ 10 * #P ^ 7 := by
  classical
  have h : degenerateCount P ≤ #(eqPairs P) + #(isoQuads P) := by
    unfold degenerateCount
    refine (card_le_card (by convert degenerate_subset P)).trans ((card_union_le _ _).trans ?_)
    gcongr <;> exact card_image_le
  have hA := eqPairs_sq P
  have hB := isoQuads_sq P
  calc degenerateCount P ^ 2 ≤ (#(eqPairs P) + #(isoQuads P)) ^ 2 := by gcongr
    _ ≤ 2 * (#(eqPairs P) ^ 2 + #(isoQuads P) ^ 2) := by
        nlinarith [sq_nonneg ((#(eqPairs P) : ℤ) - #(isoQuads P))]
    _ ≤ 10 * #P ^ 7 := by omega

theorem upper_main (n : ℕ) : f n ^ 2 ≤ 10 * n ^ 7 := by
  have : f n ≤ Nat.sqrt (10 * n ^ 7) := by
    apply csSup_le'
    rintro m ⟨P, hP, rfl⟩
    rw [Nat.le_sqrt']
    exact hP ▸ degenerateCount_sq_le P
  exact Nat.le_sqrt'.1 this

end Upper

/-! ## Lower bound -/

section Lower

/-- not yet done -/
theorem lower_main (n : ℕ) (hn : 49 * 49 ≤ n) :
    (n : ℝ) ^ 3 * Real.log n ≤ 10 ^ 10 * (f n : ℝ) := by
  sorry

end Lower

/--
Erdős and Purdy [ErPu71] proved
$$n^3\log n \ll f(n) \ll n^{7/2}.$$

This is the lower bound.
-/
theorem erdos_1087.variants.lower :
    (fun n : ℕ ↦ (n : ℝ) ^ 3 * Real.log n) =O[atTop] fun n : ℕ ↦ (f n : ℝ) := by
  refine IsBigO.of_bound (10 ^ 10) ?_
  filter_upwards [eventually_ge_atTop (49 * 49)] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact lower_main n hn

/--
Erdős and Purdy [ErPu71] proved
$$n^3\log n \ll f(n) \ll n^{7/2}.$$

This is the upper bound.
-/
theorem erdos_1087.variants.upper :
    (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (7 / 2 : ℝ) := by
  refine IsBigO.of_bound 4 (Eventually.of_forall fun n => ?_)
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (7 / 2 : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg h0]
  have hsq : ((n : ℝ) ^ (7 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hm : ((f n : ℕ) : ℝ) ^ 2 ≤ 10 * (n : ℝ) ^ 7 := by exact_mod_cast upper_main n
  have h7 : (0 : ℝ) ≤ (n : ℝ) ^ 7 := by positivity
  have : ((f n : ℕ) : ℝ) ^ 2 ≤ (4 * (n : ℝ) ^ (7 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, hsq]; nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this

end Erdos1087
