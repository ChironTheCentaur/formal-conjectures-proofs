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

open Finset

/-- The integer point `z` in the plane. -/
noncomputable def pt (z : ℤ × ℤ) : ℝ² := !₂[(z.1 : ℝ), (z.2 : ℝ)]

lemma pt_injective : Function.Injective pt := by
  intro z w h
  have h0 := congrArg (fun v : ℝ² => v 0) h
  have h1 := congrArg (fun v : ℝ² => v 1) h
  simp [pt] at h0 h1
  exact Prod.ext h0 h1

lemma dist_pt (z w : ℤ × ℤ) :
    dist (pt z) (pt w) = Real.sqrt (((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_eq]
  simp [pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]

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
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma sum_inv_sq_le' (N : ℕ) : ∑ m ∈ Icc 2 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 / 4 := by
  rcases Nat.lt_or_ge N 2 with h | h
  · rw [Finset.Icc_eq_empty (by omega)]; norm_num
  · have := sum_inv_sq_le N h
    have : (0:ℝ) ≤ 1 / N := by positivity
    linarith

/-- The coprime pairs in `[1, R]²`. -/
def Cop (R : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 R ×ˢ Icc 1 R).filter (fun ab => Nat.Coprime ab.1 ab.2)

/-- Coprime pairs have density at least `1/4`. -/
lemma card_Cop (R : ℕ) : (R : ℝ) ^ 2 ≤ 4 * (Cop R).card := by
  set S := Icc 1 R ×ˢ Icc 1 R with hS
  have hScard : S.card = R ^ 2 := by simp [hS, sq]
  let NC := (Icc 2 R).biUnion (fun m => S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2))
  have hsub : S ⊆ Cop R ∪ NC := by
    intro ab hab
    by_cases hc : Nat.Coprime ab.1 ab.2
    · exact mem_union_left _ (mem_filter.2 ⟨hab, hc⟩)
    · refine mem_union_right _ ?_
      have hab' := hab
      simp only [hS, mem_product, mem_Icc] at hab'
      simp only [NC, mem_biUnion, mem_filter, mem_Icc]
      refine ⟨Nat.gcd ab.1 ab.2, ⟨?_, ?_⟩, hab, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
      · by_contra hlt
        have h0 : Nat.gcd ab.1 ab.2 ≠ 0 := by
          intro h0; rw [Nat.gcd_eq_zero_iff] at h0; omega
        exact hc (by unfold Nat.Coprime; omega)
      · exact (Nat.gcd_le_left _ (by omega)).trans hab'.1.2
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
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have : (R ^ 2 : ℕ) ≤ (Cop R).card + NC.card := hScard ▸ hcard
  have : (R : ℝ) ^ 2 ≤ (Cop R).card + NC.card := by exact_mod_cast this
  linarith

/-- The parameters `(d, (x, y), k)`: `1 ≤ d ≤ X`, `(x, y) ∈ [1, X/d]²` coprime, `1 ≤ k ≤ d`. -/
def Trip (X : ℕ) : Finset (Σ _ : ℕ, (ℕ × ℕ) × ℕ) :=
  (Icc 1 X).sigma fun d => Cop (X / d) ×ˢ Icc 1 d

/-- `X² H_X ≤ 16 #Trip X`. -/
lemma card_Trip (X : ℕ) : (X : ℝ) ^ 2 * (harmonic X : ℝ) ≤ 16 * (Trip X).card := by
  have hc : (Trip X).card = ∑ d ∈ Icc 1 X, (Cop (X / d)).card * d := by
    simp [Trip, card_sigma, card_product]
  rw [hc, harmonic_eq_sum_Icc]
  push_cast
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro d hd
  rw [mem_Icc] at hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
  have hq1 : 1 ≤ X / d := (Nat.one_le_div_iff (by omega)).2 hd.2
  have hlt := Nat.lt_mul_div_succ X (show 0 < d by omega)
  have h2 : X ≤ 2 * (d * (X / d)) := by nlinarith
  have h2' : (X : ℝ) ≤ 2 * (d * ((X / d : ℕ) : ℝ)) := by exact_mod_cast h2
  have hC := card_Cop (X / d)
  have hX0 : (0 : ℝ) ≤ X := by positivity
  have hsq : (X : ℝ) ^ 2 ≤ 4 * (d : ℝ) ^ 2 * ((X / d : ℕ) : ℝ) ^ 2 := by nlinarith
  rw [← div_eq_mul_inv, div_le_iff₀ hd0]
  nlinarith

/-- The apexes `[2X, 4X)²`. -/
def Apex (X : ℕ) : Finset (ℤ × ℤ) := Ico (2 * (X : ℤ)) (4 * X) ×ˢ Ico (2 * (X : ℤ)) (4 * X)

/-- The free fourth points `[6X, 7X) × [0, 6X)`. -/
def Es (X : ℕ) : Finset (ℤ × ℤ) := Ico (6 * (X : ℤ)) (7 * X) ×ˢ Ico 0 (6 * (X : ℤ))

/-- The grid `[0, 7X) × [0, 6X)`. -/
noncomputable def Grid (X : ℕ) : Finset ℝ² := (Ico 0 (7 * (X : ℤ)) ×ˢ Ico 0 (6 * (X : ℤ))).image pt

lemma card_Grid (X : ℕ) : (Grid X).card = 42 * X ^ 2 := by
  rw [Grid, card_image_of_injective _ pt_injective, card_product, Int.card_Ico, Int.card_Ico]
  simp only [sub_zero]
  have h7 : (7 * (X : ℤ)).toNat = 7 * X := by omega
  have h6 : (6 * (X : ℤ)).toNat = 6 * X := by omega
  rw [h7, h6]; ring

/-- The apex `a`, the two base points `b = a + P + Q`, `c = a + P - Q`. -/
def bpt (a : ℤ × ℤ) (t : Σ _ : ℕ, (ℕ × ℕ) × ℕ) : ℤ × ℤ :=
  (a.1 + t.1 * t.2.1.1 - t.2.2 * t.2.1.2, a.2 + t.1 * t.2.1.2 + t.2.2 * t.2.1.1)

def cpt (a : ℤ × ℤ) (t : Σ _ : ℕ, (ℕ × ℕ) × ℕ) : ℤ × ℤ :=
  (a.1 + t.1 * t.2.1.1 + t.2.2 * t.2.1.2, a.2 + t.1 * t.2.1.2 - t.2.2 * t.2.1.1)

/-- The quadruple of points attached to the parameters. -/
noncomputable def Φ (p : (ℤ × ℤ) × (Σ _ : ℕ, (ℕ × ℕ) × ℕ) × (ℤ × ℤ)) : ℝ² × ℝ² × ℝ² × ℝ² :=
  (pt p.1, pt (bpt p.1 p.2.1), pt (cpt p.1 p.2.1), pt p.2.2)

/-- The parameter set. -/
def Prm (X : ℕ) : Finset ((ℤ × ℤ) × (Σ _ : ℕ, (ℕ × ℕ) × ℕ) × (ℤ × ℤ)) :=
  Apex X ×ˢ Trip X ×ˢ Es X

lemma card_Prm (X : ℕ) : (Prm X).card = 4 * X ^ 2 * ((Trip X).card * (6 * X ^ 2)) := by
  rw [Prm, card_product, card_product, Apex, Es, card_product, card_product]
  simp only [Int.card_Ico, sub_zero]
  have h2 : (4 * (X : ℤ) - 2 * X).toNat = 2 * X := by omega
  have h7 : (7 * (X : ℤ) - 6 * X).toNat = X := by omega
  have h6 : (6 * (X : ℤ)).toNat = 6 * X := by omega
  rw [h2, h7, h6]; ring

/-- Bounds on a parameter. -/
lemma mem_Trip {X : ℕ} {t : Σ _ : ℕ, (ℕ × ℕ) × ℕ} (ht : t ∈ Trip X) :
    1 ≤ t.1 ∧ 1 ≤ t.2.1.1 ∧ 1 ≤ t.2.1.2 ∧ 1 ≤ t.2.2 ∧ Nat.Coprime t.2.1.1 t.2.1.2 ∧
      t.1 * t.2.1.1 ≤ X ∧ t.1 * t.2.1.2 ≤ X ∧ t.2.2 * t.2.1.1 ≤ X ∧ t.2.2 * t.2.1.2 ≤ X := by
  obtain ⟨d, ⟨x, y⟩, k⟩ := t
  simp only [Trip, Cop, mem_sigma, mem_Icc, mem_product, mem_filter] at ht
  obtain ⟨⟨hd1, hdX⟩, ⟨⟨⟨hx1, hx⟩, hy1, hy⟩, hcop⟩, hk1, hk⟩ := ht
  have hdx : d * x ≤ X := by
    have := (Nat.le_div_iff_mul_le (by omega)).1 hx; linarith
  have hdy : d * y ≤ X := by
    have := (Nat.le_div_iff_mul_le (by omega)).1 hy; linarith
  refine ⟨hd1, hx1, hy1, hk1, hcop, hdx, hdy, ?_, ?_⟩
  · exact (Nat.mul_le_mul_right x hk).trans hdx
  · exact (Nat.mul_le_mul_right y hk).trans hdy

lemma Φ_injOn (X : ℕ) : Set.InjOn Φ (Prm X) := by
  rintro ⟨a, ⟨d, ⟨x, y⟩, k⟩, e⟩ hp ⟨a', ⟨d', ⟨x', y'⟩, k'⟩, e'⟩ hp' h
  simp only [Prm, coe_product, Set.mem_prod, mem_coe] at hp hp'
  obtain ⟨hd1, hx1, hy1, hk1, hcop, -⟩ := mem_Trip hp.2.1
  obtain ⟨hd1', hx1', hy1', hk1', hcop', -⟩ := mem_Trip hp'.2.1
  simp only at hd1 hx1 hy1 hk1 hcop hd1' hx1' hy1' hk1' hcop'
  simp only [Φ, Prod.mk.injEq] at h
  obtain ⟨ha, hb, hc, he⟩ := h
  have ha := pt_injective ha
  have hb := pt_injective hb
  have hc := pt_injective hc
  have he := pt_injective he
  subst ha he
  simp only [bpt, cpt, Prod.mk.injEq] at hb hc
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  have e1 : ((d * x : ℕ) : ℤ) = ((d' * x' : ℕ) : ℤ) := by push_cast; linarith
  have e2 : ((d * y : ℕ) : ℤ) = ((d' * y' : ℕ) : ℤ) := by push_cast; linarith
  have e3 : ((k * x : ℕ) : ℤ) = ((k' * x' : ℕ) : ℤ) := by push_cast; linarith
  have e1 : d * x = d' * x' := by exact_mod_cast e1
  have e2 : d * y = d' * y' := by exact_mod_cast e2
  have e3 : k * x = k' * x' := by exact_mod_cast e3
  have hdd : d = d' := by
    have g1 : Nat.gcd (d * x) (d * y) = d := by rw [Nat.gcd_mul_left, hcop, mul_one]
    have g2 : Nat.gcd (d' * x') (d' * y') = d' := by rw [Nat.gcd_mul_left, hcop', mul_one]
    rw [← g1, ← g2, e1, e2]
  subst hdd
  have hxx : x = x' := Nat.eq_of_mul_eq_mul_left (by omega) e1
  have hyy : y = y' := Nat.eq_of_mul_eq_mul_left (by omega) e2
  subst hxx hyy
  have hkk : k = k' := Nat.eq_of_mul_eq_mul_right (by omega) e3
  subst hkk
  rfl

/-- At most `4` points in a listing of four. -/
lemma card_four_le {α : Type*} [DecidableEq α] (a b c d : α) : #({a, b, c, d} : Finset α) ≤ 4 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

/-- An isosceles triple plus a fourth point has a repeated distance. -/
lemma hasRepeatedDistance_of_iso {a b c e : ℝ²} (hd : dist a b = dist a c)
    (h4 : #({a, b, c, e} : Finset ℝ²) = 4) : HasRepeatedDistance {a, b, c, e} := by
  rw [HasRepeatedDistance, h4]
  have h42 : Nat.choose 4 2 = 6 := by decide
  rw [h42]
  have hsub := distanceSet_four_subset a b c e
  rw [hd, Finset.insert_idem] at hsub
  have := (card_le_card hsub).trans (card_five_le _ _ _ _ _)
  rw [distinctDistances]
  omega

open scoped Classical in
/-- Each parameter gives a degenerate `4`-subset of the grid. -/
lemma image_subset (X : ℕ) :
    ((Prm X).image Φ).image (fun w => ({w.1, w.2.1, w.2.2.1, w.2.2.2} : Finset ℝ²)) ⊆
      ((Grid X).powersetCard 4).filter HasRepeatedDistance := by
  intro S hS
  simp only [mem_image] at hS
  obtain ⟨w, ⟨⟨a, t, e⟩, hp, rfl⟩, rfl⟩ := hS
  simp only [Prm, mem_product] at hp
  obtain ⟨ha, ht, he⟩ := hp
  obtain ⟨hd1, hx1, hy1, hk1, -, hdx, hdy, hkx, hky⟩ := mem_Trip ht
  obtain ⟨d, ⟨x, y⟩, k⟩ := t
  simp only at hd1 hx1 hy1 hk1 hdx hdy hkx hky
  simp only [Apex, Es, mem_product, mem_Ico] at ha he
  have hdx' : ((d : ℤ) * x) ≤ X := by exact_mod_cast hdx
  have hdy' : ((d : ℤ) * y) ≤ X := by exact_mod_cast hdy
  have hkx' : ((k : ℤ) * x) ≤ X := by exact_mod_cast hkx
  have hky' : ((k : ℤ) * y) ≤ X := by exact_mod_cast hky
  have hdx1 : (1 : ℤ) ≤ (d : ℤ) * x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hdy1 : (1 : ℤ) ≤ (d : ℤ) * y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hkx1 : (1 : ℤ) ≤ (k : ℤ) * x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hky1 : (1 : ℤ) ≤ (k : ℤ) * y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hab : a ≠ bpt a ⟨d, (x, y), k⟩ := by
    intro h; have := congrArg Prod.snd h; simp [bpt] at this; linarith
  have hac : a ≠ cpt a ⟨d, (x, y), k⟩ := by
    intro h; have := congrArg Prod.fst h; simp [cpt] at this; linarith
  have hbc : bpt a ⟨d, (x, y), k⟩ ≠ cpt a ⟨d, (x, y), k⟩ := by
    intro h; have := congrArg Prod.fst h; simp [bpt, cpt] at this; linarith
  have hea : e ≠ a := by intro h; rw [h] at he; linarith
  have heb : e ≠ bpt a ⟨d, (x, y), k⟩ := by
    intro h; have := congrArg Prod.fst h; simp [bpt] at this; linarith
  have hec : e ≠ cpt a ⟨d, (x, y), k⟩ := by
    intro h; have := congrArg Prod.fst h; simp [cpt] at this; linarith
  simp only [Φ, mem_filter, mem_powersetCard]
  have h4 : #({pt a, pt (bpt a ⟨d, (x, y), k⟩), pt (cpt a ⟨d, (x, y), k⟩), pt e} : Finset ℝ²)
      = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp [pt_injective.ne hab, pt_injective.ne hac, pt_injective.ne hea.symm,
      pt_injective.ne hbc, pt_injective.ne heb.symm, pt_injective.ne hec.symm]
  refine ⟨⟨?_, h4⟩, hasRepeatedDistance_of_iso ?_ h4⟩
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    simp only [Grid, mem_image, mem_product, mem_Ico]
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨a, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩
    · refine ⟨_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩ <;> simp only [bpt] <;> linarith
    · refine ⟨_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩ <;> simp only [cpt] <;> linarith
    · exact ⟨e, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩
  · rw [dist_pt, dist_pt]
    congr 2
    simp only [bpt, cpt]
    ring

open scoped Classical in
lemma degenerateCount_Grid (X : ℕ) :
    24 * X ^ 4 * (Trip X).card ≤ 256 * degenerateCount (Grid X) := by
  set W := (Prm X).image Φ
  have hW : W.card = (Prm X).card := card_image_of_injOn (Φ_injOn X)
  have hfib := card_le_mul_card_image (f := fun w : ℝ² × ℝ² × ℝ² × ℝ² =>
      ({w.1, w.2.1, w.2.2.1, w.2.2.2} : Finset ℝ²)) W 256 (by
    intro S hS
    obtain ⟨w0, -, rfl⟩ := mem_image.1 hS
    set S0 := ({w0.1, w0.2.1, w0.2.2.1, w0.2.2.2} : Finset ℝ²)
    have hsub : W.filter (fun w => ({w.1, w.2.1, w.2.2.1, w.2.2.2} : Finset ℝ²) = S0) ⊆
        S0 ×ˢ S0 ×ˢ S0 ×ˢ S0 := by
      intro w hw
      rw [mem_filter] at hw
      rw [← hw.2]
      simp
    have h4 : S0.card ≤ 4 := card_four_le _ _ _ _
    calc _ ≤ (S0 ×ˢ S0 ×ˢ S0 ×ˢ S0).card := card_le_card hsub
      _ = S0.card * (S0.card * (S0.card * S0.card)) := by simp [card_product]
      _ ≤ 4 * (4 * (4 * 4)) := by gcongr
      _ = 256 := by norm_num)
  have hdeg := card_le_card (image_subset X)
  unfold degenerateCount
  rw [hW, card_Prm] at hfib
  calc 24 * X ^ 4 * (Trip X).card = 4 * X ^ 2 * ((Trip X).card * (6 * X ^ 2)) := by ring
    _ ≤ 256 * _ := hfib
    _ ≤ 256 * _ := by gcongr

theorem lower_main (n : ℕ) (hn : 49 * 49 ≤ n) :
    (n : ℝ) ^ 3 * Real.log n ≤ 10 ^ 10 * (f n : ℝ) := by
  set X := Nat.sqrt n / 7 with hXdef
  have hs49 : 49 ≤ Nat.sqrt n := Nat.le_sqrt.2 hn
  have hX7 : 7 ≤ X := by omega
  have h1 : 42 * X ^ 2 ≤ n := by
    have := Nat.sqrt_le' n
    have : 7 * X ≤ Nat.sqrt n := by omega
    nlinarith
  have h2 : n ≤ 49 * (X + 1) ^ 2 := by
    have h3 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
    have h4 : Nat.sqrt n + 1 ≤ 7 * (X + 1) := by omega
    calc n ≤ (Nat.sqrt n + 1) ^ 2 := h3.le
      _ ≤ (7 * (X + 1)) ^ 2 := Nat.pow_le_pow_left h4 2
      _ = 49 * (X + 1) ^ 2 := by ring
  -- a set of `n` points containing the grid
  obtain ⟨P, hGP, hPn⟩ := Infinite.exists_superset_card_eq (Grid X) n (by rw [card_Grid]; exact h1)
  have hfP : degenerateCount (Grid X) ≤ f n := by
    refine le_trans ?_ (hPn ▸ degenerateCount_le_f P)
    classical
    unfold degenerateCount
    exact card_le_card (filter_subset_filter _ (powersetCard_mono hGP))
  have hcnt := degenerateCount_Grid X
  have hT := card_Trip X
  have hH := log_add_one_le_harmonic X
  -- real arithmetic
  set L := Real.log ((X + 1 : ℕ) : ℝ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X + 1 by omega))
  have hXr : (7 : ℝ) ≤ X := by exact_mod_cast hX7
  have hTr : (24 : ℝ) * X ^ 4 * (Trip X).card ≤ 256 * f n := by
    have : ((24 * X ^ 4 * (Trip X).card : ℕ) : ℝ) ≤ ((256 * f n : ℕ) : ℝ) := by
      exact_mod_cast hcnt.trans (Nat.mul_le_mul_left _ hfP)
    push_cast at this; exact this
  have hXL : (X : ℝ) ^ 6 * L ≤ 4096 / 24 * f n := by
    have h16 : (X : ℝ) ^ 2 * L ≤ 16 * (Trip X).card :=
      le_trans (mul_le_mul_of_nonneg_left hH (by positivity)) hT
    have hX4 : (0 : ℝ) ≤ X ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_left h16 hX4
    nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnr : (n : ℝ) ≤ 49 * ((X : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  have hlog : Real.log n ≤ 4 * L := by
    have hX1 : (49 : ℝ) ≤ ((X : ℝ) + 1) ^ 2 := by nlinarith
    have : (n : ℝ) ≤ (((X + 1 : ℕ) : ℝ)) ^ 4 := by
      push_cast; nlinarith
    calc Real.log n ≤ Real.log ((((X + 1 : ℕ) : ℝ)) ^ 4) := Real.log_le_log hn0 this
      _ = 4 * L := by rw [Real.log_pow, hL]; push_cast; ring
  have hn3 : (n : ℝ) ^ 3 ≤ 49 ^ 3 * 64 * (X : ℝ) ^ 6 := by
    have hX2 : (X : ℝ) + 1 ≤ 2 * X := by linarith
    calc (n : ℝ) ^ 3 ≤ (49 * ((X : ℝ) + 1) ^ 2) ^ 3 := by gcongr
      _ ≤ (49 * (2 * (X : ℝ)) ^ 2) ^ 3 := by gcongr
      _ = 49 ^ 3 * 64 * (X : ℝ) ^ 6 := by ring
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  calc (n : ℝ) ^ 3 * Real.log n ≤ (49 ^ 3 * 64 * (X : ℝ) ^ 6) * (4 * L) :=
        mul_le_mul hn3 hlog hlog0 (by positivity)
    _ = 49 ^ 3 * 256 * ((X : ℝ) ^ 6 * L) := by ring
    _ ≤ 49 ^ 3 * 256 * (4096 / 24 * f n) := by gcongr
    _ ≤ 10 ^ 10 * (f n : ℝ) := by
        have : (0 : ℝ) ≤ f n := by positivity
        nlinarith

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
