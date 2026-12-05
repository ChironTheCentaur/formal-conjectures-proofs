module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 1034: triangle thresholds

Standalone proofs of `erdos_1034.variants.lower_bound`, `upper_bound` and `k4_free` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1034.lean` @ `5df6107b116f`);
the definition `JoinedToTwo` and the three signatures are copied verbatim.

* `lower_bound`: the book theorem of Edwards and Khadžiivanov–Nikiforov (every graph with more
  than `n²/4` edges has an edge in more than `n/6` triangles), via the counting inequality
  `(6b - n)·t ≥ b·(Σ d(v)² - n·e)` of Bollobás and Nikiforov (*Books in graphs*, 2005), re-derived
  here with `0/1` indicator sums.
* `upper_bound`: a six-clique variant of the construction of Ma and Tang [MaTa25]; it gives the
  explicit bound `5n/12 + 2` (`upper_bound_five_twelfths`).
* `k4_free`: the `K₄`-free construction sketched by Ma and Tang, with a circulant bipartite graph
  in place of their bipartite part.

*References:*
- [erdosproblems.com/1034](https://www.erdosproblems.com/1034)
- [MaTa25] Ma, Jie and Tang, Quanyu, *On Erdős problem #1034*.
- Bollobás, B. and Nikiforov, V., *Books in graphs*, European J. Combin. 26 (2005).
-/

set_option autoImplicit false

open Filter

namespace Erdos1034

/--
`JoinedToTwo G T Y` holds when every vertex of `Y` is joined to at least two (distinct)
vertices of `T`.
-/
def JoinedToTwo {V : Type*} (G : SimpleGraph V) (T Y : Finset V) : Prop :=
  ∀ y ∈ Y, ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ G.Adj y u ∧ G.Adj y v

/-! ### Lower bound: a book of size `> n/6` (Edwards; Khadžiivanov–Nikiforov)

We prove the Bollobás–Nikiforov counting inequality `(6b - n) P ≥ 3 b (2 Σ d² - n Σ d)`,
where `b` is the largest codegree of an edge and `P` is the number of ordered triangles
(up to the factor counted below). It is phrased with `0/1` indicators summed over `Fin n`. -/

namespace Book

open Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Adjacency indicator. -/
noncomputable def ind (x y : Fin n) : ℝ := if G.Adj x y then 1 else 0

/-- Degree, as a real number. -/
noncomputable def dg (x : Fin n) : ℝ := ∑ y, ind G x y

/-- Codegree, as a real number. -/
noncomputable def cn (x y : Fin n) : ℝ := ∑ z, ind G x z * ind G y z

lemma ind_symm (x y : Fin n) : ind G x y = ind G y x := by
  unfold ind; by_cases h : G.Adj x y
  · simp [h, h.symm]
  · have h' : ¬ G.Adj y x := fun h' => h h'.symm
    simp [h, h']

lemma ind_nonneg (x y : Fin n) : 0 ≤ ind G x y := by
  unfold ind; split_ifs <;> norm_num

lemma cn_symm (x y : Fin n) : cn G x y = cn G y x := by
  unfold cn; refine Finset.sum_congr rfl fun z _ => mul_comm _ _

lemma cn_nonneg (x y : Fin n) : 0 ≤ cn G x y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (ind_nonneg G _ _) (ind_nonneg G _ _)

/-- Pointwise `p + q + r ≤ 1 + pq + qr + pr` for `0/1` values. -/
lemma three_le (x y z w : Fin n) :
    ind G x w + ind G y w + ind G z w ≤
      1 + ind G x w * ind G y w + ind G y w * ind G z w + ind G x w * ind G z w := by
  unfold ind; split_ifs <;> norm_num

lemma dg_three_le (x y z : Fin n) :
    dg G x + dg G y + dg G z ≤ (n : ℝ) + cn G x y + cn G y z + cn G x z := by
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin n))) fun w _ => three_le G x y z w
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  unfold dg cn; linarith

/-- Pointwise `p + q - 1 ≤ pq` for `0/1` values. -/
lemma two_le (x y w : Fin n) : ind G x w + ind G y w - 1 ≤ ind G x w * ind G y w := by
  unfold ind; split_ifs <;> norm_num

lemma dg_two_le (x y : Fin n) : dg G x + dg G y - n ≤ cn G x y := by
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin n))) fun w _ => two_le G x y w
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  unfold dg cn; linarith

/-- Summing a function of the first two vertices over ordered triangles. -/
lemma tri_sum_xy (F : Fin n → Fin n → ℝ) :
    ∑ x, ∑ y, ∑ z, ind G x y * ind G y z * ind G x z * F x y =
      ∑ x, ∑ y, ind G x y * cn G x y * F x y := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold cn
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ind_symm G y z]; ring

/-- Summing a function of the first and third vertices over ordered triangles. -/
lemma tri_sum_xz (F : Fin n → Fin n → ℝ) :
    ∑ x, ∑ y, ∑ z, ind G x y * ind G y z * ind G x z * F x z =
      ∑ x, ∑ y, ind G x y * cn G x y * F x y := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold cn
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ind_symm G z y]; ring

/-- Summing a function of the last two vertices over ordered triangles. -/
lemma tri_sum_yz (F : Fin n → Fin n → ℝ) :
    ∑ x, ∑ y, ∑ z, ind G x y * ind G y z * ind G x z * F y z =
      ∑ x, ∑ y, ind G x y * cn G x y * F x y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold cn
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ind_symm G x y, ind_symm G x z]; ring

/-- Swapping the two coordinates. -/
lemma swap_sum (F : Fin n → ℝ) :
    ∑ x, ∑ y, ind G x y * cn G x y * F y = ∑ x, ∑ y, ind G x y * cn G x y * F x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [ind_symm G y x, cn_symm G y x]

lemma sum_ind_dg_left :
    ∑ x, ∑ y, ind G x y * dg G x = ∑ x, dg G x ^ 2 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul]; unfold dg; ring

lemma sum_ind_dg_right :
    ∑ x, ∑ y, ind G x y * dg G y = ∑ x, dg G x ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ x, ind G x y = dg G y := by
    unfold dg; exact Finset.sum_congr rfl fun x _ => ind_symm G x y
  rw [this]; ring

lemma cn_eq_card (x y : Fin n) :
    cn G x y = ((univ.filter fun z => G.Adj x z ∧ G.Adj y z).card : ℝ) := by
  unfold cn ind
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h1 : G.Adj x z <;> by_cases h2 : G.Adj y z <;> simp [h1, h2]

lemma sum_dg_eq :
    ∑ x, dg G x = 2 * (G.edgeFinset.card : ℝ) := by
  have h2 := G.sum_degrees_eq_twice_card_edges
  have : ∀ x, dg G x = (G.degree x : ℝ) := by
    intro x
    unfold dg ind
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [← Finset.sum_filter]
    simp [SimpleGraph.neighborFinset_eq_filter]
  simp_rw [this]
  exact_mod_cast h2

/-- **Edwards / Khadžiivanov–Nikiforov.** A graph on `n` vertices with more than `n²/4` edges
has an edge whose endpoints have more than `n/6` common neighbours. -/
theorem exists_book (hm : (n : ℝ) ^ 2 / 4 < (G.edgeFinset.card : ℝ)) :
    ∃ x y : Fin n, G.Adj x y ∧ (n : ℝ) / 6 < cn G x y := by
  set D : ℝ := ∑ x, dg G x with hD
  set Q : ℝ := ∑ x, dg G x ^ 2 with hQ
  have hD2 : D = 2 * (G.edgeFinset.card : ℝ) := sum_dg_eq G
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have : G.edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e; exact Sym2.ind (fun a _ => a.elim0) e
      simp [this] at hm
    · exact_mod_cast h
  -- Cauchy–Schwarz: `D² ≤ n Q`.
  have hCS : D ^ 2 ≤ (n : ℝ) * Q := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := dg G)
    simpa [hD, hQ] using this
  -- `Σ ind (d x + d y - n) = 2Q - nD > 0`.
  have hsum_s : ∑ x, ∑ y, ind G x y * (dg G x + dg G y - n) = 2 * Q - n * D := by
    have e1 := sum_ind_dg_left G
    have e2 := sum_ind_dg_right G
    have e3 : ∑ x, ∑ y, ind G x y = D := rfl
    have : ∀ x y, ind G x y * (dg G x + dg G y - n) =
        ind G x y * dg G x + ind G x y * dg G y - n * ind G x y := fun x y => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [e1, e2, e3]; ring
  have hpos : 0 < 2 * Q - n * D := by
    have hDpos : (n : ℝ) ^ 2 < 2 * D := by rw [hD2]; linarith
    have hD0 : 0 < D := by nlinarith
    have : 0 < (n : ℝ) * (2 * Q - n * D) := by nlinarith [mul_pos hD0 (sub_pos.2 hDpos)]
    exact pos_of_mul_pos_right this hn.le
  -- Some edge has `d x + d y - n > 0`, hence positive codegree.
  have hex : ∃ x y, 0 < ind G x y * (dg G x + dg G y - n) := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have : ∑ x, ∑ y, ind G x y * (dg G x + dg G y - n) ≤ 0 :=
      Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => hcon x y
    linarith
  obtain ⟨x1, y1, h1⟩ := hex
  have hadj1 : G.Adj x1 y1 := by
    by_contra h; simp [ind, h] at h1
  -- The edge of maximal codegree.
  set E : Finset (Fin n × Fin n) := univ.filter fun p => G.Adj p.1 p.2
  have hE : E.Nonempty := ⟨(x1, y1), by simp [E, hadj1]⟩
  obtain ⟨⟨x0, y0⟩, hp0, hmax⟩ := Finset.exists_max_image E (fun p => cn G p.1 p.2) hE
  have hadj0 : G.Adj x0 y0 := by simpa [E] using hp0
  set b : ℝ := cn G x0 y0
  have hb : ∀ x y, G.Adj x y → cn G x y ≤ b := fun x y h => hmax (x, y) (by simp [E, h])
  -- Pointwise `c (s + 2b - 2c) ≥ b s` on edges.
  have hpt : ∀ x y, ind G x y * b * (dg G x + dg G y - n) ≤
      ind G x y * (cn G x y * (dg G x + dg G y - n + 2 * b - 2 * cn G x y)) := by
    intro x y
    by_cases h : G.Adj x y
    · have hc := hb x y h
      have hs := dg_two_le G x y
      have hc0 := cn_nonneg G x y
      have hi : ind G x y = 1 := by simp [ind, h]
      rw [hi]
      nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : (0 : ℝ) ≤ 2 * cn G x y -
        (dg G x + dg G y - n))]
    · simp [ind, h]
  have hsumpt := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ univ) => hpt x y
  -- Triangle inequality summed over ordered triangles.
  have htri := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ univ) => Finset.sum_le_sum fun z (_ : z ∈ univ) =>
      mul_le_mul_of_nonneg_left (dg_three_le G x y z)
        (mul_nonneg (mul_nonneg (ind_nonneg G x y) (ind_nonneg G y z)) (ind_nonneg G x z))
  set P : ℝ := ∑ x, ∑ y, ind G x y * cn G x y
  set R : ℝ := ∑ x, ∑ y, ind G x y * cn G x y * dg G x
  set S : ℝ := ∑ x, ∑ y, ind G x y * cn G x y * cn G x y
  have hL : ∑ x, ∑ y, ∑ z, ind G x y * ind G y z * ind G x z * (dg G x + dg G y + dg G z) =
      3 * R := by
    have : ∀ x y z, ind G x y * ind G y z * ind G x z * (dg G x + dg G y + dg G z) =
        ind G x y * ind G y z * ind G x z * dg G x + ind G x y * ind G y z * ind G x z * dg G y
          + ind G x y * ind G y z * ind G x z * dg G z := fun x y z => by ring
    simp_rw [this, Finset.sum_add_distrib]
    rw [tri_sum_xy G (fun x _ => dg G x), tri_sum_xy G (fun _ y => dg G y),
      tri_sum_xz G (fun _ z => dg G z), swap_sum G (dg G)]
    ring
  have hR : ∑ x, ∑ y, ∑ z, ind G x y * ind G y z * ind G x z *
      ((n : ℝ) + cn G x y + cn G y z + cn G x z) = n * P + 3 * S := by
    have : ∀ x y z, ind G x y * ind G y z * ind G x z * ((n : ℝ) + cn G x y + cn G y z + cn G x z)
        = ind G x y * ind G y z * ind G x z * n + ind G x y * ind G y z * ind G x z * cn G x y
          + ind G x y * ind G y z * ind G x z * cn G y z
          + ind G x y * ind G y z * ind G x z * cn G x z := fun x y z => by ring
    simp_rw [this, Finset.sum_add_distrib]
    rw [tri_sum_xy G (fun _ _ => (n : ℝ)), tri_sum_xy G (fun x y => cn G x y),
      tri_sum_yz G (fun y z => cn G y z), tri_sum_xz G (fun x z => cn G x z)]
    have : ∑ x, ∑ y, ind G x y * cn G x y * (n : ℝ) = n * P := by
      simp only [P, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  rw [hL, hR] at htri
  have hLHS : ∑ x, ∑ y, ind G x y * (cn G x y * (dg G x + dg G y - n + 2 * b - 2 * cn G x y)) =
      2 * R - n * P + 2 * b * P - 2 * S := by
    have hR' : R = ∑ x, ∑ y, ind G x y * cn G x y * dg G y := (swap_sum G (dg G)).symm
    rw [show 2 * R - n * P + 2 * b * P - 2 * S = R + R - n * P + 2 * b * P - 2 * S by ring]
    nth_rewrite 2 [hR']
    simp only [R, P, S, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hRHS : ∑ x, ∑ y, ind G x y * b * (dg G x + dg G y - n) = b * (2 * Q - n * D) := by
    rw [← hsum_s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  rw [hLHS, hRHS] at hsumpt
  have hb1 : 0 < b := by
    have := hb x1 y1 hadj1
    have h1' : 0 < dg G x1 + dg G y1 - n := by simpa [ind, hadj1] using h1
    linarith [dg_two_le G x1 y1]
  have hP : 0 ≤ P := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (ind_nonneg G x y) (cn_nonneg G x y)
  refine ⟨x0, y0, hadj0, ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have : b * (2 * Q - n * D) > 0 := mul_pos hb1 hpos
  nlinarith

end Book

/--
Erdős and Faudree asked about the threshold $h(n)$ such that every graph with $n$ vertices and
$>n^2/4$ edges contained a triangle and $h(n)$ other vertices which are connected to at least two
vertices of the triangle. The fact that every graph with $>n^2/4$ edges contains a book of size
$n/6$ shows that
$$(1/6-o(1))n \leq h(n).$$
-/
theorem erdos_1034.variants.lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) →
        ∃ T : Finset (Fin n), G.IsNClique 3 T ∧ ∃ Y : Finset (Fin n),
          JoinedToTwo G T Y ∧ (1 / 6 - ε) * (n : ℝ) ≤ (Y.card : ℝ) := by
  refine Filter.Eventually.of_forall fun n G hG => ?_
  classical
  have hm : (n : ℝ) ^ 2 / 4 < (G.edgeFinset.card : ℝ) := by
    rwa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hG
  obtain ⟨x, y, hxy, hb⟩ := Book.exists_book G hm
  rw [Book.cn_eq_card] at hb
  set Y : Finset (Fin n) := Finset.univ.filter fun z => G.Adj x z ∧ G.Adj y z with hY
  have hYpos : 0 < Y.card := by
    have : (0 : ℝ) ≤ (n : ℝ) / 6 := by positivity
    exact_mod_cast this.trans_lt hb
  obtain ⟨w, hw⟩ := Finset.card_pos.1 hYpos
  have hw' : G.Adj x w ∧ G.Adj y w := by simpa [hY] using hw
  refine ⟨{x, y, w}, SimpleGraph.is3Clique_triple_iff.2 ⟨hxy, hw'.1, hw'.2⟩, Y, ?_, ?_⟩
  · intro z hz
    have hz' : G.Adj x z ∧ G.Adj y z := by simpa [hY] using hz
    exact ⟨x, by simp, y, by simp, G.ne_of_adj hxy, hz'.1.symm, hz'.2.symm⟩
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-! ### Split graphs: a part `B = {v < b}` and an independent part `S = {v ≥ b}` -/

namespace Split

open Finset

lemma card_filter_fin {n : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun u : Fin n => P u.val).card = ((range n).filter P).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if P i then 1 else 0) n

lemma card_ge {n b : ℕ} :
    (univ.filter fun u : Fin n => b ≤ u.val).card = n - b := by
  rw [card_filter_fin (fun u => b ≤ u)]
  have : (range n).filter (fun u => b ≤ u) = Ico b n := by
    ext u; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]

lemma card_lt {n b : ℕ} (hb : b ≤ n) :
    (univ.filter fun u : Fin n => u.val < b).card = b := by
  rw [card_filter_fin (fun u => u < b)]
  have : (range n).filter (fun u => u < b) = range b := by
    ext u; simp only [mem_filter, mem_range]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [this, card_range]

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Edge count of a split graph: `B` complete to `S`, and every `B`-vertex has at least `h0`
neighbours inside `B`. -/
lemma two_card_edges_ge (b h0 : ℕ) (hb : b ≤ n)
    (hBS : ∀ u v : Fin n, u.val < b → b ≤ v.val → G.Adj u v)
    (hH : ∀ v : Fin n, v.val < b →
      h0 ≤ (univ.filter fun u : Fin n => u.val < b ∧ G.Adj v u).card) :
    2 * b * (n - b) + b * h0 ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ v : Fin n, (if v.val < b then n - b + h0 else b) ≤ G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    split_ifs with hv
    · rw [← card_filter_add_card_filter_not (s := univ.filter (G.Adj v)) (fun u => u.val < b)]
      have e1 : (univ.filter (G.Adj v)).filter (fun u => ¬ u.val < b) =
          univ.filter (fun u : Fin n => b ≤ u.val) := by
        ext u
        simp only [mem_filter, mem_univ, true_and, not_lt]
        exact ⟨fun h => h.2, fun h => ⟨hBS v u hv h, h⟩⟩
      have e2 : (univ.filter (G.Adj v)).filter (fun u => u.val < b) =
          univ.filter (fun u : Fin n => u.val < b ∧ G.Adj v u) := by
        ext u; simp only [mem_filter, mem_univ, true_and]; tauto
      rw [e1, e2, card_ge (n := n) (b := b)]
      have := hH v hv
      omega
    · rw [← card_lt hb]
      refine card_le_card fun u hu => ?_
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact (hBS u v hu (by omega)).symm
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin n))) => hdeg v
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_lt hb] at hsum
  have hc : (univ.filter fun v : Fin n => ¬ v.val < b).card = n - b := by
    rw [← card_ge (n := n) (b := b)]; congr 1; ext u; simp
  rw [hc, smul_eq_mul, smul_eq_mul] at hsum
  have : 2 * b * (n - b) + b * h0 = b * (n - b + h0) + (n - b) * b := by ring
  omega

omit [DecidableRel G.Adj] in
/-- A clique meets an independent set in at most one vertex. -/
lemma clique_filter_card_le_one (s : Finset (Fin n)) (hs : G.IsClique (s : Set (Fin n)))
    (P : Fin n → Prop) [DecidablePred P] (hP : ∀ u v, P u → P v → ¬ G.Adj u v) :
    (s.filter P).card ≤ 1 := by
  refine Finset.card_le_one.2 fun u hu v hv => ?_
  rw [mem_filter] at hu hv
  by_contra hne
  exact hP u v hu.2 hv.2 (hs (mem_coe.2 hu.1) (mem_coe.2 hv.1) hne)

omit [DecidableRel G.Adj] in
/-- Vertices joined to two vertices of a triangle: those in `B` are adjacent to a `B`-vertex of
the triangle. -/
lemma Y_card_le (b : ℕ) (T Y : Finset (Fin n)) (hT : G.IsNClique 3 T)
    (hY : JoinedToTwo G T Y) (hS : ∀ u v : Fin n, b ≤ u.val → b ≤ v.val → ¬ G.Adj u v)
    (K : Finset (Fin n))
    (hK : ∀ y w : Fin n, y.val < b → w ∈ T → w.val < b → G.Adj y w → y ∈ K) :
    Y.card ≤ (n - b) + K.card := by
  have hsub : Y ⊆ (univ.filter fun u : Fin n => b ≤ u.val) ∪ K := by
    intro y hy
    obtain ⟨u, hu, v, hv, huv, hyu, hyv⟩ := hY y hy
    rw [mem_union, mem_filter]
    by_cases hyb : b ≤ y.val
    · exact Or.inl ⟨mem_univ _, hyb⟩
    · right
      have hadj : G.Adj u v := hT.1 (mem_coe.2 hu) (mem_coe.2 hv) huv
      by_cases hub : u.val < b
      · exact hK y u (by omega) hu hub hyu
      · by_cases hvb : v.val < b
        · exact hK y v (by omega) hv hvb hyv
        · exact absurd hadj (hS u v (by omega) (by omega))
  calc Y.card ≤ ((univ.filter fun u : Fin n => b ≤ u.val) ∪ K).card := card_le_card hsub
    _ ≤ (univ.filter fun u : Fin n => b ≤ u.val).card + K.card := card_union_le _ _
    _ = (n - b) + K.card := by rw [card_ge (n := n) (b := b)]

end Split

/-! ### Upper bound: six cliques complete to an independent set

`B = {v < b}` with `b = ⌊7n/10⌋`, split into six cliques by residue mod `6`, joined completely to the
independent set `S = {v ≥ b}`. It has `≈ 0.50167 n²/2` edges, and every triangle has at most
`|S| + b/6 + 1 ≈ 0.41667 n` vertices joined to two of its vertices, below `2 - √(5/2) ≈ 0.41886`.
This is a variant of the construction of Ma and Tang [MaTa25]. -/

namespace Six

open Finset

/-- Adjacency on vertex labels. -/
def rel (b u v : ℕ) : Prop :=
  u ≠ v ∧ ((u < b ∧ b ≤ v) ∨ (v < b ∧ b ≤ u) ∨ (u < b ∧ v < b ∧ u % 6 = v % 6))

/-- The graph on `Fin n`. -/
def graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := rel (7 * n / 10) u.val v.val
  symm := ⟨fun u v h => by unfold rel at h ⊢; omega⟩
  loopless := ⟨fun u h => h.1 rfl⟩

lemma class_card_ge (n b i : ℕ) (hb : b ≤ n) (hi : i < 6) :
    b / 6 ≤ ((range n).filter fun u => u < b ∧ u % 6 = i).card := by
  have := Finset.card_le_card_of_injOn (s := range (b / 6))
    (t := (range n).filter fun u => u < b ∧ u % 6 = i) (fun j => 6 * j + i)
    (fun j hj => by
      simp only [coe_range, Set.mem_Iio] at hj
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]; omega)
    (fun j₁ _ j₂ _ h => by simp only at h; omega)
  simpa using this

lemma class_card_le (n b i : ℕ) :
    ((range n).filter fun u => u < b ∧ u % 6 = i).card ≤ b / 6 + 1 := by
  have := Finset.card_le_card_of_injOn (s := (range n).filter fun u => u < b ∧ u % 6 = i)
    (t := range (b / 6 + 1)) (fun u => u / 6)
    (fun u hu => by
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hu
      simp only [coe_range, Set.mem_Iio]; omega)
    (fun u₁ hu₁ u₂ hu₂ h => by
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hu₁ hu₂
      simp only at h; omega)
  simpa using this

lemma edges (n : ℕ) [DecidableRel (graph n).Adj] :
    2 * (7 * n / 10) * (n - 7 * n / 10) + (7 * n / 10) * ((7 * n / 10) / 6 - 1) ≤
      2 * (graph n).edgeFinset.card := by
  classical
  set b := 7 * n / 10 with hbdef
  have hb : b ≤ n := by omega
  refine Split.two_card_edges_ge (graph n) b (b / 6 - 1) hb
    (fun u v hu hv => ⟨fun h => by rw [h] at hu; omega, Or.inl ⟨hu, hv⟩⟩) ?_
  intro v hv
  have hsub : ((univ.filter fun u : Fin n => u.val < b ∧ u.val % 6 = v.val % 6).erase v) ⊆
      univ.filter fun u : Fin n => u.val < b ∧ (graph n).Adj v u := by
    intro u hu
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hu ⊢
    refine ⟨hu.2.1, fun h => hu.1 (Fin.ext h).symm, Or.inr (Or.inr ⟨hv, hu.2.1, hu.2.2.symm⟩)⟩
  have h1 := card_le_card hsub
  have h2 := Finset.pred_card_le_card_erase
    (s := univ.filter fun u : Fin n => u.val < b ∧ u.val % 6 = v.val % 6) (a := v)
  have h3 := class_card_ge n b (v.val % 6) hb (Nat.mod_lt _ (by norm_num))
  rw [← Split.card_filter_fin (fun u => u < b ∧ u % 6 = v.val % 6)] at h3
  omega

lemma Y_card (n : ℕ) [DecidableRel (graph n).Adj] (T Y : Finset (Fin n))
    (hT : (graph n).IsNClique 3 T) (hY : JoinedToTwo (graph n) T Y) :
    Y.card ≤ (n - 7 * n / 10) + ((7 * n / 10) / 6 + 1) := by
  classical
  set b := 7 * n / 10 with hbdef
  have hb : b ≤ n := by omega
  have hS : ∀ u v : Fin n, b ≤ u.val → b ≤ v.val → ¬ (graph n).Adj u v := by
    intro u v hu hv h
    change rel (7 * n / 10) u.val v.val at h
    unfold rel at h; omega
  by_cases hTB : ∃ w ∈ T, w.val < b
  · obtain ⟨w₀, hw₀T, hw₀b⟩ := hTB
    have hK : ∀ y w : Fin n, y.val < b → w ∈ T → w.val < b → (graph n).Adj y w →
        y ∈ univ.filter fun u : Fin n => u.val < b ∧ u.val % 6 = w₀.val % 6 := by
      intro y w hy hwT hwb hyw
      have hww : w.val % 6 = w₀.val % 6 := by
        by_cases h : w = w₀
        · rw [h]
        · have hadj : (graph n).Adj w w₀ := hT.1 (mem_coe.2 hwT) (mem_coe.2 hw₀T) h
          change rel (7 * n / 10) w.val w₀.val at hadj
          unfold rel at hadj; omega
      change rel (7 * n / 10) y.val w.val at hyw
      unfold rel at hyw
      simp only [mem_filter, mem_univ, true_and]; omega
    have := Split.Y_card_le (graph n) b T Y hT hY hS _ hK
    have hc := class_card_le n b (w₀.val % 6)
    rw [← Split.card_filter_fin (fun u => u < b ∧ u % 6 = w₀.val % 6)] at hc
    omega
  · push Not at hTB
    have := Split.Y_card_le (graph n) b T Y hT hY hS ∅
      (fun y w _ hwT hwb _ => absurd hwb (not_lt.2 (hTB w hwT)))
    simp at this; omega

end Six

/-- The six-clique construction: for `n ≥ 2000` there is a graph on `n` vertices with more than
`n²/4` edges in which every triangle has at most `5n/12 + 2` vertices joined to two of its vertices.
Since `5/12 < 2 - √(5/2)`, this is the explicit form of `erdos_1034.variants.upper_bound`. -/
theorem upper_bound_five_twelfths (n : ℕ) (hn : 2000 ≤ n) :
    ∃ G : SimpleGraph (Fin n), (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
      ∀ T : Finset (Fin n), G.IsNClique 3 T → ∀ Y : Finset (Fin n),
        JoinedToTwo G T Y → (Y.card : ℝ) ≤ 5 / 12 * (n : ℝ) + 2 := by
  classical
  refine ⟨Six.graph n, ?_, ?_⟩
  · rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have h := Six.edges n
    set b := 7 * n / 10 with hbdef
    set q := b / 6 with hqdef
    have h1 : 10 * b ≤ 7 * n := by omega
    have h2 : 7 * n < 10 * b + 10 := by omega
    have h3 : 6 * q ≤ b := by omega
    have h4 : b < 6 * q + 6 := by omega
    have h5 : 1 ≤ q := by omega
    have hcast : ((2 * b * (n - b) + b * (q - 1) : ℕ) : ℝ) =
        2 * (b : ℝ) * ((n : ℝ) - b) + b * ((q : ℝ) - 1) := by
      push_cast [Nat.cast_sub (show b ≤ n by omega), Nat.cast_sub h5]; ring
    have h' : ((2 * b * (n - b) + b * (q - 1) : ℕ) : ℝ) ≤ 2 * ((Six.graph n).edgeFinset.card : ℝ) := by
      exact_mod_cast h
    rw [hcast] at h'
    have r1 : 10 * (b : ℝ) ≤ 7 * n := by exact_mod_cast h1
    have r2 : 7 * (n : ℝ) < 10 * b + 10 := by exact_mod_cast h2
    have r4 : (b : ℝ) < 6 * q + 6 := by exact_mod_cast h4
    have rn : (2000 : ℝ) ≤ n := by exact_mod_cast hn
    have rb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    nlinarith [mul_nonneg (sub_nonneg.2 r1) (by linarith : (0 : ℝ) ≤ 10 * b + 10 - 7 * n),
      mul_nonneg rb (by linarith : (0 : ℝ) ≤ 6 * q + 6 - b)]
  · intro T hT Y hY
    have h := Six.Y_card n T Y hT hY
    set b := 7 * n / 10 with hbdef
    have h1 : 7 * n < 10 * b + 10 := by omega
    have h2 : 6 * (b / 6) ≤ b := by omega
    have hcast : ((n - b + (b / 6 + 1) : ℕ) : ℝ) = (n : ℝ) - b + ((b / 6 : ℕ) : ℝ) + 1 := by
      push_cast [Nat.cast_sub (show b ≤ n by omega)]; ring
    have h' : (Y.card : ℝ) ≤ ((n - b + (b / 6 + 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [hcast] at h'
    have r1 : 7 * (n : ℝ) < 10 * b + 10 := by exact_mod_cast h1
    have r2 : 6 * ((b / 6 : ℕ) : ℝ) ≤ b := by exact_mod_cast h2
    have rn : (2000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith


/--
The construction of Ma and Tang [MaTa25] of a graph with $n$ vertices and $>n^2/4$ edges in which
every triangle has at most $(2-(5/2)^{1/2}+o(1))n$ vertices adjacent to at least two of its
vertices shows that, for the threshold $h(n)$ of `erdos_1034.variants.lower_bound`,
$$h(n) \leq (2-(5/2)^{1/2}+o(1))n.$$
-/
theorem erdos_1034.variants.upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
        ∀ T : Finset (Fin n), G.IsNClique 3 T → ∀ Y : Finset (Fin n),
          JoinedToTwo G T Y → (Y.card : ℝ) ≤ (2 - Real.sqrt (5 / 2) + ε) * (n : ℝ) := by
  refine Filter.eventually_atTop.2 ⟨2000, fun n hn => ?_⟩
  obtain ⟨G, hG, hY⟩ := upper_bound_five_twelfths n hn
  refine ⟨G, hG, fun T hT Y hYT => (hY T hT Y hYT).trans ?_⟩
  have rn : (2000 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : Real.sqrt (5 / 2) < 1.5815 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

/-! ### `K₄`-free variant: a circulant bipartite graph complete to an independent set

`B = L ∪ R` with `L = {v < m}`, `R = {m ≤ v < 2m}`, where `u ∈ L` and `v ∈ R` are adjacent when the
cyclic difference `(v - m - u) mod m` is `< d`; `B` is complete to the independent set
`S = {v ≥ 2m}`. The graph is `K₄`-free, has `≈ (2α(1-α) + αδ) n²/2` edges for `2m ≈ αn`,
`d ≈ δn`, and every triangle has at most `|S| + 2d` vertices joined to two of its vertices.
With `α = 1/√3` and `δ` just above `(7√3 - 12)/6` this gives `(2√3 - 3 + o(1)) n`, as in the
construction of Ma and Tang. -/

namespace Circ

open Finset

/-- Cyclic difference `(v - m - u) mod m` for `u < m ≤ v < 2m`, written without `%`. -/
def cdiff (m u v : ℕ) : ℕ := if u + m ≤ v then v - m - u else v - u

/-- An `L`–`R` edge of the circulant part. -/
def lr (m d u v : ℕ) : Prop := u < m ∧ m ≤ v ∧ v < 2 * m ∧ cdiff m u v < d

/-- Adjacency on vertex labels. -/
def rel (m d u v : ℕ) : Prop :=
  (u < 2 * m ∧ 2 * m ≤ v) ∨ (v < 2 * m ∧ 2 * m ≤ u) ∨ lr m d u v ∨ lr m d v u

instance (m d u v : ℕ) : Decidable (rel m d u v) := by
  unfold rel lr; infer_instance

/-- The graph on `Fin n`. -/
def graph (n m d : ℕ) : SimpleGraph (Fin n) where
  Adj u v := rel m d u.val v.val
  symm := ⟨fun u v h => by unfold rel at h ⊢; tauto⟩
  loopless := ⟨fun u h => by
    unfold rel lr at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

lemma adj_iff {n m d : ℕ} (u v : Fin n) : (graph n m d).Adj u v ↔ rel m d u.val v.val := Iff.rfl

/-- Each `B`-vertex has at least `d` neighbours in `B`. -/
lemma inner_card_ge (n m d v : ℕ) (hmn : 2 * m ≤ n) (hdm : d ≤ m) (hv : v < 2 * m) :
    d ≤ ((range n).filter fun u => u < 2 * m ∧ rel m d v u).card := by
  have := Finset.card_le_card_of_injOn (s := range d)
    (t := (range n).filter fun u => u < 2 * m ∧ rel m d v u)
    (fun j => if v < m then (if v + j < m then m + v + j else v + j)
      else (if j ≤ v - m then v - m - j else v - j))
    (fun j hj => by
      rw [mem_coe, mem_range] at hj
      rw [mem_coe, mem_filter, mem_range]
      dsimp only
      unfold rel lr cdiff
      split_ifs <;> omega)
    (fun j₁ hj₁ j₂ hj₂ h => by
      rw [mem_coe, mem_range] at hj₁ hj₂
      dsimp only at h
      split_ifs at h <;> omega)
  simpa using this

/-- Each `B`-vertex has at most `d` neighbours in `B`. -/
lemma inner_card_le (n m d w : ℕ) (hw : w < 2 * m) :
    ((range n).filter fun u => u < 2 * m ∧ rel m d u w).card ≤ d := by
  have := Finset.card_le_card_of_injOn (s := (range n).filter fun u => u < 2 * m ∧ rel m d u w)
    (t := range d) (fun u => if w < m then cdiff m w u else cdiff m u w)
    (fun u hu => by
      rw [mem_coe, mem_filter, mem_range] at hu
      rw [mem_coe, mem_range]
      dsimp only
      unfold rel lr at hu
      split_ifs <;> omega)
    (fun u₁ hu₁ u₂ hu₂ h => by
      rw [mem_coe, mem_filter, mem_range] at hu₁ hu₂
      dsimp only at h
      unfold rel lr cdiff at hu₁ hu₂
      unfold cdiff at h
      split_ifs at h hu₁ hu₂ <;> omega)
  simpa using this

lemma edges (n m d : ℕ) (hmn : 2 * m ≤ n) (hdm : d ≤ m) [DecidableRel (graph n m d).Adj] :
    2 * (2 * m) * (n - 2 * m) + (2 * m) * d ≤ 2 * (graph n m d).edgeFinset.card := by
  classical
  refine Split.two_card_edges_ge (graph n m d) (2 * m) d hmn
    (fun u v hu hv => Or.inl ⟨hu, hv⟩) ?_
  intro v hv
  have h := inner_card_ge n m d v.val hmn hdm hv
  rw [← Split.card_filter_fin (fun u => u < 2 * m ∧ rel m d v.val u)] at h
  convert h using 3
  exact Iff.rfl

lemma hS (n m d : ℕ) : ∀ u v : Fin n, 2 * m ≤ u.val → 2 * m ≤ v.val →
    ¬ (graph n m d).Adj u v := by
  intro u v hu hv h
  rw [adj_iff] at h
  unfold rel lr at h; omega

lemma cliqueFree (n m d : ℕ) : (graph n m d).CliqueFree 4 := by
  classical
  intro t ht
  have hc := ht.1
  have h1 := Split.clique_filter_card_le_one (graph n m d) t hc (fun u => 2 * m ≤ u.val)
    (fun u v hu hv => hS n m d u v hu hv)
  have h2 := Split.clique_filter_card_le_one (graph n m d) t hc (fun u => u.val < m)
    (fun u v hu hv h => by rw [adj_iff] at h; unfold rel lr at h; omega)
  have h3 := Split.clique_filter_card_le_one (graph n m d) t hc
    (fun u => m ≤ u.val ∧ u.val < 2 * m)
    (fun u v hu hv h => by rw [adj_iff] at h; unfold rel lr at h; omega)
  have hsub : t ⊆ ((t.filter fun u => 2 * m ≤ u.val) ∪ (t.filter fun u => u.val < m)) ∪
      (t.filter fun u => m ≤ u.val ∧ u.val < 2 * m) := by
    intro u hu
    simp only [mem_union, mem_filter]
    by_cases h1 : 2 * m ≤ u.val
    · exact Or.inl (Or.inl ⟨hu, h1⟩)
    · by_cases h2 : u.val < m
      · exact Or.inl (Or.inr ⟨hu, h2⟩)
      · exact Or.inr ⟨hu, by omega, by omega⟩
  have c1 := card_le_card hsub
  have c2 := card_union_le ((t.filter fun u => 2 * m ≤ u.val) ∪ (t.filter fun u => u.val < m))
    (t.filter fun u => m ≤ u.val ∧ u.val < 2 * m)
  have c3 := card_union_le (t.filter fun u => 2 * m ≤ u.val) (t.filter fun u => u.val < m)
  have c4 := ht.2
  omega

lemma Y_card (n m d : ℕ) [DecidableRel (graph n m d).Adj]
    (T Y : Finset (Fin n)) (hT : (graph n m d).IsNClique 3 T)
    (hY : JoinedToTwo (graph n m d) T Y) :
    Y.card ≤ (n - 2 * m) + 2 * d := by
  classical
  set K : Finset (Fin n) := (T.filter fun w => w.val < 2 * m).biUnion
    fun w => univ.filter fun u : Fin n => u.val < 2 * m ∧ (graph n m d).Adj u w
  have hK : ∀ y w : Fin n, y.val < 2 * m → w ∈ T → w.val < 2 * m → (graph n m d).Adj y w →
      y ∈ K := by
    intro y w hy hwT hwb hyw
    simp only [K, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨w, ⟨hwT, hwb⟩, hy, hyw⟩
  have hY' := Split.Y_card_le (graph n m d) (2 * m) T Y hT hY (hS n m d) K hK
  have hKc : K.card ≤ 2 * d := by
    refine (card_biUnion_le).trans ?_
    have hle : ∀ w ∈ T.filter (fun w => w.val < 2 * m),
        (univ.filter fun u : Fin n => u.val < 2 * m ∧ (graph n m d).Adj u w).card ≤ d := by
      intro w hw
      rw [mem_filter] at hw
      have := inner_card_le n m d w.val hw.2
      rw [← Split.card_filter_fin (fun u => u < 2 * m ∧ rel m d u w.val)] at this
      convert this using 3
      exact Iff.rfl
    refine (sum_le_sum hle).trans ?_
    rw [sum_const, smul_eq_mul]
    have hc := hT.1
    have h2 := Split.clique_filter_card_le_one (graph n m d) T hc (fun u => u.val < m)
      (fun u v hu hv h => by rw [adj_iff] at h; unfold rel lr at h; omega)
    have h3 := Split.clique_filter_card_le_one (graph n m d) T hc
      (fun u => m ≤ u.val ∧ u.val < 2 * m)
      (fun u v hu hv h => by rw [adj_iff] at h; unfold rel lr at h; omega)
    have hsub : T.filter (fun w => w.val < 2 * m) ⊆
        (T.filter fun u => u.val < m) ∪ (T.filter fun u => m ≤ u.val ∧ u.val < 2 * m) := by
      intro u hu
      rw [mem_filter] at hu
      rw [mem_union, mem_filter, mem_filter]
      by_cases h2 : u.val < m
      · exact Or.inl ⟨hu.1, h2⟩
      · exact Or.inr ⟨hu.1, by omega, hu.2⟩
    have := (card_le_card hsub).trans (card_union_le _ _)
    nlinarith
  omega

end Circ

/--
Erdős suggested that the answer is different if $G$ has no $K_4$. In the comments Ma and Tang
sketch a proof that the conjecture remains false even if we assume that $G$ contains no $K_4$,
constructing a graph with $n$ vertices, $>n^2/4$ edges, and no $K_4$, in which every triangle has
at most $(2\sqrt{3}-3+o(1))n$ vertices adjacent to at least two of its vertices (note that
$2\sqrt{3}-3\approx 0.464$).
-/
theorem erdos_1034.variants.k4_free (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
        ∀ T : Finset (Fin n), G.IsNClique 3 T → ∀ Y : Finset (Fin n),
          JoinedToTwo G T Y → (Y.card : ℝ) ≤ (2 * Real.sqrt 3 - 3 + ε) * (n : ℝ) := by
  classical
  set s : ℝ := Real.sqrt 3 with hs
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 3
  have hslo : 1.73 < s := by
    rw [hs, Real.lt_sqrt (by norm_num)]; norm_num
  have hshi : s < 1.7321 := by
    rw [hs, Real.sqrt_lt' (by norm_num)]; norm_num
  set η : ℝ := min (ε / 4) (1 / 100) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hη1 : η ≤ 1 / 100 := min_le_right _ _
  set α : ℝ := s / 3 with hα
  set δ : ℝ := (7 * s - 12) / 6 + η with hδ
  have hopt : 2 * α * (1 - α) + α * ((7 * s - 12) / 6) = 1 / 2 := by
    rw [hα]; linear_combination (1 / 6) * hs2
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (4 / ε + 2 / (α * η) + 100 : ℝ) ≤ N := exists_nat_ge _
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have rn : (4 / ε + 2 / (α * η) + 100 : ℝ) ≤ n := hN.trans (by exact_mod_cast hn)
  have hαpos : 0 < α := by rw [hα]; linarith
  have hαη : 0 < α * η := mul_pos hαpos hη0
  have hn1 : (4 / ε : ℝ) ≤ n - 100 - 2 / (α * η) := by
    have : 0 < 2 / (α * η) := by positivity
    linarith
  have hn2 : (2 / (α * η) : ℝ) ≤ n - 100 := by
    have : 0 < 4 / ε := by positivity
    linarith
  have hεn : 4 ≤ ε * n := by
    have h := mul_le_mul_of_nonneg_left (show (4 / ε : ℝ) ≤ n by
      have : (0 : ℝ) ≤ 2 / (α * η) := by positivity
      linarith) hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at h
  have hαηn : 2 ≤ α * η * n := by
    have h := mul_le_mul_of_nonneg_left (show (2 / (α * η) : ℝ) ≤ n by linarith) hαη.le
    rwa [mul_div_cancel₀ _ hαη.ne'] at h
  have rn100 : (100 : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ 4 / ε + 2 / (α * η) := by positivity
    linarith
  set m : ℕ := ⌊α * n / 2⌋₊ with hm
  set d : ℕ := ⌊δ * n⌋₊ with hd
  have hδpos : 0 ≤ δ * n := by
    have : 0 ≤ δ := by rw [hδ]; linarith
    positivity
  have hm1 : (m : ℝ) ≤ α * n / 2 := Nat.floor_le (by positivity)
  have hm2 : α * n / 2 < m + 1 := Nat.lt_floor_add_one _
  have hd1 : (d : ℝ) ≤ δ * n := Nat.floor_le hδpos
  have hd2 : δ * n < d + 1 := Nat.lt_floor_add_one _
  have hmn : 2 * m ≤ n := by
    have : (2 * m : ℝ) ≤ n := by
      have : α ≤ 1 := by rw [hα]; linarith
      nlinarith
    exact_mod_cast this
  have hdm : d ≤ m := by
    have : (d : ℝ) ≤ m := by
      have : δ ≤ 0.031 := by rw [hδ]; linarith
      nlinarith
    exact_mod_cast this
  refine ⟨Circ.graph n m d, Circ.cliqueFree n m d, ?_, ?_⟩
  · rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have h := Circ.edges n m d hmn hdm
    have hcast : ((2 * (2 * m) * (n - 2 * m) + (2 * m) * d : ℕ) : ℝ) =
        2 * (2 * (m : ℝ)) * ((n : ℝ) - 2 * m) + (2 * (m : ℝ)) * d := by
      push_cast [Nat.cast_sub hmn]; ring
    have h' : ((2 * (2 * m) * (n - 2 * m) + (2 * m) * d : ℕ) : ℝ) ≤
        2 * ((Circ.graph n m d).edgeFinset.card : ℝ) := by exact_mod_cast h
    rw [hcast] at h'
    -- `b = 2m = αn - x`, `d = δn - y` with `0 ≤ x < 2`, `0 ≤ y < 1`.
    set x : ℝ := α * n - 2 * m with hx
    set y : ℝ := δ * n - d with hy
    have hx0 : 0 ≤ x := by rw [hx]; linarith
    have hx2 : x < 2 := by rw [hx]; linarith
    have hy0 : 0 ≤ y := by rw [hy]; linarith
    have hy1 : y < 1 := by rw [hy]; linarith
    have hcoef : 0 ≤ 4 * α - 2 - δ := by rw [hα, hδ]; linarith
    have key : 2 * (2 * (m : ℝ)) * ((n : ℝ) - 2 * m) + (2 * (m : ℝ)) * d - (n : ℝ) ^ 2 / 2 =
        α * η * n ^ 2 + x * n * (4 * α - 2 - δ) - 2 * x ^ 2 - α * n * y + x * y := by
      have e1 : (2 * (m : ℝ)) = α * n - x := by rw [hx]; ring
      have e2 : (d : ℝ) = δ * n - y := by rw [hy]; ring
      rw [e1, e2, hδ]
      linear_combination ((n : ℝ) ^ 2) * hopt
    have hαle : α ≤ 1 := by rw [hα]; linarith
    have rn0 : (0 : ℝ) ≤ n := by linarith
    have k1 : 0 ≤ x * n * (4 * α - 2 - δ) := mul_nonneg (mul_nonneg hx0 rn0) hcoef
    have k2 : 0 ≤ x * y := mul_nonneg hx0 hy0
    have k3 : x ^ 2 < 4 := by nlinarith only [hx0, hx2]
    have k4 : α * n * y ≤ α * n := by
      have := mul_le_mul_of_nonneg_left hy1.le (mul_nonneg hαpos.le rn0)
      linarith
    have k5 : 2 * (n : ℝ) ≤ α * η * n ^ 2 := by
      have := mul_le_mul_of_nonneg_right hαηn rn0
      have e : α * η * n * n = α * η * n ^ 2 := by ring
      linarith only [this, e]
    have k6 : α * n ≤ n := mul_le_of_le_one_left rn0 hαle
    linarith only [key, h', k1, k2, k3, k4, k5, k6, rn100]
  · intro T hT Y hY
    have h := Circ.Y_card n m d T Y hT hY
    have hcast : ((n - 2 * m + 2 * d : ℕ) : ℝ) = (n : ℝ) - 2 * m + 2 * d := by
      push_cast [Nat.cast_sub hmn]; ring
    have h' : (Y.card : ℝ) ≤ ((n - 2 * m + 2 * d : ℕ) : ℝ) := by exact_mod_cast h
    rw [hcast] at h'
    have hval : 1 - α + 2 * ((7 * s - 12) / 6) = 2 * s - 3 := by rw [hα]; ring
    have rn0 : (0 : ℝ) ≤ n := by linarith
    have k1 : η * n ≤ ε / 4 * n := mul_le_mul_of_nonneg_right hηε rn0
    have k2 : (2 * d : ℝ) ≤ 2 * (((7 * s - 12) / 6) * n) + 2 * (η * n) := by
      rw [hδ] at hd1; linarith
    have k3 : (n : ℝ) - 2 * m ≤ n - α * n + 2 := by linarith
    have k4 : (n : ℝ) - α * n + 2 * (((7 * s - 12) / 6) * n) = (2 * s - 3) * n := by
      rw [← hval]; ring
    linarith only [h', k1, k2, k3, k4, hεn]

end Erdos1034
