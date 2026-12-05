module

public import FormalConjecturesProofs.RamseyNumbersFC

/-!
# Erdős Problem 165 — Shearer's upper bound `R(3,k) ≤ (1+o(1)) k² / log k`

We prove `Erdos165.erdos_165.variants.upper` from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/165.lean` @ `5df6107b116f`, docstring and signature verbatim,
attributes dropped).

`SimpleGraph.classicalRamsey` is imported from `FormalConjecturesProofs.RamseyNumbersFC`.

## Route (Shearer 1983, written out from scratch)

* **Shearer's function**, in integral form:
  `shF d = ∫₀¹ (1-s)/(1-s+d s) ds` (`= (d log d - d + 1)/(d-1)²` for `d ≠ 1`, no singularity
  at `d = 1`). Its "slope" is `shS d = -∫₀¹ s(1-s)/(1-s+d s)² ds ≤ 0`.
  - `shF_tangent`: `shF d + shS d * (x - d) ≤ shF x` for `x ≥ 0 < d` (pointwise convexity of
    `1/y`: the difference is `(1-s) s² (x-d)² / (z y²) ≥ 0`).
  - `shF_ode`: `1 - (d+1) shF d + shS d (d - d²) = 0` for `d > 0`, by the fundamental theorem of
    calculus with antiderivative `s (d+1-s)/(1-s+d s)`.
  - `shF_lower`: `(log k - 1)/k ≤ shF k` for `k ≥ 2` (explicit antiderivative).
* **Shearer's induction** (`shearer`): in a triangle-free graph, every vertex set `U` contains an
  independent set of size `≥ |U| · shF (2e(U)/|U|)`. Pick `v` (by averaging, using Cauchy–Schwarz
  `Σ deg² ≥ (Σ deg)²/|U|` and the ODE) and recurse on `U ∖ N[v]`; triangle-freeness makes the
  edge count of `U ∖ N[v]` exactly `e(U) - Σ_{u ∈ N(v)} deg u`; convexity finishes.
* **Ramsey bound**: a triangle-free graph without independent `k`-sets has all degrees `< k`, so
  it has an independent set of size `≥ n · shF k`; hence `R(3,k) ≤ ⌈k / shF k⌉ ≤ k²/(log k - 1) + 1`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset

namespace Erdos165

/-! ### Shearer's function -/

/-- Integrand of Shearer's function. -/
noncomputable def shK (x s : ℝ) : ℝ := (1 - s) / (1 - s + x * s)

/-- Shearer's function `f(d) = ∫₀¹ (1-s)/(1-s+d s) ds = (d log d - d + 1)/(d-1)²`. -/
noncomputable def shF (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, shK x s

/-- Integrand of minus the derivative of Shearer's function. -/
noncomputable def shL (d s : ℝ) : ℝ := s * (1 - s) / (1 - s + d * s) ^ 2

/-- The derivative of Shearer's function, `f'(d) = -∫₀¹ s(1-s)/(1-s+d s)² ds`. -/
noncomputable def shS (d : ℝ) : ℝ := -∫ s in (0 : ℝ)..1, shL d s

lemma den_pos {d s : ℝ} (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 < 1 - s + d * s := by
  rcases eq_or_lt_of_le hs1 with h | h
  · subst h; simpa using hd
  · nlinarith [mul_nonneg hd.le hs0]

lemma shK_continuousOn {d : ℝ} (hd : 0 < d) : ContinuousOn (shK d) (Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  unfold shK
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => (den_pos hd hs.1 hs.2).ne'

lemma shL_continuousOn {d : ℝ} (hd : 0 < d) : ContinuousOn (shL d) (Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  unfold shL
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    fun s hs => pow_ne_zero 2 (den_pos hd hs.1 hs.2).ne'

lemma shK_intervalIntegrable {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (shK x) MeasureTheory.volume 0 1 := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · have : Measurable (shK x) := by unfold shK; fun_prop
    exact this.aestronglyMeasurable
  · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have h1 : 0 ≤ 1 - s := by linarith [hs.2]
    have h2 : 0 ≤ x * s := mul_nonneg hx hs.1.le
    dsimp only
    unfold shK
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h1 (by linarith))]
    exact div_le_one_of_le₀ (by linarith) (by linarith)

lemma shL_nonneg (d : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ shL d s :=
  div_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _)

lemma shS_nonpos (d : ℝ) : shS d ≤ 0 := by
  have : 0 ≤ ∫ s in (0 : ℝ)..1, shL d s :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs => shL_nonneg d hs.1 hs.2
  unfold shS; linarith

lemma shF_le_one {x : ℝ} (hx : 0 ≤ x) : shF x ≤ 1 := by
  have := intervalIntegral.integral_mono_on zero_le_one (shK_intervalIntegrable hx)
    (intervalIntegrable_const (c := (1 : ℝ))) fun s hs => by
      have h1 : 0 ≤ 1 - s := by linarith [hs.2]
      have h2 : 0 ≤ x * s := mul_nonneg hx hs.1
      exact div_le_one_of_le₀ (by linarith) (by linarith)
  simpa [shF] using this

lemma tangent_alg (a : ℝ) {y z : ℝ} (hy : y ≠ 0) (hz : z ≠ 0) :
    a / z - (a / y - a * (z - y) / y ^ 2) = a * (z - y) ^ 2 / (z * y ^ 2) := by
  field_simp
  ring

/-- Pointwise convexity of the integrand. -/
lemma shK_tangent {x d s : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    shK d s - shL d s * (x - d) ≤ shK x s := by
  have hy : 0 < 1 - s + d * s := den_pos hd hs0 hs1
  have hz : 0 ≤ 1 - s + x * s := by nlinarith [mul_nonneg hx hs0]
  unfold shK shL
  rcases hz.eq_or_lt with hz0 | hz0
  · have : s = 1 := by nlinarith [mul_nonneg hx hs0]
    subst this; simp
  · have e : s * (1 - s) / (1 - s + d * s) ^ 2 * (x - d) =
        (1 - s) * ((1 - s + x * s) - (1 - s + d * s)) / (1 - s + d * s) ^ 2 := by ring
    rw [e, ← sub_nonneg, tangent_alg (1 - s) hy.ne' hz0.ne']
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)

/-- Convexity of Shearer's function: it lies above its tangent line at `d > 0`. -/
lemma shF_tangent {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) : shF d + shS d * (x - d) ≤ shF x := by
  have h1 := shK_intervalIntegrable hd.le
  have h2 : IntervalIntegrable (shL d) MeasureTheory.volume 0 1 :=
    (shL_continuousOn hd).intervalIntegrable
  have e : shF d + shS d * (x - d) = ∫ s in (0 : ℝ)..1, (shK d s - shL d s * (x - d)) := by
    rw [intervalIntegral.integral_sub h1 (h2.mul_const _), intervalIntegral.integral_mul_const]
    simp only [shF, shS]; ring
  rw [e]
  exact intervalIntegral.integral_mono_on zero_le_one (h1.sub (h2.mul_const _))
    (shK_intervalIntegrable hx) fun s hs => shK_tangent hx hd hs.1 hs.2

/-- `shF` is antitone on `[0, d]` (from the tangent line and `shS ≤ 0`). -/
lemma shF_anti {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (hxd : x ≤ d) : shF d ≤ shF x := by
  have := shF_tangent hx hd
  have : 0 ≤ shS d * (x - d) := mul_nonneg_of_nonpos_of_nonpos (shS_nonpos d) (by linarith)
  linarith

/-- Shearer's differential equation `(d+1) f(d) = 1 + (d - d²) f'(d)`. -/
lemma shF_ode {d : ℝ} (hd : 0 < d) : 1 - (d + 1) * shF d + shS d * (d - d ^ 2) = 0 := by
  have hG : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => s * (d + 1 - s) / (1 - s + d * s))
        ((d + 1) * shK d s + (d - d ^ 2) * shL d s) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hy := den_pos hd hs.1 hs.2
    have h1 : HasDerivAt (fun s : ℝ => s * (d + 1 - s)) (1 * (d + 1 - s) + s * (0 - 1)) s :=
      (hasDerivAt_id' s).mul ((hasDerivAt_const s (d + 1)).sub (hasDerivAt_id' s))
    have h2 : HasDerivAt (fun s : ℝ => 1 - s + d * s) (0 - 1 + d * 1) s :=
      ((hasDerivAt_const s 1).sub (hasDerivAt_id' s)).add ((hasDerivAt_id' s).const_mul d)
    convert h1.div h2 hy.ne' using 1
    unfold shK shL
    field_simp
    ring
  have hint : IntervalIntegrable (fun s => (d + 1) * shK d s + (d - d ^ 2) * shL d s)
      MeasureTheory.volume 0 1 :=
    ((shK_intervalIntegrable hd.le).const_mul _).add
      ((shL_continuousOn hd).intervalIntegrable.const_mul _)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  rw [intervalIntegral.integral_add ((shK_intervalIntegrable hd.le).const_mul _)
      ((shL_continuousOn hd).intervalIntegrable.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hFTC
  have h1 : (1 : ℝ) * (d + 1 - 1) / (1 - 1 + d * 1) = 1 := by
    field_simp; ring
  simp only [h1, zero_mul, zero_div, sub_zero] at hFTC
  simp only [shF, shS]
  linarith

/-- Closed form lower bound: `(log k - 1)/k ≤ f(k)` for `k ≥ 2`. -/
lemma shF_lower {k : ℝ} (hk : 2 ≤ k) : (Real.log k - 1) / k ≤ shF k := by
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by ring⟩
  have hc1 : 1 ≤ c := by linarith
  have hG : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => -s / c + (c + 1) / c ^ 2 * Real.log (1 + c * s)) (shK (c + 1) s) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hy : 0 < 1 + c * s := by nlinarith [hs.1]
    have h1 : HasDerivAt (fun s : ℝ => 1 + c * s) (c * 1) s :=
      ((hasDerivAt_id' s).const_mul c).const_add 1
    have h2 := ((hasDerivAt_id' s).neg.div_const c).add
      ((h1.log hy.ne').const_mul ((c + 1) / c ^ 2))
    convert h2 using 1
    unfold shK
    have : 1 - s + (c + 1) * s = 1 + c * s := by ring
    rw [this]
    have hy' := hy.ne'
    have hc : c ≠ 0 := by positivity
    have e : (c + 1) / c ^ 2 * (c * 1 / (1 + c * s)) = (c + 1) / (c * (1 + c * s)) := by
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by simp [hc, hy'])]; ring
    rw [e, div_add_div _ _ hc (mul_ne_zero hc hy'), div_eq_div_iff hy' (by simp [hc, hy'])]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (shK_intervalIntegrable (by linarith))
  have hF : shF (c + 1) = -1 / c + (c + 1) / c ^ 2 * Real.log (c + 1) := by
    rw [shF, hFTC]
    simp only [mul_one, mul_zero, add_zero, Real.log_one, neg_zero, zero_div]
    rw [add_comm (1 : ℝ) c]
    ring
  rw [hF]
  have hL : 1 / 2 ≤ Real.log (c + 1) := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log (c + 1) := Real.log_le_log (by norm_num) hk
    linarith
  have hc0 : 0 < c := by linarith
  have key : -1 / c + (c + 1) / c ^ 2 * Real.log (c + 1) - (Real.log (c + 1) - 1) / (c + 1) =
      (Real.log (c + 1) * (2 * c + 1) - c) / ((c + 1) * c ^ 2) := by
    field_simp
    ring
  have : 0 ≤ (Real.log (c + 1) * (2 * c + 1) - c) / ((c + 1) * c ^ 2) := by
    apply div_nonneg _ (by positivity)
    nlinarith
  linarith

/-! ### Shearer's induction -/

section Induction

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree of `x` inside the vertex set `U`. -/
noncomputable def dg (U : Finset V) (x : V) : ℝ := ∑ y ∈ U, if G.Adj x y then (1 : ℝ) else 0

/-- Degree sum (twice the number of edges) of the vertex set `U`. -/
noncomputable def dsum (U : Finset V) : ℝ := ∑ x ∈ U, dg G U x

omit [DecidableEq V] in
lemma dg_nonneg (U : Finset V) (x : V) : 0 ≤ dg G U x :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [DecidableEq V] in
lemma dsum_nonneg (U : Finset V) : 0 ≤ dsum G U :=
  Finset.sum_nonneg fun _ _ => dg_nonneg G _ _

lemma dg_split {U W : Finset V} (h : W ⊆ U) (x : V) : dg G U x = dg G (U \ W) x + dg G W x := by
  unfold dg; rw [Finset.sum_sdiff h]

omit [DecidableEq V] in
lemma dg_comm_sum (A B : Finset V) :
    ∑ x ∈ A, dg G B x = ∑ y ∈ B, dg G A y := by
  unfold dg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [G.adj_comm]

/-- Removing `W ⊆ U`: `D(U) = D(U ∖ W) + 2 Σ_{y ∈ W} deg_U y - D(W)`. -/
lemma dsum_split {U W : Finset V} (h : W ⊆ U) :
    dsum G U = dsum G (U \ W) + 2 * ∑ y ∈ W, dg G U y - dsum G W := by
  have h1 : dsum G U = ∑ x ∈ U \ W, dg G U x + ∑ x ∈ W, dg G U x := by
    unfold dsum; rw [Finset.sum_sdiff h]
  have h2 : ∑ x ∈ U \ W, dg G U x = dsum G (U \ W) + ∑ x ∈ U \ W, dg G W x := by
    unfold dsum; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => dg_split G h x
  have h3 : ∑ x ∈ U \ W, dg G W x = ∑ y ∈ W, dg G U y - dsum G W := by
    rw [dg_comm_sum]
    unfold dsum; rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => (dg_split G h y).symm
  rw [h1, h2, h3]; ring

variable {G}

omit [DecidableEq V] in
lemma dg_eq_card (U : Finset V) (v : V) : dg G U v = ((U.filter (G.Adj v)).card : ℝ) := by
  unfold dg; rw [Finset.sum_boole]

/-- In a triangle-free graph the closed neighbourhood `W = N[v]` has degree sum `2 deg v`. -/
lemma dsum_closedNbhd (hT : ∀ x a b, G.Adj x a → G.Adj x b → ¬ G.Adj a b)
    (U : Finset V) (v : V) :
    dsum G (insert v (U.filter (G.Adj v))) = 2 * dg G U v := by
  set N := U.filter (G.Adj v) with hN
  have hvN : v ∉ N := by simp [hN]
  have hv : dg G (insert v N) v = N.card := by
    unfold dg
    rw [Finset.sum_insert hvN]
    simp only [SimpleGraph.irrefl, ↓reduceIte, zero_add]
    rw [Finset.sum_boole,
      Finset.filter_true_of_mem fun u hu => (Finset.mem_filter.mp hu).2]
  have hu : ∀ u ∈ N, dg G (insert v N) u = 1 := by
    intro u hu
    have huv : G.Adj u v := ((Finset.mem_filter.mp hu).2).symm
    unfold dg
    rw [Finset.sum_insert hvN]
    simp only [huv, ↓reduceIte, add_eq_left]
    refine Finset.sum_eq_zero fun w hw => ?_
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    exact hT v u w (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
  unfold dsum
  rw [Finset.sum_insert hvN, hv, Finset.sum_congr rfl hu, dg_eq_card]
  simp; ring

omit [DecidableEq V] in
/-- The averaging identity `Σ_v Σ_{u ∈ N(v)} deg u = Σ_u deg u ²`. -/
lemma sum_nbhd_dg (U : Finset V) :
    ∑ v ∈ U, ∑ u ∈ U.filter (G.Adj v), dg G U u = ∑ u ∈ U, dg G U u ^ 2 := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sq]
  conv_rhs => rw [dg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj v u
  · simp [h, h.symm, dg_eq_card]
  · have h' : ¬ G.Adj u v := fun h' => h h'.symm
    simp [h, h']

/-- **Shearer's theorem** (average-degree form): in a triangle-free graph every vertex set `U`
contains an independent set of size at least `|U| · f(2 e(U) / |U|)`. -/
theorem shearer (hT : ∀ x a b, G.Adj x a → G.Adj x b → ¬ G.Adj a b) (U : Finset V) :
    ∃ I ⊆ U, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧
      (U.card : ℝ) * shF (dsum G U / U.card) ≤ I.card := by
  induction h : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
  subst h
  rcases (dsum_nonneg G U).eq_or_lt with hD | hD
  · -- no edges: `U` itself is independent
    refine ⟨U, subset_refl _, fun a ha b hb hab => ?_, ?_⟩
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => dg_nonneg G U x).mp hD.symm a ha
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by split_ifs <;> norm_num).mp h0 b hb
      simp [hab] at h1
    · rw [← hD, zero_div]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (shF_le_one le_rfl)
  -- the generic step
  have hU : U.Nonempty := by
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp [dsum] at hD
    · exact hU
  have hn : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  set n : ℝ := (U.card : ℝ) with hn_def
  set d : ℝ := dsum G U / n with hd_def
  have hd : 0 < d := div_pos hD hn
  have hDn : dsum G U = n * d := by rw [hd_def]; field_simp
  set F := shF d
  set S := shS d
  have hS := shS_nonpos d
  have hode := shF_ode hd
  -- choose `v` by averaging
  let term : V → ℝ := fun v => (1 - F + S * d) + (-F + S * d) * dg G U v +
    (-2 * S) * ∑ u ∈ U.filter (G.Adj v), dg G U u
  have hsum : ∑ v ∈ U, term v = (1 - F + S * d) * n + (-F + S * d) * dsum G U +
      (-2 * S) * ∑ u ∈ U, dg G U u ^ 2 := by
    simp only [term]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_nbhd_dg, Finset.sum_const, nsmul_eq_mul, dsum]
    ring
  have hCS : dsum G U ^ 2 ≤ n * ∑ u ∈ U, dg G U u ^ 2 := by
    simpa [dsum] using sq_sum_le_card_mul_sum_sq (s := U) (f := dg G U)
  have hQ : n * d ^ 2 ≤ ∑ u ∈ U, dg G U u ^ 2 := by
    rw [hDn] at hCS
    have : n * (n * d ^ 2) ≤ n * ∑ u ∈ U, dg G U u ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this hn
  have hsum_nonneg : 0 ≤ ∑ v ∈ U, term v := by
    rw [hsum, hDn]
    have : (-2 * S) * (n * d ^ 2) ≤ (-2 * S) * ∑ u ∈ U, dg G U u ^ 2 :=
      mul_le_mul_of_nonneg_left hQ (by linarith)
    have e : (1 - F + S * d) * n + (-F + S * d) * (n * d) + (-2 * S) * (n * d ^ 2) =
        n * (1 - (d + 1) * F + S * (d - d ^ 2)) := by ring
    rw [hode, mul_zero] at e
    linarith
  obtain ⟨v, hvU, hv⟩ : ∃ v ∈ U, 0 ≤ term v := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_lt_sum_of_nonempty hU hcon
    simp at this
    linarith
  -- recurse on `U ∖ N[v]`
  set N := U.filter (G.Adj v) with hN
  set W := insert v N with hW
  have hWU : W ⊆ U := Finset.insert_subset hvU (Finset.filter_subset _ _)
  set U' := U \ W with hU'
  have hvN : v ∉ N := by simp [hN]
  have hcardW : (W.card : ℝ) = 1 + dg G U v := by
    rw [hW, Finset.card_insert_of_notMem hvN, dg_eq_card]; push_cast; ring
  have hcard' : (U'.card : ℝ) = n - 1 - dg G U v := by
    have := Finset.card_sdiff_add_card_eq_card hWU
    have : (U'.card : ℝ) + W.card = U.card := by exact_mod_cast this
    rw [hcardW] at this; rw [hn_def]; linarith
  have hD' : dsum G U' = dsum G U - 2 * ∑ u ∈ N, dg G U u := by
    have h1 := dsum_split G hWU
    rw [dsum_closedNbhd hT, hW, Finset.sum_insert hvN] at h1
    rw [hU', hW]; linarith
  have hlt : U'.card < U.card := by
    apply Finset.card_lt_card
    refine ⟨Finset.sdiff_subset, fun hsub => ?_⟩
    have := hsub hvU
    simp [hU', hW] at this
  obtain ⟨I, hIU, hI, hIc⟩ := ih _ hlt U' rfl
  have hvI : v ∉ I := fun hvI => by
    have := hIU hvI; simp [hU', hW] at this
  have hIv : ∀ x ∈ I, ¬ G.Adj v x := fun x hx hvx => by
    have := hIU hx
    simp only [hU', hW, hN, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter] at this
    exact this.2 (Or.inr ⟨this.1, hvx⟩)
  refine ⟨insert v I, Finset.insert_subset hvU (hIU.trans Finset.sdiff_subset), ?_, ?_⟩
  · intro a ha b hb
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact G.irrefl
    · exact hIv b hb
    · exact fun h => hIv a ha h.symm
    · exact hI a ha b hb
  · rw [Finset.card_insert_of_notMem hvI]
    push_cast
    -- convexity at the new average degree
    have htan : (U'.card : ℝ) * F + S * (dsum G U' - U'.card * d) ≤
        (U'.card : ℝ) * shF (dsum G U' / U'.card) := by
      rcases (Nat.cast_nonneg (α := ℝ) U'.card).eq_or_lt with hm | hm
      · have hU'e : U' = ∅ := by
          rw [← Finset.card_eq_zero]; exact_mod_cast hm.symm
        have hd0 : dsum G U' = 0 := by unfold dsum; rw [hU'e, Finset.sum_empty]
        rw [hd0, ← hm]; simp
      · have := shF_tangent (div_nonneg (dsum_nonneg G U') hm.le) hd
        have e : (U'.card : ℝ) * (F + S * (dsum G U' / U'.card - d)) =
            (U'.card : ℝ) * F + S * (dsum G U' - U'.card * d) := by
          have hmD : (U'.card : ℝ) * (dsum G U' / U'.card) = dsum G U' := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hm.ne']
          linear_combination S * hmD
        rw [← e]
        exact mul_le_mul_of_nonneg_left this hm.le
    have key : 1 + ((U'.card : ℝ) * F + S * (dsum G U' - U'.card * d)) - n * F = term v := by
      rw [hD', hcard', hDn]; simp only [term]; ring
    linarith

end Induction

/-! ### The Ramsey bound -/

/-- If `k ≤ n · f(k)` then every graph on `n` vertices has a triangle or an independent
`k`-set, so `R(3,k) ≤ n`. -/
lemma classicalRamsey_three_le {k n : ℕ} (hk : 2 ≤ k) (hn : (k : ℝ) ≤ n * shF k) :
    SimpleGraph.classicalRamsey 3 k ≤ n := by
  unfold SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  apply Nat.sInf_le
  intro C
  classical
  by_contra hcon
  rw [not_or, ← SimpleGraph.not_cliqueFree_iff_top_isContained,
    ← SimpleGraph.not_cliqueFree_iff_top_isContained, not_not, not_not] at hcon
  obtain ⟨h3, hk'⟩ := hcon
  have hT : ∀ x a b, C.Adj x a → C.Adj x b → ¬ C.Adj a b := by
    intro x a b hxa hxb hab
    exact h3 {x, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxa, hxb, hab⟩)
  -- an independent set of size `≥ k` gives a `k`-clique of `Cᶜ`
  have hind : ∀ I : Finset (Fin n), (∀ a ∈ I, ∀ b ∈ I, ¬ C.Adj a b) → I.card < k := by
    intro I hI
    by_contra hge
    push Not at hge
    obtain ⟨t, htI, htk⟩ := Finset.exists_subset_card_eq hge
    refine hk' t ⟨fun a ha b hb hab => ?_, htk⟩
    rw [SimpleGraph.compl_adj]
    exact ⟨hab, hI a (htI ha) b (htI hb)⟩
  -- degrees are `< k`
  have hdeg : ∀ x, dg C Finset.univ x ≤ k := by
    intro x
    rw [dg_eq_card]
    have := hind (Finset.univ.filter (C.Adj x)) fun a ha b hb =>
      hT x a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    exact_mod_cast this.le
  obtain ⟨I, -, hI, hIc⟩ := shearer hT (Finset.univ : Finset (Fin n))
  have hIk := hind I hI
  rw [Finset.card_univ, Fintype.card_fin] at hIc
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg (α := ℝ) n).eq_or_lt with h | h
    · rw [← h, zero_mul] at hn; linarith
    · exact h
  have havg : dsum C Finset.univ / n ≤ k := by
    rw [div_le_iff₀ hn0]
    calc dsum C Finset.univ ≤ ∑ _x : Fin n, (k : ℝ) := Finset.sum_le_sum fun x _ => hdeg x
      _ = k * n := by simp [mul_comm]
  have hF := shF_anti (div_nonneg (dsum_nonneg C _) hn0.le) hk0 havg
  have : (k : ℝ) ≤ I.card := by
    calc (k : ℝ) ≤ n * shF k := hn
      _ ≤ n * shF (dsum C Finset.univ / n) := mul_le_mul_of_nonneg_left hF hn0.le
      _ ≤ I.card := hIc
  have : (I.card : ℝ) < k := by exact_mod_cast hIk
  linarith

/-- `R(3,k) ≤ k² / (log k - 1) + 1` once `log k > 1`. -/
lemma classicalRamsey_three_le_real {k : ℕ} (hk : 2 ≤ k) (hL : 1 < Real.log k) :
    (SimpleGraph.classicalRamsey 3 k : ℝ) ≤ (k : ℝ) ^ 2 / (Real.log k - 1) + 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlow := shF_lower hk2
  have hpos : 0 < (Real.log k - 1) / k := div_pos (by linarith) hk0
  have hFpos : 0 < shF k := lt_of_lt_of_le hpos hlow
  set n := ⌈(k : ℝ) / shF k⌉₊
  have hn : (k : ℝ) ≤ n * shF k := by
    have := Nat.le_ceil ((k : ℝ) / shF k)
    rwa [div_le_iff₀ hFpos] at this
  have hR := classicalRamsey_three_le hk hn
  have hn' : (n : ℝ) < k / shF k + 1 := Nat.ceil_lt_add_one (div_nonneg hk0.le hFpos.le)
  have hkF : (k : ℝ) / shF k ≤ k / ((Real.log k - 1) / k) :=
    div_le_div_of_nonneg_left hk0.le hpos hlow
  have e : (k : ℝ) / ((Real.log k - 1) / k) = (k : ℝ) ^ 2 / (Real.log k - 1) := by
    rw [div_div_eq_mul_div, sq]
  have : (SimpleGraph.classicalRamsey 3 k : ℝ) ≤ n := by exact_mod_cast hR
  linarith

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

/--
Shearer [Sh83] proved $R(3,k) \leq (1+o(1))\frac{k^2}{\log k}$.
-/
theorem erdos_165.variants.upper :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (R(3, k) : ℝ) ≤ (1 + ε) * (k : ℝ) ^ 2 / Real.log k := by
  intro ε hε
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max 2 ((2 + ε) / ε)), eventually_ge_atTop 2]
    with k hL hk
  have hL2 : 2 ≤ Real.log k := le_trans (le_max_left _ _) hL
  have hLε : (2 + ε) / ε ≤ Real.log k := le_trans (le_max_right _ _) hL
  have hεL : 2 + ε ≤ ε * Real.log k := by
    rw [div_le_iff₀ hε] at hLε; linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hLk : Real.log k ≤ k := by
    have := Real.log_le_sub_one_of_pos hk0; linarith
  refine le_trans (classicalRamsey_three_le_real hk (by linarith)) ?_
  set L := Real.log k
  have hL1 : 0 < L - 1 := by linarith
  have hL0 : 0 < L := by linarith
  rw [div_add_one hL1.ne', div_le_div_iff₀ hL1 hL0]
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have h1 : (2 + ε) * (k : ℝ) ^ 2 ≤ ε * L * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hεL hk2
  have h2 : L ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ hL0.le hLk 2
  nlinarith

end Erdos165
