module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 1195: a set of infinite measure with no integral ratios (Haight 1970)

Standalone proof of `Erdos1195.erdos_1195.variants.exists_set` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1195.lean` @ `5df6107b116f`).
The definitions, the docstring and the signature are copied verbatim (the `category`/`AMS`
attributes are dropped, as in the sibling modules; the main theorem `erdos_1195` is not stated).

The existence of such a set is due to Haight [Ha70] and, independently, Szemerédi [Sz71]. Neither
paper was consulted. The route is our own write-up of the *logarithmic comb* idea used by
Ho–GPT-5.4 Pro [HoGPT] for the sharp growth rate (formalized in `plby/lean-proofs`,
`ErdosProblems/Erdos1195.lean`, which is related work and is not reused here). For existence alone
no alignment of frequencies is needed, which keeps the proof short.

Work in `u = log x`. Put `w i = 16^{-(i+1)}`.

* (`exists_freq`) Simultaneous Dirichlet by pigeonhole: there is an even `Q i = 2 q i > 0` with
  `Q i · log n` within `w i` of an integer for every `n ≤ 3^{4i+1}`.
* (`comb`) The stage-`i` comb is the union of the `q i` teeth
  `4i + (r + 1/2 ± w i)/Q i`, `r < q i`; it lies in `(4i, 4i + 1/2)` and has measure `w i`.
* (`shadow`) The stage-`j` shadow is `{v | Q j · v - 1/2` within `2 w j` of `ℤ}`; it meets each
  unit interval `[a, a+1)` in measure `≤ 4 w j`.
* (`stage`) Stage `i` is its comb minus all later shadows; it keeps measure `≥ w i / 2`, since
  `∑_{j>i} 4 w j = (4/15) w i`.
* `S = exp '' ⋃ stage i`. If `x = n y` with `n ≥ 2`, `log x` in stage `j`, `log y` in stage `i`,
  then `j > i` (each stage has logarithmic width `1/2 < log 2`), `n ≤ 3^{4j+1}`, and
  `log y = log x - log n` lies in the shadow of stage `j`: a contradiction.
* Stage `i` has `x`-measure `≥ e^{4i} w i / 2 ≥ 2^i / 32` (change of variables), so `volume S = ⊤`.

*References:*
- [erdosproblems.com/1195](https://www.erdosproblems.com/1195)
- [Ha70] Haight, J. A., *A linear set of infinite measure with no two points having integral
  ratio*. Mathematika (1970), 133--138.
- [Sz71] Szemerédi, E., *On a problem of W. Schmidt*. Studia Sci. Math. Hungar. (1971), 287--288.
- [HoGPT] Ho, Boon Suan and GPT-5.4 Pro, comments on Erdős Problem 1195. erdosproblems.com forum
  thread.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Erdos1195

/-- The Lebesgue measure $\lvert S\cap (0,x)\rvert$ of $S\cap (0,x)$, as a real number. -/
noncomputable def countingFunction (S : Set ℝ) (x : ℝ) : ℝ :=
  (volume (S ∩ Set.Ioo 0 x)).toReal

/-- `IntegerRatioFree S` says that $x/y$ is not an integer for all distinct $x,y\in S$. Negative
integers are included. Since `x / 0 = 0` in Lean, a set with at least two points cannot contain
`0`; this does not affect measures. -/
def IntegerRatioFree (S : Set ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y → ∀ z : ℤ, x / y ≠ z

/-- `IsGrowthRate F` says that $F$ is nonnegative and non-decreasing on $[1,\infty)$ and tends to
infinity. We use $F:\mathbb{R}\to\mathbb{R}$; only its values on $[1,\infty)$ matter. -/
def IsGrowthRate (F : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ F x) ∧ MonotoneOn F (Set.Ici 1) ∧ Tendsto F atTop atTop

/-- `HasSet F` says that there is a measurable set $S$ of infinite measure such that $x/y$ is
never an integer for distinct $x,y\in S$, and $\lvert S\cap (0,x)\rvert\geq F(x)$ for all
sufficiently large $x$. -/
def HasSet (F : ℝ → ℝ) : Prop :=
  ∃ S : Set ℝ, MeasurableSet S ∧ volume S = ⊤ ∧ IntegerRatioFree S ∧
    ∀ᶠ x in atTop, F x ≤ countingFunction S x

/-- The answer: the growth rates $F$ with $\int_1^\infty F(x)/x^2\,dx<\infty$. For a non-negative
monotone $F$, `IntegrableOn` is equivalent to this integral being finite. -/
def erdos_1195.answer : Set (ℝ → ℝ) :=
  {F | IsGrowthRate F ∧ IntegrableOn (fun x ↦ F x / x ^ 2) (Set.Ici 1)}

end Erdos1195

namespace Erdos1195Haight

open Real

/-! ## Simultaneous Dirichlet approximation by pigeonhole -/

lemma dirichlet_simul (N K : ℕ) (hK : 0 < K) (t : Fin N → ℝ) :
    ∃ q : ℕ, 0 < q ∧ ∀ n, ∃ m : ℤ, |(q : ℝ) * t n - m| < 1 / K := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  let f : Fin (K ^ N + 1) → (Fin N → Fin K) := fun a n =>
    ⟨⌊(K : ℝ) * Int.fract (((a : ℕ) : ℝ) * t n)⌋₊, by
      rw [Nat.floor_lt (by have := Int.fract_nonneg (((a : ℕ) : ℝ) * t n); positivity)]
      have := Int.fract_lt_one (((a : ℕ) : ℝ) * t n)
      calc (K : ℝ) * Int.fract (((a : ℕ) : ℝ) * t n) < K * 1 := by gcongr
        _ = K := mul_one _⟩
  have hcard : Fintype.card (Fin N → Fin K) < Fintype.card (Fin (K ^ N + 1)) := by simp
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have key : ∀ a b : Fin (K ^ N + 1), (a : ℕ) < b → f a = f b →
      ∃ q : ℕ, 0 < q ∧ ∀ n, ∃ m : ℤ, |(q : ℝ) * t n - m| < 1 / K := by
    intro a b hlt hf
    refine ⟨b - a, by omega, fun n => ?_⟩
    have h' : ⌊(K : ℝ) * Int.fract (((a : ℕ) : ℝ) * t n)⌋₊ =
        ⌊(K : ℝ) * Int.fract (((b : ℕ) : ℝ) * t n)⌋₊ := by
      have := congrArg Fin.val (congrFun hf n)
      simpa [f] using this
    refine ⟨⌊((b : ℕ) : ℝ) * t n⌋ - ⌊((a : ℕ) : ℝ) * t n⌋, ?_⟩
    have hsub : (((b : ℕ) - (a : ℕ) : ℕ) : ℝ) = ((b : ℕ) : ℝ) - ((a : ℕ) : ℝ) := by
      rw [Nat.cast_sub hlt.le]
    have e : (((b : ℕ) - (a : ℕ) : ℕ) : ℝ) * t n -
        ((⌊((b : ℕ) : ℝ) * t n⌋ - ⌊((a : ℕ) : ℝ) * t n⌋ : ℤ) : ℝ) =
        Int.fract (((b : ℕ) : ℝ) * t n) - Int.fract (((a : ℕ) : ℝ) * t n) := by
      rw [hsub, Int.fract, Int.fract]; push_cast; ring
    rw [e]
    set fa := Int.fract (((a : ℕ) : ℝ) * t n)
    set fb := Int.fract (((b : ℕ) : ℝ) * t n)
    have ha0 : 0 ≤ (K : ℝ) * fa := by have := Int.fract_nonneg (((a : ℕ) : ℝ) * t n); positivity
    have hb0 : 0 ≤ (K : ℝ) * fb := by have := Int.fract_nonneg (((b : ℕ) : ℝ) * t n); positivity
    have h1 := Nat.floor_le ha0
    have h2 := Nat.lt_floor_add_one ((K : ℝ) * fa)
    have h3 := Nat.floor_le hb0
    have h4 := Nat.lt_floor_add_one ((K : ℝ) * fb)
    rw [h'] at h1 h2
    rw [abs_sub_lt_iff, lt_div_iff₀ hKpos, lt_div_iff₀ hKpos]
    constructor <;> nlinarith
  have hne : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key a b h hfab
  · exact key b a h hfab.symm

/-! ## Parameters -/

/-- The phase width of stage `j`. -/
noncomputable def w (j : ℕ) : ℝ := (1 / 16 : ℝ) ^ (j + 1)

lemma w_pos (j : ℕ) : 0 < w j := by unfold w; positivity

lemma w_le (j : ℕ) : w j ≤ 1 / 16 := by
  unfold w
  calc (1 / 16 : ℝ) ^ (j + 1) ≤ (1 / 16) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 16 := pow_one _

/-- The largest ratio that stage `j` has to control. -/
def Nb (j : ℕ) : ℕ := 3 ^ (4 * j + 1)

lemma exists_freq (j : ℕ) : ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, n ≤ Nb j →
    ∃ m : ℤ, |(2 * q : ℝ) * Real.log n - m| < w j := by
  obtain ⟨q, hq, h⟩ := dirichlet_simul (Nb j + 1) (2 * 16 ^ (j + 1)) (by positivity)
    (fun n => Real.log ((n : ℕ) : ℝ))
  refine ⟨q, hq, fun n hn => ?_⟩
  obtain ⟨m, hm⟩ := h ⟨n, by omega⟩
  refine ⟨2 * m, ?_⟩
  have e : (2 * q : ℝ) * Real.log n - ((2 * m : ℤ) : ℝ) = 2 * ((q : ℝ) * Real.log n - m) := by
    push_cast; ring
  have hw : (2 : ℝ) * (1 / ((2 * 16 ^ (j + 1) : ℕ) : ℝ)) = w j := by
    unfold w; push_cast; rw [div_pow, one_pow]; field_simp
  rw [e, abs_mul, abs_two, ← hw]
  exact mul_lt_mul_of_pos_left hm (by norm_num)

/-- Half the stage-`j` frequency. -/
noncomputable def qf (j : ℕ) : ℕ := Classical.choose (exists_freq j)

/-- The stage-`j` frequency (even). -/
noncomputable def Q (j : ℕ) : ℕ := 2 * qf j

lemma qf_pos (j : ℕ) : 0 < qf j := (Classical.choose_spec (exists_freq j)).1

lemma Q_pos (j : ℕ) : (0 : ℝ) < Q j := by
  have := qf_pos j; unfold Q; push_cast; positivity

lemma Q_rec (j : ℕ) {n : ℕ} (hn : n ≤ Nb j) :
    ∃ m : ℤ, |(Q j : ℝ) * Real.log n - m| < w j := by
  have := (Classical.choose_spec (exists_freq j)).2 n hn
  unfold Q; push_cast; exact this

/-! ## Combs, shadows and stages (in the logarithmic coordinate) -/

/-- Tooth `r` of the stage-`j` comb. -/
noncomputable def tooth (j r : ℕ) : Set ℝ :=
  Set.Ioo (4 * j + ((r : ℝ) + 1 / 2 - w j) / Q j) (4 * j + ((r : ℝ) + 1 / 2 + w j) / Q j)

/-- The stage-`j` comb. -/
noncomputable def comb (j : ℕ) : Set ℝ := ⋃ r ∈ Finset.range (qf j), tooth j r

/-- The stage-`j` shadow: phase `Q j · v - 1/2` within `2 w j` of an integer. -/
noncomputable def shadow (j : ℕ) : Set ℝ :=
  ⋃ k : ℤ, {v : ℝ | |(Q j : ℝ) * v - 1 / 2 - k| < 2 * w j}

/-- All shadows of stages after `i`. -/
noncomputable def future (i : ℕ) : Set ℝ := ⋃ k : ℕ, shadow (i + 1 + k)

/-- Stage `i`: its comb minus every later shadow. -/
noncomputable def stage (i : ℕ) : Set ℝ := comb i \ future i

/-- The logarithmic image of the set. -/
noncomputable def U : Set ℝ := ⋃ i, stage i

/-- The set. -/
noncomputable def S : Set ℝ := Real.exp '' U

lemma tooth_phase {j r : ℕ} {v : ℝ} (hv : v ∈ tooth j r) :
    |(Q j : ℝ) * v - 1 / 2 - (((Q j * (4 * j) + r : ℕ) : ℤ) : ℝ)| < w j := by
  have hQ := Q_pos j
  obtain ⟨h1, h2⟩ := hv
  have m1 := mul_lt_mul_of_pos_left h1 hQ
  have m2 := mul_lt_mul_of_pos_left h2 hQ
  have c1 : (Q j : ℝ) * (4 * j + ((r : ℝ) + 1 / 2 - w j) / Q j) =
      (Q j : ℝ) * (4 * j) + (r + 1 / 2 - w j) := by field_simp
  have c2 : (Q j : ℝ) * (4 * j + ((r : ℝ) + 1 / 2 + w j) / Q j) =
      (Q j : ℝ) * (4 * j) + (r + 1 / 2 + w j) := by field_simp
  push_cast
  rw [abs_sub_lt_iff]
  constructor <;> linarith

lemma comb_sub (j : ℕ) : comb j ⊆ Set.Ioo (4 * j : ℝ) (4 * j + 1 / 2) := by
  intro v hv
  simp only [comb, Set.mem_iUnion, Finset.mem_range] at hv
  obtain ⟨r, hr, h1, h2⟩ := hv
  have hQ := Q_pos j
  have hw := w_le j
  have hw0 := w_pos j
  constructor
  · have : 0 < ((r : ℝ) + 1 / 2 - w j) / Q j :=
      div_pos (by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith) hQ
    linarith
  · have hr' : (r : ℝ) + 1 ≤ qf j := by exact_mod_cast hr
    have : ((r : ℝ) + 1 / 2 + w j) / Q j ≤ 1 / 2 := by
      rw [div_le_iff₀ hQ]; unfold Q; push_cast; linarith
    linarith

lemma volume_comb (j : ℕ) : volume (comb j) = ENNReal.ofReal (w j) := by
  have hQ := Q_pos j
  have hw := w_le j
  have hw0 := w_pos j
  unfold comb
  rw [measure_biUnion_finset]
  · simp only [tooth, Real.volume_Ioo]
    have e : ∀ r : ℕ, 4 * (j : ℝ) + ((r : ℝ) + 1 / 2 + w j) / Q j -
        (4 * j + ((r : ℝ) + 1 / 2 - w j) / Q j) = 2 * w j / Q j := by
      intro r; field_simp; ring
    simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hq0 : (qf j : ℝ) ≠ 0 := by have := qf_pos j; positivity
    unfold Q; push_cast; field_simp
  · intro r _ r' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro v hv hv'
    obtain ⟨a1, a2⟩ := hv
    obtain ⟨b1, b2⟩ := hv'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have hh : (r : ℝ) + 1 ≤ r' := by exact_mod_cast h
      have : ((r : ℝ) + 1 / 2 + w j) / Q j ≤ ((r' : ℝ) + 1 / 2 - w j) / Q j :=
        div_le_div_of_nonneg_right (by linarith) hQ.le
      linarith
    · have hh : (r' : ℝ) + 1 ≤ r := by exact_mod_cast h
      have : ((r' : ℝ) + 1 / 2 + w j) / Q j ≤ ((r : ℝ) + 1 / 2 - w j) / Q j :=
        div_le_div_of_nonneg_right (by linarith) hQ.le
      linarith
  · intro r _; exact measurableSet_Ioo

lemma isOpen_shadow (j : ℕ) : IsOpen (shadow j) :=
  isOpen_iUnion fun _ => isOpen_lt (by fun_prop) continuous_const

lemma isOpen_future (i : ℕ) : IsOpen (future i) :=
  isOpen_iUnion fun _ => isOpen_shadow _

lemma measurableSet_stage (i : ℕ) : MeasurableSet (stage i) := by
  refine MeasurableSet.diff ?_ (isOpen_future i).measurableSet
  exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo

lemma measurableSet_U : MeasurableSet U := MeasurableSet.iUnion measurableSet_stage

/-- A shadow meets a unit interval `[a, a+1)` in measure at most `4 w j`. -/
lemma volume_shadow_le (j a : ℕ) :
    volume (Set.Ico (a : ℝ) (a + 1) ∩ shadow j) ≤ ENNReal.ofReal (4 * w j) := by
  have hQ := Q_pos j
  have hw := w_le j
  have hw0 := w_pos j
  have hcov : Set.Ico (a : ℝ) (a + 1) ∩ shadow j ⊆ ⋃ k ∈ Finset.range (Q j),
      Set.Ioo (a + ((k : ℝ) + 1 / 2 - 2 * w j) / Q j) (a + ((k : ℝ) + 1 / 2 + 2 * w j) / Q j) := by
    rintro v ⟨⟨hv1, hv2⟩, hv⟩
    simp only [shadow, Set.mem_iUnion, Set.mem_ofPred_eq] at hv
    obtain ⟨m, hm⟩ := hv
    rw [abs_sub_lt_iff] at hm
    have qa1 : (Q j : ℝ) * a ≤ Q j * v := mul_le_mul_of_nonneg_left hv1 hQ.le
    have qa2 : (Q j : ℝ) * v < Q j * (a + 1) := mul_lt_mul_of_pos_left hv2 hQ
    have lo : ((Q j * a : ℕ) : ℤ) ≤ m := by
      have : ((Q j * a : ℕ) : ℝ) - 1 < (m : ℝ) := by push_cast; linarith
      have : ((Q j * a : ℕ) : ℤ) - 1 < m := by exact_mod_cast this
      omega
    have hi : m < ((Q j * a : ℕ) : ℤ) + Q j := by
      have : (m : ℝ) < ((Q j * a : ℕ) : ℝ) + Q j := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = ((Q j * a : ℕ) : ℤ) + k := ⟨(m - (Q j * a : ℕ)).toNat, by omega⟩
    have hkQ : k < Q j := by omega
    have hkr : (m : ℝ) = (Q j : ℝ) * a + k := by rw [hk]; push_cast; ring
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨k, hkQ, ?_, ?_⟩
    · have : ((k : ℝ) + 1 / 2 - 2 * w j) / Q j < v - a := by
        rw [div_lt_iff₀ hQ]; nlinarith
      linarith
    · have : v - a < ((k : ℝ) + 1 / 2 + 2 * w j) / Q j := by
        rw [lt_div_iff₀ hQ]; nlinarith
      linarith
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [Real.volume_Ioo]
  have e : ∀ k : ℕ, (a : ℝ) + ((k : ℝ) + 1 / 2 + 2 * w j) / Q j -
      (a + ((k : ℝ) + 1 / 2 - 2 * w j) / Q j) = 4 * w j / Q j := by
    intro k; field_simp; ring
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_iff_eq_or_lt]; left; field_simp

lemma tsum_future (i : ℕ) :
    ∑' k : ℕ, 4 * w (i + 1 + k) = 4 / 15 * w i := by
  have e : ∀ k : ℕ, 4 * w (i + 1 + k) = (4 * (1 / 16) ^ (i + 2)) * (1 / 16 : ℝ) ^ k := by
    intro k; unfold w; rw [mul_assoc, ← pow_add]; ring_nf
  simp only [e]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  unfold w; ring

lemma summable_future (i : ℕ) : Summable fun k : ℕ => 4 * w (i + 1 + k) := by
  have e : ∀ k : ℕ, 4 * w (i + 1 + k) = (4 * (1 / 16) ^ (i + 2)) * (1 / 16 : ℝ) ^ k := by
    intro k; unfold w; rw [mul_assoc, ← pow_add]; ring_nf
  simp only [e]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma volume_future_le (i : ℕ) :
    volume (Set.Ico ((4 * i : ℕ) : ℝ) ((4 * i : ℕ) + 1) ∩ future i) ≤
      ENNReal.ofReal (4 / 15 * w i) := by
  rw [future, Set.inter_iUnion]
  refine (measure_iUnion_le _).trans ?_
  calc ∑' k : ℕ, volume (Set.Ico ((4 * i : ℕ) : ℝ) ((4 * i : ℕ) + 1) ∩ shadow (i + 1 + k))
      ≤ ∑' k : ℕ, ENNReal.ofReal (4 * w (i + 1 + k)) :=
        ENNReal.tsum_le_tsum fun k => volume_shadow_le _ _
    _ = ENNReal.ofReal (4 / 15 * w i) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := w_pos (i + 1 + k); positivity)
          (summable_future i), tsum_future]

lemma volume_stage (i : ℕ) : ENNReal.ofReal (w i / 2) ≤ volume (stage i) := by
  have hw0 := w_pos i
  have hsub : comb i \ (Set.Ico ((4 * i : ℕ) : ℝ) ((4 * i : ℕ) + 1) ∩ future i) ⊆ stage i := by
    rintro v ⟨hc, hn⟩
    refine ⟨hc, fun hf => hn ⟨?_, hf⟩⟩
    obtain ⟨h1, h2⟩ := comb_sub i hc
    constructor <;> push_cast <;> linarith
  calc ENNReal.ofReal (w i / 2) ≤ ENNReal.ofReal (w i) - ENNReal.ofReal (4 / 15 * w i) := by
        rw [← ENNReal.ofReal_sub _ (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ volume (comb i) - volume (Set.Ico ((4 * i : ℕ) : ℝ) ((4 * i : ℕ) + 1) ∩ future i) := by
        rw [volume_comb]; exact tsub_le_tsub_left (volume_future_le i) _
    _ ≤ volume (comb i \ (Set.Ico ((4 * i : ℕ) : ℝ) ((4 * i : ℕ) + 1) ∩ future i)) :=
        le_measure_sdiff
    _ ≤ volume (stage i) := measure_mono hsub

/-- Change of variables `x = e^u` on a set of `u ≥ c`. -/
lemma volume_exp_image_ge {s : Set ℝ} (hs : MeasurableSet s) {c : ℝ} (hc : ∀ u ∈ s, c ≤ u) :
    ENNReal.ofReal (Real.exp c) * volume s ≤ volume (Real.exp '' s) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun _ => (1 : ENNReal))
  simp only [mul_one, MeasureTheory.setLIntegral_one] at h
  rw [h, ← MeasureTheory.setLIntegral_const]
  refine setLIntegral_mono' hs fun u hu => ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_pos (Real.exp_pos u)]
  exact Real.exp_le_exp.mpr (hc u hu)

lemma exp_four_ge : (32 : ℝ) ≤ Real.exp 4 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc (32 : ℝ) ≤ 2.7182818283 ^ 4 := by norm_num
    _ ≤ Real.exp 1 ^ 4 := by gcongr

lemma volume_S_ge (i : ℕ) : ENNReal.ofReal (2 ^ i / 32) ≤ volume S := by
  have hst : ∀ u ∈ stage i, ((4 * i : ℕ) : ℝ) ≤ u := by
    intro u hu
    have := (comb_sub i hu.1).1
    push_cast; linarith
  have h1 := volume_exp_image_ge (measurableSet_stage i) hst
  have h2 : Real.exp '' stage i ⊆ S := Set.image_mono (Set.subset_iUnion stage i)
  refine le_trans ?_ (h1.trans (measure_mono h2))
  refine le_trans ?_ (mul_le_mul_right (volume_stage i) _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp ((4 * i : ℕ) : ℝ) = Real.exp 4 ^ i := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [he]
  have hp : (32 : ℝ) ^ i ≤ Real.exp 4 ^ i := pow_le_pow_left₀ (by norm_num) exp_four_ge i
  have key : (2 : ℝ) ^ i / 32 = (32 : ℝ) ^ i * (w i / 2) := by
    unfold w
    rw [show (32 : ℝ) ^ i * ((1 / 16) ^ (i + 1) / 2) = (32 * (1 / 16)) ^ i / 32 by
      rw [mul_pow]; ring]
    norm_num
  rw [key]
  exact mul_le_mul_of_nonneg_right hp (by have := w_pos i; positivity)

lemma volume_S : volume S = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (32 * (r : ℝ)) (by norm_num : (1 : ℝ) < 2)
  refine le_trans ?_ (volume_S_ge n)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma measurableSet_S : MeasurableSet S := by
  have e : S = Real.log ⁻¹' U ∩ Set.Ioi 0 := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨by simpa [Real.log_exp] using hu, Real.exp_pos u⟩
    · rintro ⟨hu, hx⟩
      exact ⟨Real.log x, hu, Real.exp_log hx⟩
  rw [e]
  exact (Real.measurable_log measurableSet_U).inter measurableSet_Ioi

lemma S_pos : S ⊆ Set.Ioi 0 := by
  rintro _ ⟨u, -, rfl⟩
  exact Real.exp_pos u

/-- The core: no `e^u = n e^v` with `n ≥ 2`, `u, v ∈ U`. -/
lemma no_ratio {u v : ℝ} (hu : u ∈ U) (hv : v ∈ U) {n : ℕ} (hn : 2 ≤ n)
    (huv : u - v = Real.log n) : False := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hu
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
  obtain ⟨hu1, hu2⟩ := comb_sub j hj.1
  obtain ⟨hv1, hv2⟩ := comb_sub i hi.1
  have hlog2 : (1 / 2 : ℝ) < Real.log n := by
    have h2 : Real.log 2 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have := Real.log_two_gt_d9
    linarith
  have hij : i < j := by
    by_contra h
    have : (j : ℝ) ≤ i := by exact_mod_cast not_lt.mp h
    linarith
  have hnN : n ≤ Nb j := by
    have hv0 : (0 : ℝ) ≤ v := by have : (0 : ℝ) ≤ i := by positivity
                                 linarith
    have hn0 : (0 : ℝ) < n := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                 linarith
    have h1 : (n : ℝ) = Real.exp (u - v) := by rw [huv, Real.exp_log hn0]
    have h2 : Real.exp (u - v) ≤ Real.exp ((4 * j + 1 : ℕ) : ℝ) := by
      apply Real.exp_le_exp.mpr; push_cast; linarith
    have h3 : Real.exp ((4 * j + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (4 * j + 1) := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le
        (by have := Real.exp_one_lt_d9; linarith) _
    have : (n : ℝ) ≤ ((Nb j : ℕ) : ℝ) := by unfold Nb; push_cast; linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Q_rec j hnN
  have hc := hj.1
  simp only [comb, Set.mem_iUnion, Finset.mem_range] at hc
  obtain ⟨r, _, hr⟩ := hc
  have hph := tooth_phase hr
  apply hi.2
  refine Set.mem_iUnion.2 ⟨j - i - 1, ?_⟩
  have hidx : i + 1 + (j - i - 1) = j := by omega
  rw [hidx]
  refine Set.mem_iUnion.2 ⟨(((Q j * (4 * j) + r : ℕ) : ℤ)) - m, ?_⟩
  simp only [Set.mem_ofPred_eq]
  have hv' : v = u - Real.log n := by linarith
  have e : (Q j : ℝ) * v - 1 / 2 - ((((Q j * (4 * j) + r : ℕ) : ℤ) - m : ℤ) : ℝ) =
      ((Q j : ℝ) * u - 1 / 2 - (((Q j * (4 * j) + r : ℕ) : ℤ) : ℝ)) -
        ((Q j : ℝ) * Real.log n - m) := by
    rw [hv']; push_cast; ring
  rw [e]
  calc _ ≤ |(Q j : ℝ) * u - 1 / 2 - (((Q j * (4 * j) + r : ℕ) : ℤ) : ℝ)| +
        |(Q j : ℝ) * Real.log n - m| := abs_sub _ _
    _ < w j + w j := add_lt_add hph hm
    _ = 2 * w j := by ring

lemma integerRatioFree_S : Erdos1195.IntegerRatioFree S := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne z hz
  rw [← Real.exp_sub] at hz
  have hzpos : (0 : ℝ) < z := hz ▸ Real.exp_pos _
  have hz0 : 0 < z := by exact_mod_cast hzpos
  have hz1 : z ≠ 1 := by
    rintro rfl
    apply hne
    have : u - v = 0 := by
      have := congrArg Real.log hz
      simpa [Real.log_exp] using this
    rw [show u = v by linarith]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩
  have hn : 2 ≤ n := by omega
  refine no_ratio hu hv hn ?_
  have := congrArg Real.log hz
  simpa [Real.log_exp] using this

theorem exists_set :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Ioi 0 ∧ volume S = ⊤ ∧
      Erdos1195.IntegerRatioFree S :=
  ⟨S, measurableSet_S, S_pos, volume_S, integerRatioFree_S⟩

end Erdos1195Haight

namespace Erdos1195

/--
Schmidt [Sc69] asked whether such a set exists. Haight [Ha70] constructed a measurable set
$E\subset(0,\infty)$ of infinite Lebesgue measure such that $x_1/x_2$ is never an integer for
distinct $x_1,x_2\in E$, and Szemerédi [Sz71] independently constructed such a set.
-/
theorem erdos_1195.variants.exists_set :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Ioi 0 ∧ volume S = ⊤ ∧ IntegerRatioFree S := by
  exact Erdos1195Haight.exists_set

end Erdos1195
