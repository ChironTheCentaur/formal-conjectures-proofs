module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 267: the sum of reciprocal Fibonacci numbers is irrational

Standalone proof of `Erdos267.erdos_267.variants.fibonacci_inverse_sum` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/267.lean` @ `5df6107b116f`);
the docstring and signature are copied verbatim (the `category`/`AMS` attributes are dropped, as
in the sibling modules).

The theorem is due to André-Jeannin (1989). The route here is our own Padé-type write-up; André-Jeannin's
paper was not consulted (it was not reachable from our build environment).

* With `φ` the golden ratio, `ψ` its conjugate, `z = -ψ = 1/φ` and `q = -ψ²`,
  `1/F_k = √5 z^k / (1 - q^k)`, so `∑ 1/F_k = √5 σ` with `σ = ∑_m z q^m / (1 - z q^m)`
  (`fib_sum_eq`).
* The sums `XS p j = ∑_k q^{kp} g(k + j)` satisfy two shift relations, which give a closed form
  in `σ` (`XS_closed`). A linear form `R_n = ∑_{p,j} w_p c_j XS p j` with weights from
  `∏ (x - q^i)` and `∏ (1 - Q^{i+1} y)` is then `A σ + B` with `A, B ∈ ℚ(√5)`
  (`main_identity`), and the multiplier `M = √5 · ∏_{n/2 < s ≤ n} F_s · ∏_l (1 - z q^l)` makes all
  coefficients lie in `ℤ[φ]`, modelled as the subring `G ⊆ ℝ × ℝ` of (value, conjugate) pairs.
* `R_n ≠ 0` and `|R_n|` is tiny (`Rn_bounds`, dominant term of a double series), while the
  conjugates grow only like `256^N φ^{O(N²)}` with a smaller exponent (`product_bound`).
* If `σ√5 = a/b`, the element `γ = M(aA) + (b√5)B ∈ G` has `|γ γ'| < 1` and `γ ≠ 0`, against
  the norm being a nonzero integer (`G_fst_eq_zero`).

*References:*
- [erdosproblems.com/267](https://www.erdosproblems.com/267)
- André-Jeannin, Richard, *Irrationalité de la somme des inverses de certaines suites
  récurrentes*, C. R. Acad. Sci. Paris Sér. I Math. 308 (1989).
-/

set_option autoImplicit false

open Real Finset
open scoped goldenRatio

namespace Erdos267FibInv

/-- `ℤ[φ]` embedded in `ℝ × ℝ` as pairs (value, Galois conjugate). -/
def G : Subring (ℝ × ℝ) where
  carrier := {x | ∃ u v : ℤ, x = ((u : ℝ) + v * φ, (u : ℝ) + v * ψ)}
  mul_mem' := by
    rintro _ _ ⟨u, v, rfl⟩ ⟨u', v', rfl⟩
    refine ⟨u * u' + v * v', u * v' + u' * v + v * v', ?_⟩
    have h1 := goldenRatio_sq
    have h2 := goldenConj_sq
    ext
    · simp only [Prod.fst_mul, Int.cast_add, Int.cast_mul]
      linear_combination ((v : ℝ) * v') * h1
    · simp only [Prod.snd_mul, Int.cast_add, Int.cast_mul]
      linear_combination ((v : ℝ) * v') * h2
  one_mem' := ⟨1, 0, by ext <;> simp only [Prod.fst_one, Prod.snd_one, Int.cast_one, Int.cast_zero] <;> ring⟩
  add_mem' := by
    rintro _ _ ⟨u, v, rfl⟩ ⟨u', v', rfl⟩
    exact ⟨u + u', v + v', by ext <;> simp only [Prod.fst_add, Prod.snd_add, Int.cast_add] <;> ring⟩
  zero_mem' := ⟨0, 0, by ext <;> simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero] <;> ring⟩
  neg_mem' := by
    rintro _ ⟨u, v, rfl⟩
    exact ⟨-u, -v, by ext <;> simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg] <;> ring⟩

lemma phi_mem : ((φ, ψ) : ℝ × ℝ) ∈ G :=
  ⟨0, 1, by ext <;> simp only [Int.cast_zero, Int.cast_one] <;> ring⟩

lemma intCast_mem (a : ℤ) : ((a : ℝ), (a : ℝ)) ∈ G :=
  ⟨a, 0, by ext <;> simp only [Int.cast_zero] <;> ring⟩

/-- The norm argument: an element of `ℤ[φ]` whose value times conjugate is `< 1` in absolute
value has value `0`. -/
lemma G_fst_eq_zero {x : ℝ × ℝ} (hx : x ∈ G) (h : |x.1 * x.2| < 1) : x.1 = 0 := by
  obtain ⟨u, v, rfl⟩ := hx
  simp only at h ⊢
  have key : ((u : ℝ) + v * φ) * (u + v * ψ) = ((u * u + u * v - v * v : ℤ) : ℝ) := by
    have h1 := goldenRatio_add_goldenConj
    have h2 := goldenRatio_mul_goldenConj
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub]
    linear_combination ((u : ℝ) * v) * h1 + ((v : ℝ) ^ 2) * h2
  have h0 : u * u + u * v - v * v = 0 := by
    rw [key] at h
    have : |u * u + u * v - v * v| < 1 := by exact_mod_cast h
    rw [abs_lt] at this
    omega
  rw [h0, Int.cast_zero, mul_eq_zero] at key
  rcases key with hk | hk
  · exact hk
  · by_cases hv : v = 0
    · subst hv
      simp only [Int.cast_zero, zero_mul, add_zero] at hk ⊢
      exact hk
    · exfalso
      have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
      have hψ : ψ = -(u : ℝ) / v := by
        rw [eq_div_iff hv']
        linear_combination hk
      exact goldenConj_irrational.ne_rat (-u / v) (by rw [hψ]; push_cast; ring)


/-! ### Constants -/

/-- `z = 1/φ = -ψ`. -/
noncomputable def z : ℝ := -ψ
/-- `q = ψ/φ = -ψ²`. -/
noncomputable def q : ℝ := -ψ ^ 2
/-- `ρ = |q| = ψ²`. -/
noncomputable def ρ : ℝ := ψ ^ 2

lemma z_pos : 0 < z := by unfold z; linarith [goldenConj_neg]
lemma z_lt_one : z < 1 := by unfold z; linarith [neg_one_lt_goldenConj]
lemma z_ne_zero : z ≠ 0 := z_pos.ne'
lemma rho_eq : ρ = z ^ 2 := by unfold ρ z; ring
lemma rho_pos : 0 < ρ := by rw [rho_eq]; exact pow_pos z_pos 2
lemma rho_lt_one : ρ < 1 := by
  rw [rho_eq]; nlinarith [z_pos, z_lt_one]
lemma abs_q : |q| = ρ := by unfold q ρ; rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
lemma abs_q_pow (m : ℕ) : |q ^ m| = ρ ^ m := by rw [abs_pow, abs_q]
lemma one_sub_z : 1 - z = ρ := by unfold z ρ; linarith [goldenConj_sq]
lemma phi_mul_z : φ * z = 1 := by unfold z; linarith [goldenRatio_mul_goldenConj]
lemma z_mul_psi : z * ψ = q := by unfold z q; ring
lemma q_ne_zero : q ≠ 0 := by
  intro h; have := abs_q; rw [h, abs_zero] at this; exact rho_pos.ne this

lemma one_sub_ge {y c : ℝ} (hy : |y| ≤ c) : 1 - c ≤ |1 - y| := by
  have := abs_sub_abs_le_abs_sub 1 y
  rw [abs_one] at this; linarith

lemma abs_zq_pow_le (m : ℕ) : |z * q ^ m| ≤ z * ρ ^ m := by
  rw [abs_mul, abs_of_pos z_pos, abs_q_pow]

lemma zq_pow_le_z (m : ℕ) : |z * q ^ m| ≤ z := by
  refine (abs_zq_pow_le m).trans ?_
  have := pow_le_one₀ rho_pos.le rho_lt_one.le (n := m)
  nlinarith [z_pos]

lemma one_sub_zq_ne (m : ℕ) : 1 - z * q ^ m ≠ 0 := by
  intro h
  have := one_sub_ge (zq_pow_le_z m)
  rw [h, abs_zero, one_sub_z] at this
  exact rho_pos.not_ge this

/-- The terms of `σ`. -/
noncomputable def g (m : ℕ) : ℝ := z * q ^ m / (1 - z * q ^ m)

/-- `σ = Σ 1/F_n / √5`, written as a Lambert series in `m`. -/
noncomputable def σ : ℝ := ∑' m, g m

lemma abs_g_le (m : ℕ) : |g m| ≤ (z / ρ) * ρ ^ m := by
  unfold g
  rw [abs_div]
  have h1 := one_sub_ge (zq_pow_le_z m)
  rw [one_sub_z] at h1
  rw [div_le_iff₀ (rho_pos.trans_le h1)]
  have h2 := abs_zq_pow_le m
  calc |z * q ^ m| ≤ z * ρ ^ m := h2
    _ = (z / ρ * ρ ^ m) * ρ := by field_simp [rho_pos.ne']
    _ ≤ (z / ρ * ρ ^ m) * |1 - z * q ^ m| := by
        exact mul_le_mul_of_nonneg_left h1
          (mul_nonneg (div_nonneg z_pos.le rho_pos.le) (pow_nonneg rho_pos.le m))

lemma summable_g_shift (p j : ℕ) : Summable fun k : ℕ => q ^ (k * p) * g (k + j) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one rho_pos.le rho_lt_one).mul_left (z / ρ * ρ ^ j)) ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_q_pow]
  have h1 := abs_g_le (k + j)
  have h2 : ρ ^ (k * p) ≤ 1 := pow_le_one₀ rho_pos.le rho_lt_one.le
  have h0 : 0 ≤ |g (k + j)| := abs_nonneg _
  calc ρ ^ (k * p) * |g (k + j)| ≤ 1 * |g (k + j)| := by gcongr
    _ ≤ z / ρ * ρ ^ (k + j) := by rw [one_mul]; exact h1
    _ = z / ρ * ρ ^ j * ρ ^ k := by ring

lemma summable_g : Summable g := by
  simpa using summable_g_shift 0 0

/-- `1/F_k = √5 · z^k/(1 - q^k)`, also for `k = 0` (both sides are `0`). -/
lemma one_div_fib (k : ℕ) : 1 / (Nat.fib k : ℝ) = √5 * (z ^ k / (1 - q ^ k)) := by
  have hz : z ^ k ≠ 0 := pow_ne_zero _ z_ne_zero
  have h : 1 - q ^ k = z ^ k * (φ ^ k - ψ ^ k) := by
    rw [mul_sub, ← mul_pow, ← mul_pow, mul_comm z φ, phi_mul_z, z_mul_psi, one_pow]
  rw [h, coe_fib_eq, div_mul_cancel_left₀ hz, one_div_div, div_eq_mul_inv]

lemma geom_shift {y : ℝ} (hy : |y| < 1) : ∑' r : ℕ, y ^ (r + 1) = y / (1 - y) := by
  have : (fun r : ℕ => y ^ (r + 1)) = fun r => y * y ^ r := by
    funext r; ring
  rw [this, tsum_mul_left, tsum_geometric_of_abs_lt_one hy, div_eq_mul_inv]

lemma fib_sum_eq : ∑' k, 1 / (Nat.fib k : ℝ) = √5 * σ := by
  simp_rw [one_div_fib]
  rw [tsum_mul_left]
  congr 1
  -- the double family `(k, m) ↦ (z q^m)^(k+1)`
  have hsum : Summable (Function.uncurry fun (k m : ℕ) => (z * q ^ m) ^ (k + 1)) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one z_pos.le z_lt_one).mul_of_nonneg
      (summable_geometric_of_lt_one rho_pos.le rho_lt_one) (fun _ => by have := z_pos; positivity)
      (fun _ => by have := rho_pos; positivity)) ?_
    rintro ⟨k, m⟩
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_pow]
    have h1 := abs_zq_pow_le m
    have hz := z_pos; have hr := rho_pos
    calc |z * q ^ m| ^ (k + 1) ≤ (z * ρ ^ m) ^ (k + 1) := by gcongr
      _ = z ^ k * (z * ρ ^ m * (ρ ^ m) ^ k) := by ring
      _ ≤ z ^ k * ρ ^ m := by
          gcongr
          have h3 : (ρ ^ m) ^ k ≤ 1 := pow_le_one₀ (pow_nonneg hr.le m)
            (pow_le_one₀ rho_pos.le rho_lt_one.le)
          have h4 : 0 ≤ (ρ ^ m) ^ k := pow_nonneg (pow_nonneg hr.le m) k
          have h5 : z * (ρ ^ m) ^ k ≤ 1 := by nlinarith [z_lt_one]
          calc z * ρ ^ m * (ρ ^ m) ^ k = ρ ^ m * (z * (ρ ^ m) ^ k) := by ring
            _ ≤ ρ ^ m * 1 := mul_le_mul_of_nonneg_left h5 (pow_nonneg hr.le m)
            _ = ρ ^ m := mul_one _
  have hrow : ∀ m : ℕ, ∑' k : ℕ, (z * q ^ m) ^ (k + 1) = g m := fun m =>
    geom_shift ((zq_pow_le_z m).trans_lt z_lt_one)
  have hcol : ∀ k : ℕ, ∑' m : ℕ, (z * q ^ m) ^ (k + 1) = z ^ (k + 1) / (1 - q ^ (k + 1)) := by
    intro k
    have : (fun m : ℕ => (z * q ^ m) ^ (k + 1)) = fun m => z ^ (k + 1) * (q ^ (k + 1)) ^ m := by
      funext m; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m]
    rw [this, tsum_mul_left, tsum_geometric_of_abs_lt_one, div_eq_mul_inv]
    rw [abs_q_pow]; exact pow_lt_one₀ rho_pos.le rho_lt_one (by omega)
  have hshift : Summable fun k : ℕ => z ^ k / (1 - q ^ k) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one z_pos.le z_lt_one).mul_left (1 / ρ)) ?_
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, sub_self, div_zero, norm_zero, mul_one]
      have := rho_pos; positivity
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos z_pos k)]
      have h1 : |q ^ k| ≤ z := by
        rw [abs_q_pow, rho_eq, ← pow_mul]
        calc z ^ (2 * k) ≤ z ^ 1 := pow_le_pow_of_le_one z_pos.le z_lt_one.le (by omega)
          _ = z := pow_one z
      have h2 := one_sub_ge h1
      rw [one_sub_z] at h2
      rw [div_le_iff₀ (rho_pos.trans_le h2)]
      have := pow_pos z_pos k
      calc z ^ k = 1 / ρ * z ^ k * ρ := by field_simp [rho_pos.ne']
        _ ≤ 1 / ρ * z ^ k * |1 - q ^ k| :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (div_nonneg zero_le_one rho_pos.le) this.le)
  rw [hshift.tsum_eq_zero_add]
  rw [pow_zero, pow_zero, sub_self, div_zero, zero_add]
  rw [show σ = ∑' m, g m from rfl]
  simp_rw [← hcol, ← hrow]
  exact (hsum.tsum_comm).symm

/-! ### The sums `XS p j` and their closed form -/

/-- `XS p j = Σ_k q^{kp} g(k+j)`. -/
noncomputable def XS (p j : ℕ) : ℝ := ∑' k : ℕ, q ^ (k * p) * g (k + j)

lemma X_zero_zero : XS 0 0 = σ := by simp [XS, σ]

lemma X_shift_j (p j : ℕ) : XS p j = g j + q ^ p * XS p (j + 1) := by
  unfold XS
  rw [(summable_g_shift p j).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [zero_mul, pow_zero, one_mul, zero_add]
  congr 1
  refine tsum_congr fun k => ?_
  rw [add_mul, one_mul, pow_add, show k + 1 + j = k + (j + 1) by omega]
  ring

lemma g_eq (m : ℕ) : g m = z * q ^ m + z * q ^ m * g m := by
  unfold g
  have h := one_sub_zq_ne m
  field_simp
  ring

lemma abs_q_pow_succ_lt (p : ℕ) : |q ^ (p + 1)| < 1 := by
  rw [abs_q_pow]; exact pow_lt_one₀ rho_pos.le rho_lt_one (by omega)

lemma X_shift_p (p j : ℕ) :
    XS p j = z * q ^ j / (1 - q ^ (p + 1)) + z * q ^ j * XS (p + 1) j := by
  unfold XS
  have hterm : ∀ k : ℕ, q ^ (k * p) * g (k + j) =
      z * q ^ j * (q ^ (p + 1)) ^ k + z * q ^ j * (q ^ (k * (p + 1)) * g (k + j)) := by
    intro k
    have hg := g_eq (k + j)
    rw [pow_add] at hg
    rw [← pow_mul, show (p + 1) * k = k * p + k by ring, show k * (p + 1) = k * p + k by ring,
      pow_add]
    linear_combination q ^ (k * p) * hg
  simp_rw [hterm]
  rw [Summable.tsum_add, tsum_mul_left, tsum_mul_left, tsum_geometric_of_abs_lt_one
    (abs_q_pow_succ_lt p), div_eq_mul_inv]
  · exact (summable_geometric_of_abs_lt_one (abs_q_pow_succ_lt p)).mul_left _
  · exact (summable_g_shift (p + 1) j).mul_left _

/-- `Q = q⁻¹ = -φ²`. -/
noncomputable def Qi : ℝ := -φ ^ 2

lemma q_mul_Qi : q * Qi = 1 := by
  unfold q Qi
  have := goldenRatio_mul_goldenConj
  linear_combination (φ * ψ - 1) * this

/-- `Φ j = (z q^j)⁻¹ = φ Q^j`. -/
noncomputable def Φr (j : ℕ) : ℝ := φ * Qi ^ j

lemma zq_mul_Φr (j : ℕ) : z * q ^ j * Φr j = 1 := by
  unfold Φr
  calc z * q ^ j * (φ * Qi ^ j) = (φ * z) * (q * Qi) ^ j := by ring
    _ = 1 := by rw [phi_mul_z, q_mul_Qi, one_pow, one_mul]

/-- Partial sums of `σ`. -/
noncomputable def Gs (j : ℕ) : ℝ := ∑ m ∈ range j, g m

lemma X_zero (j : ℕ) : XS 0 j = σ - Gs j := by
  induction j with
  | zero => simp [X_zero_zero, Gs]
  | succ j ih =>
    have h := X_shift_j 0 j
    rw [pow_zero, one_mul] at h
    rw [Gs, sum_range_succ, ← Gs]
    linarith

lemma XS_closed (p j : ℕ) : XS p j =
    Φr j ^ p * (σ - Gs j) - ∑ s ∈ range p, Φr j ^ (p - 1 - s) / (1 - q ^ (s + 1)) := by
  induction p with
  | zero => simp [X_zero]
  | succ p ih =>
    have h := X_shift_p p j
    have hΦ := zq_mul_Φr j
    have hstep : XS (p + 1) j = Φr j * XS p j - 1 / (1 - q ^ (p + 1)) := by
      have : XS (p + 1) j = Φr j * (z * q ^ j * XS (p + 1) j) := by
        rw [← mul_assoc, mul_comm (Φr j), hΦ, one_mul]
      rw [this, h]
      field_simp
      ring_nf
      rw [show Φr j * z * q ^ j = 1 by linear_combination hΦ]
      ring
    rw [hstep, ih, sum_range_succ, show p + 1 - 1 - p = 0 by omega, pow_zero, mul_sub, mul_sum]
    have : ∀ s ∈ range p, Φr j * (Φr j ^ (p - 1 - s) / (1 - q ^ (s + 1))) =
        Φr j ^ (p + 1 - 1 - s) / (1 - q ^ (s + 1)) := by
      intro s hs
      rw [mem_range] at hs
      rw [show p + 1 - 1 - s = (p - 1 - s) + 1 by omega, pow_succ]
      ring
    rw [sum_congr rfl this, pow_succ]
    ring

/-! ### Pairs (value, conjugate) in `ℤ[φ]` -/

/-- `(φ, ψ)`. -/
noncomputable def ΦP : ℝ × ℝ := (φ, ψ)
/-- `(z, z')`. -/
noncomputable def zP : ℝ × ℝ := ΦP - 1
/-- `(q, q')`. -/
noncomputable def qP : ℝ × ℝ := ΦP - 2
/-- `(Q, Q') = (q⁻¹, q'⁻¹)`. -/
noncomputable def QP : ℝ × ℝ := -1 - ΦP
/-- `(√5, -√5)`. -/
noncomputable def s5P : ℝ × ℝ := 2 * ΦP - 1

lemma two_mem : (2 : ℝ × ℝ) ∈ G := by
  rw [show (2 : ℝ × ℝ) = 1 + 1 by norm_num]; exact add_mem (one_mem _) (one_mem _)
lemma ΦP_mem : ΦP ∈ G := phi_mem
lemma zP_mem : zP ∈ G := sub_mem ΦP_mem (one_mem _)
lemma qP_mem : qP ∈ G := sub_mem ΦP_mem two_mem
lemma QP_mem : QP ∈ G := sub_mem (neg_mem (one_mem _)) ΦP_mem
lemma s5P_mem : s5P ∈ G := sub_mem (mul_mem two_mem ΦP_mem) (one_mem _)
lemma natCast_mem' (a : ℕ) : (a : ℝ × ℝ) ∈ G := natCast_mem G a

@[simp] lemma ΦP_fst : ΦP.1 = φ := rfl
@[simp] lemma ΦP_snd : ΦP.2 = ψ := rfl
@[simp] lemma zP_fst : zP.1 = z := by
  unfold zP z; rw [Prod.fst_sub, Prod.fst_one, ΦP_fst]; linarith [goldenRatio_add_goldenConj]
@[simp] lemma zP_snd : zP.2 = -φ := by
  unfold zP; rw [Prod.snd_sub, Prod.snd_one, ΦP_snd]; linarith [goldenRatio_add_goldenConj]
@[simp] lemma qP_fst : qP.1 = q := by
  unfold qP q; rw [Prod.fst_sub, Prod.fst_ofNat, ΦP_fst]
  linarith [goldenRatio_add_goldenConj, goldenConj_sq]
@[simp] lemma qP_snd : qP.2 = Qi := by
  unfold qP Qi; rw [Prod.snd_sub, Prod.snd_ofNat, ΦP_snd]
  linarith [goldenRatio_add_goldenConj, goldenRatio_sq]
@[simp] lemma QP_fst : QP.1 = Qi := by
  unfold QP Qi; rw [Prod.fst_sub, Prod.fst_neg, Prod.fst_one, ΦP_fst]
  linarith [goldenRatio_sq]
@[simp] lemma QP_snd : QP.2 = q := by
  unfold QP q; rw [Prod.snd_sub, Prod.snd_neg, Prod.snd_one, ΦP_snd]
  linarith [goldenConj_sq]
@[simp] lemma s5P_fst : s5P.1 = √5 := by
  unfold s5P; rw [Prod.fst_sub, Prod.fst_mul, Prod.fst_ofNat, Prod.fst_one, ΦP_fst]
  unfold goldenRatio; ring
@[simp] lemma s5P_snd : s5P.2 = -√5 := by
  unfold s5P; rw [Prod.snd_sub, Prod.snd_mul, Prod.snd_ofNat, Prod.snd_one, ΦP_snd]
  unfold goldenConj; ring

/-! ### Products of linear polynomials -/

open Polynomial

/-- The linear polynomial `a X + b`. -/
noncomputable def linF (a b : ℝ × ℝ) : (ℝ × ℝ)[X] := C a * X + C b

lemma natDegree_prodLin (a b : ℕ → ℝ × ℝ) (n : ℕ) :
    (∏ i ∈ range n, linF (a i) (b i)).natDegree ≤ n := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ range n, (linF (a i) (b i)).natDegree ≤ ∑ _i ∈ range n, 1 :=
        sum_le_sum fun i _ => natDegree_linear_le
    _ = n := by simp

lemma coeff_prodLin_mem (a b : ℕ → ℝ × ℝ) (ha : ∀ i, a i ∈ G) (hb : ∀ i, b i ∈ G) (n p : ℕ) :
    (∏ i ∈ range n, linF (a i) (b i)).coeff p ∈ G := by
  revert p
  refine prod_induction _ (fun P : (ℝ × ℝ)[X] => ∀ p, P.coeff p ∈ G) ?_ ?_ ?_
  · intro P Q hP hQ p
    rw [coeff_mul]
    exact sum_mem fun x _ => mul_mem (hP _) (hQ _)
  · intro p
    rw [coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · intro i _ p
    unfold linF
    rw [coeff_add, coeff_C_mul_X, coeff_C]
    split_ifs
    · exact add_mem (ha i) (hb i)
    · exact add_mem (ha i) (zero_mem _)
    · exact add_mem (zero_mem _) (hb i)
    · exact add_mem (zero_mem _) (zero_mem _)

lemma sum_coeff_prodLin (a b : ℕ → ℝ × ℝ) (n : ℕ) (x : ℝ × ℝ) :
    ∑ p ∈ range (n + 1), (∏ i ∈ range n, linF (a i) (b i)).coeff p * x ^ p =
      ∏ i ∈ range n, (a i * x + b i) := by
  rw [← eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_prodLin a b n)), eval_prod]
  refine prod_congr rfl fun i _ => ?_
  simp [linF]

lemma sum_coeff_prodLin_fst (a b : ℕ → ℝ × ℝ) (n : ℕ) (x : ℝ) :
    ∑ p ∈ range (n + 1), ((∏ i ∈ range n, linF (a i) (b i)).coeff p).1 * x ^ p =
      ∏ i ∈ range n, ((a i).1 * x + (b i).1) := by
  have h := congrArg Prod.fst (sum_coeff_prodLin a b n (x, 0))
  simpa [Prod.fst_sum, Prod.fst_prod] using h

lemma sum_coeff_prodLin_snd (a b : ℕ → ℝ × ℝ) (n : ℕ) (x : ℝ) :
    ∑ p ∈ range (n + 1), ((∏ i ∈ range n, linF (a i) (b i)).coeff p).2 * x ^ p =
      ∏ i ∈ range n, ((a i).2 * x + (b i).2) := by
  have h := congrArg Prod.snd (sum_coeff_prodLin a b n (0, x))
  simpa [Prod.snd_sum, Prod.snd_prod] using h

lemma l1_coeff_prodLin (a b : ℕ → ℝ × ℝ) (n : ℕ) :
    ∑ p ∈ range (n + 1), |((∏ i ∈ range n, linF (a i) (b i)).coeff p).2| ≤
      ∏ i ∈ range n, (|(a i).2| + |(b i).2|) := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ']
    set P := ∏ i ∈ range n, linF (a i) (b i) with hP
    have hdeg : P.coeff (n + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (natDegree_prodLin a b n))
    have hc : ∀ p, ((P * linF (a n) (b n)).coeff p).2 =
        (if p = 0 then 0 else (P.coeff (p - 1)).2 * (a n).2) + (P.coeff p).2 * (b n).2 := by
      intro p
      unfold linF
      rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
      rcases p with _ | p
      · simp only [coeff_mul_X_zero, ↓reduceIte, Prod.snd_add, Prod.snd_mul, Prod.snd_zero]
      · simp only [coeff_mul_X, coeff_mul_C, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          Prod.snd_add, Prod.snd_mul]
    simp_rw [hc]
    simp only [↓reduceIte, zero_add, Nat.add_sub_cancel, Nat.add_one_ne_zero]
    set S := ∑ p ∈ range (n + 1), |(P.coeff p).2|
    have hS' : ∑ p ∈ range (n + 1), |(P.coeff (p + 1)).2| + |(P.coeff 0).2| = S := by
      rw [← sum_range_succ' (fun p => |(P.coeff p).2|) (n + 1), sum_range_succ, hdeg]
      simp [S]
    have h1 : ∑ p ∈ range (n + 1), |(P.coeff p).2 * (a n).2 + (P.coeff (p + 1)).2 * (b n).2| ≤
        ∑ p ∈ range (n + 1), (|(P.coeff p).2| * |(a n).2| + |(P.coeff (p + 1)).2| * |(b n).2|) := by
      refine sum_le_sum fun p _ => ?_
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    rw [sum_add_distrib, ← sum_mul, ← sum_mul] at h1
    have hab : 0 ≤ |(a n).2| + |(b n).2| := by positivity
    calc _ ≤ S * |(a n).2| + (∑ p ∈ range (n + 1), |(P.coeff (p + 1)).2|) * |(b n).2| +
          |(P.coeff 0).2 * (b n).2| := by linarith
      _ = S * (|(a n).2| + |(b n).2|) := by rw [abs_mul, ← hS']; ring
      _ ≤ (∏ i ∈ range n, (|(a i).2| + |(b i).2|)) * (|(a n).2| + |(b n).2|) :=
          mul_le_mul_of_nonneg_right ih hab

/-! ### The linear forms -/

/-- `W(x) = Π_{i<n} (x - q^i)`. -/
noncomputable def Wpol (n : ℕ) : (ℝ × ℝ)[X] := ∏ i ∈ range n, linF 1 (-(qP ^ i))
/-- `C(y) = Π_{i<n} (1 - Q^{i+1} y)`. -/
noncomputable def Cpol (n : ℕ) : (ℝ × ℝ)[X] := ∏ i ∈ range n, linF (-(QP ^ (i + 1))) 1

/-- Coefficients of `W`. -/
noncomputable def wc (n p : ℕ) : ℝ × ℝ := (Wpol n).coeff p
/-- Coefficients of `C`. -/
noncomputable def cc (n j : ℕ) : ℝ × ℝ := (Cpol n).coeff j

lemma wc_mem (n p : ℕ) : wc n p ∈ G :=
  coeff_prodLin_mem _ _ (fun _ => one_mem _) (fun i => neg_mem (pow_mem qP_mem i)) n p
lemma cc_mem (n j : ℕ) : cc n j ∈ G :=
  coeff_prodLin_mem _ _ (fun i => neg_mem (pow_mem QP_mem (i + 1))) (fun _ => one_mem _) n j

/-- The linear form `R_n = Σ_{p,j} w_p c_j X(p,j)`. -/
noncomputable def Rn (n : ℕ) : ℝ :=
  ∑ p ∈ range (n + 1), ∑ j ∈ range (n + 1), (wc n p).1 * (cc n j).1 * XS p j

/-- `(Φ_j, Φ_j')`, `Φ_j = (z q^j)⁻¹`. -/
noncomputable def ΦjP (j : ℕ) : ℝ × ℝ := ΦP * QP ^ j

lemma ΦjP_fst (j : ℕ) : (ΦjP j).1 = Φr j := by simp [ΦjP, Φr, Prod.pow_fst]

/-- `E = Π_{l<n} (1 - z q^l)`, as a pair. -/
noncomputable def EP (n : ℕ) : ℝ × ℝ := ∏ l ∈ range n, (1 - zP * qP ^ l)

/-- `P_n = Π_{n/2 < s ≤ n} F_s`. -/
def Pn (n : ℕ) : ℕ := ∏ s ∈ Ioc (n / 2) n, Nat.fib s

/-- `D = √5 · P_n`, as a pair. -/
noncomputable def DP (n : ℕ) : ℝ × ℝ := s5P * (Pn n : ℝ × ℝ)

/-- `D/(1 - q^s) = (P_n / F_s) φ^s`, as a pair. -/
noncomputable def DqP (n s : ℕ) : ℝ × ℝ := ((Pn n / Nat.fib s : ℕ) : ℝ × ℝ) * ΦP ^ s

/-- `-D E G_j`, as a pair. -/
noncomputable def B0P (n j : ℕ) : ℝ × ℝ :=
  -(DP n * ∑ m ∈ range j, zP * qP ^ m * ∏ l ∈ (range n).erase m, (1 - zP * qP ^ l))

/-- `D E β(p, j)`, as a pair. -/
noncomputable def BpP (n p j : ℕ) : ℝ × ℝ :=
  ΦjP j ^ p * B0P n j - ∑ s ∈ range p, ΦjP j ^ (p - 1 - s) * (EP n * DqP n (s + 1))

/-- The coefficient of `σ`. -/
noncomputable def AP (n : ℕ) : ℝ × ℝ :=
  ∑ p ∈ range (n + 1), ∑ j ∈ range (n + 1), wc n p * cc n j * ΦjP j ^ p

/-- The constant term, times `D E`. -/
noncomputable def BP (n : ℕ) : ℝ × ℝ :=
  ∑ p ∈ range (n + 1), ∑ j ∈ range (n + 1), wc n p * cc n j * BpP n p j

/-- The multiplier `D E`. -/
noncomputable def MP (n : ℕ) : ℝ × ℝ := DP n * EP n

lemma exists_multiple (n : ℕ) : ∀ s, 1 ≤ s → s ≤ n → ∃ m ∈ Ioc (n / 2) n, s ∣ m := by
  intro s
  induction h : n - s using Nat.strong_induction_on generalizing s with
  | _ d ih =>
    intro hs hsn
    by_cases h2 : n / 2 < s
    · exact ⟨s, mem_Ioc.2 ⟨h2, hsn⟩, dvd_rfl⟩
    · obtain ⟨m, hm, hdvd⟩ := ih (n - 2 * s) (by omega) (2 * s) rfl (by omega) (by omega)
      exact ⟨m, hm, (Dvd.intro_left 2 rfl).trans hdvd⟩

lemma fib_dvd_Pn {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) : Nat.fib s ∣ Pn n := by
  obtain ⟨m, hm, hdvd⟩ := exists_multiple n s hs hsn
  exact (Nat.fib_dvd s m hdvd).trans (dvd_prod_of_mem _ hm)

lemma DP_fst (n : ℕ) : (DP n).1 = √5 * Pn n := by simp [DP]

lemma EP_fst (n : ℕ) : (EP n).1 = ∏ l ∈ range n, (1 - z * q ^ l) := by
  simp [EP, Prod.fst_prod, Prod.pow_fst]

lemma MP_fst (n : ℕ) : (MP n).1 = √5 * Pn n * ∏ l ∈ range n, (1 - z * q ^ l) := by
  rw [MP, Prod.fst_mul, DP_fst, EP_fst]

lemma phi_pow_mul_one_sub (s : ℕ) : φ ^ s * (1 - q ^ s) = √5 * Nat.fib s := by
  have h : φ * q = ψ := by
    unfold q; linear_combination (-ψ) * goldenRatio_mul_goldenConj
  rw [mul_sub, mul_one, ← mul_pow, h, coe_fib_eq]
  field_simp

lemma one_sub_q_pow_ne {s : ℕ} (hs : 1 ≤ s) : 1 - q ^ s ≠ 0 := by
  intro h
  have := abs_q_pow s
  rw [show q ^ s = 1 by linarith, abs_one] at this
  have : ρ ^ s < 1 := pow_lt_one₀ rho_pos.le rho_lt_one (by omega)
  linarith

lemma DqP_fst {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    (DqP n s).1 = √5 * Pn n / (1 - q ^ s) := by
  rw [eq_div_iff (one_sub_q_pow_ne hs)]
  simp only [DqP, Prod.fst_mul, Prod.fst_natCast, Prod.pow_fst, ΦP_fst]
  rw [mul_assoc, phi_pow_mul_one_sub]
  have h := Nat.div_mul_cancel (fib_dvd_Pn hs hsn)
  have h' : ((Pn n / Nat.fib s : ℕ) : ℝ) * (Nat.fib s : ℝ) = Pn n := by exact_mod_cast h
  linear_combination √5 * h'

lemma B0P_fst {n j : ℕ} (hj : j ≤ n) : (B0P n j).1 = -((MP n).1 * Gs j) := by
  rw [MP_fst, Gs, mul_sum]
  simp only [B0P, Prod.fst_neg, Prod.fst_mul, DP_fst, Prod.fst_sum, Prod.fst_prod, Prod.fst_sub,
    Prod.fst_one, zP_fst, Prod.pow_fst, qP_fst]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmn : m ∈ range n := mem_range.2 ((mem_range.1 hm).trans_le hj)
  rw [← mul_prod_erase _ _ hmn]
  have h := one_sub_zq_ne m
  unfold g
  field_simp

lemma key_pj {n p j : ℕ} (hp : p ≤ n) (hj : j ≤ n) :
    (MP n).1 * XS p j = (ΦjP j).1 ^ p * ((MP n).1 * σ) + (BpP n p j).1 := by
  rw [XS_closed, ΦjP_fst]
  simp only [BpP, Prod.fst_sub, Prod.fst_mul, Prod.pow_fst, ΦjP_fst, B0P_fst hj, Prod.fst_sum]
  rw [mul_sub, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  have : ∀ s ∈ range p, -((MP n).1 * (Φr j ^ (p - 1 - s) / (1 - q ^ (s + 1)))) =
      -(Φr j ^ (p - 1 - s) * ((EP n).1 * (DqP n (s + 1)).1)) := by
    intro s hs
    have hs' : s + 1 ≤ n := by have := mem_range.1 hs; omega
    rw [DqP_fst (by omega) hs', MP_fst, EP_fst]
    ring
  rw [sum_congr rfl this, sum_neg_distrib]
  ring

lemma main_identity (n : ℕ) :
    (MP n).1 * Rn n = (MP n).1 * (AP n).1 * σ + (BP n).1 := by
  unfold Rn
  simp only [AP, BP, Prod.fst_sum, Prod.fst_mul, Prod.pow_fst, mul_sum, sum_mul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hp' : p ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hp)
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have := key_pj hp' hj'
  rw [ΦjP_fst] at this ⊢
  linear_combination ((wc n p).1 * (cc n j).1) * this

/-! ### `R_n` as a double series, and its size -/

/-- `W(x) = Π_{i<n} (x - q^i)` over `ℝ`. -/
noncomputable def Wr (n : ℕ) (x : ℝ) : ℝ := ∏ i ∈ range n, (x - q ^ i)
/-- `C(y) = Π_{i<n} (1 - Q^{i+1} y)` over `ℝ`. -/
noncomputable def Cr (n : ℕ) (y : ℝ) : ℝ := ∏ i ∈ range n, (1 - Qi ^ (i + 1) * y)

lemma sum_wc (n : ℕ) (x : ℝ) : ∑ p ∈ range (n + 1), (wc n p).1 * x ^ p = Wr n x := by
  have h := sum_coeff_prodLin_fst (fun _ => (1 : ℝ × ℝ)) (fun i => -(qP ^ i)) n x
  simp only [Prod.fst_one, one_mul, Prod.fst_neg, Prod.pow_fst, qP_fst, ← sub_eq_add_neg] at h
  exact h

lemma sum_cc (n : ℕ) (y : ℝ) : ∑ j ∈ range (n + 1), (cc n j).1 * y ^ j = Cr n y := by
  have h := sum_coeff_prodLin_fst (fun i => -(QP ^ (i + 1))) (fun _ => (1 : ℝ × ℝ)) n y
  simp only [Prod.fst_one, Prod.fst_neg, Prod.pow_fst, QP_fst, neg_mul] at h
  unfold cc Cpol
  rw [h]
  exact prod_congr rfl fun i _ => by ring

/-- `V(k) = Σ_j c_j g(k + j)`. -/
noncomputable def V (n k : ℕ) : ℝ := ∑ j ∈ range (n + 1), (cc n j).1 * g (k + j)

lemma Rn_eq_tsum (n : ℕ) : Rn n = ∑' k, Wr n (q ^ k) * V n k := by
  have hterm : ∀ k, Wr n (q ^ k) * V n k =
      ∑ p ∈ range (n + 1), ∑ j ∈ range (n + 1), (wc n p).1 * (cc n j).1 * (q ^ (k * p) * g (k + j)) := by
    intro k
    rw [← sum_wc, V, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
    rw [← pow_mul]; ring
  simp_rw [hterm]
  unfold Rn XS
  rw [Summable.tsum_finsetSum]
  · refine sum_congr rfl fun p _ => ?_
    rw [Summable.tsum_finsetSum]
    · exact sum_congr rfl fun j _ => (tsum_mul_left).symm
    · exact fun j _ => (summable_g_shift p j).mul_left _
  · intro p _
    exact summable_sum fun j _ => (summable_g_shift p j).mul_left _

lemma abs_zq_lt_one (m : ℕ) : |z * q ^ m| < 1 := (zq_pow_le_z m).trans_lt z_lt_one

lemma summable_geom_succ {y : ℝ} (hy : |y| < 1) : Summable fun r : ℕ => y ^ (r + 1) := by
  have := (summable_geometric_of_abs_lt_one hy).mul_left y
  refine this.congr fun r => ?_
  ring

lemma V_eq (n k : ℕ) : V n k = ∑' r, (z * q ^ k) ^ (r + 1) * Cr n (q ^ (r + 1)) := by
  have hterm : ∀ r, (z * q ^ k) ^ (r + 1) * Cr n (q ^ (r + 1)) =
      ∑ j ∈ range (n + 1), (cc n j).1 * (z * q ^ (k + j)) ^ (r + 1) := by
    intro r
    rw [← sum_cc, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun j _ => (summable_geom_succ (abs_zq_lt_one (k + j))).mul_left _)]
  refine sum_congr rfl fun j _ => ?_
  rw [tsum_mul_left, geom_shift (abs_zq_lt_one (k + j))]
  rfl

lemma summable_V_series (n k : ℕ) :
    Summable fun r : ℕ => (z * q ^ k) ^ (r + 1) * Cr n (q ^ (r + 1)) := by
  have hterm : ∀ r, (z * q ^ k) ^ (r + 1) * Cr n (q ^ (r + 1)) =
      ∑ j ∈ range (n + 1), (cc n j).1 * (z * q ^ (k + j)) ^ (r + 1) := by
    intro r
    rw [← sum_cc, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hterm]
  exact summable_sum fun j _ => (summable_geom_succ (abs_zq_lt_one (k + j))).mul_left _

lemma Cr_zero {n r : ℕ} (hr : r < n) : Cr n (q ^ (r + 1)) = 0 := by
  refine prod_eq_zero (mem_range.2 hr) ?_
  rw [← mul_pow, mul_comm, q_mul_Qi, one_pow, sub_self]

lemma Wr_zero {n k : ℕ} (hk : k < n) : Wr n (q ^ k) = 0 :=
  prod_eq_zero (mem_range.2 hk) (sub_self _)

lemma V_shift (n k : ℕ) :
    V n k = ∑' r, (z * q ^ k) ^ (r + n + 1) * Cr n (q ^ (r + n + 1)) := by
  rw [V_eq, ← (summable_V_series n k).sum_add_tsum_nat_add n]
  rw [sum_eq_zero fun r hr => by rw [Cr_zero (mem_range.1 hr), mul_zero], zero_add]

lemma summable_WV (n : ℕ) : Summable fun k => Wr n (q ^ k) * V n k := by
  have hterm : ∀ k, Wr n (q ^ k) * V n k =
      ∑ p ∈ range (n + 1), ∑ j ∈ range (n + 1), (wc n p).1 * (cc n j).1 * (q ^ (k * p) * g (k + j)) := by
    intro k
    rw [← sum_wc, V, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
    rw [← pow_mul]; ring
  simp_rw [hterm]
  exact summable_sum fun p _ => summable_sum fun j _ => (summable_g_shift p j).mul_left _

/-- The terms of the double series for `R_n`. -/
noncomputable def T (n k r : ℕ) : ℝ :=
  Wr n (q ^ (k + n)) * ((z * q ^ (k + n)) ^ (r + n + 1) * Cr n (q ^ (r + n + 1)))

lemma Rn_eq_double (n : ℕ) : Rn n = ∑' k, ∑' r, T n k r := by
  rw [Rn_eq_tsum, ← (summable_WV n).sum_add_tsum_nat_add n,
    sum_eq_zero fun k hk => by rw [Wr_zero (mem_range.1 hk), zero_mul], zero_add]
  refine tsum_congr fun k => ?_
  rw [V_shift, ← tsum_mul_left]
  rfl

/-! #### Product bounds -/

lemma prod_one_sub_ge (s : Finset ℕ) (a : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [sum_insert hx, prod_insert hx]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hx0 := h0 x (mem_insert_self x s)
    have hx1 := h1 x (mem_insert_self x s)
    have hS : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith

/-- `Π_{i<n} |1 - q^{m+i}|`. -/
noncomputable def Pq (n m : ℕ) : ℝ := ∏ i ∈ range n, |1 - q ^ (m + i)|

lemma sum_rho_pow_le {n m : ℕ} (hm : 1 ≤ m) : ∑ i ∈ range n, ρ ^ (m + i) ≤ z := by
  have hz : 1 - ρ = z := by linarith [one_sub_z]
  have h1 : ∑ i ∈ range n, ρ ^ (m + i) ≤ ∑ i ∈ range n, ρ * ρ ^ i :=
    sum_le_sum fun i _ => by
      rw [← pow_succ', show m + i = (i + 1) + (m - 1) by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg rho_pos.le _)
        (pow_le_one₀ rho_pos.le rho_lt_one.le)
  rw [← mul_sum, geom_sum_eq rho_lt_one.ne] at h1
  refine h1.trans ?_
  have h2 : ρ ^ n ≥ 0 := pow_nonneg rho_pos.le n
  rw [show ρ * ((ρ ^ n - 1) / (ρ - 1)) = ρ * (1 - ρ ^ n) / (1 - ρ) by
    field_simp [show ρ - 1 ≠ 0 by linarith [rho_lt_one], show 1 - ρ ≠ 0 by linarith [rho_lt_one]]
    ring, hz, div_le_iff₀ z_pos, rho_eq]
  nlinarith [pow_nonneg (sq_nonneg z) n]

lemma Pq_ge {n m : ℕ} (hm : 1 ≤ m) : ρ ≤ Pq n m := by
  have h := prod_one_sub_ge (range n) (fun i => ρ ^ (m + i)) (fun i _ => pow_nonneg rho_pos.le _)
    (fun i _ => pow_le_one₀ rho_pos.le rho_lt_one.le)
  have hs := sum_rho_pow_le (n := n) hm
  calc ρ = 1 - z := one_sub_z.symm
    _ ≤ 1 - ∑ i ∈ range n, ρ ^ (m + i) := by linarith
    _ ≤ ∏ i ∈ range n, (1 - ρ ^ (m + i)) := h
    _ ≤ Pq n m := by
        refine prod_le_prod₀ (fun i _ => sub_nonneg.2 (pow_le_one₀ rho_pos.le rho_lt_one.le))
          fun i _ => ?_
        have := one_sub_ge (le_of_eq (abs_q_pow (m + i)))
        exact this

lemma Pq_le {n m : ℕ} (hm : 1 ≤ m) : Pq n m ≤ 1 / ρ := by
  have h := prod_one_sub_ge (range n) (fun i => ρ ^ (m + i)) (fun i _ => pow_nonneg rho_pos.le _)
    (fun i _ => pow_le_one₀ rho_pos.le rho_lt_one.le)
  have hs := sum_rho_pow_le (n := n) hm
  have hP : ρ ≤ ∏ i ∈ range n, (1 - ρ ^ (m + i)) := by linarith [one_sub_z]
  have hlt : ∀ i, ρ ^ (m + i) < 1 := fun i => pow_lt_one₀ rho_pos.le rho_lt_one (by omega)
  have hpos : 0 < ∏ i ∈ range n, (1 - ρ ^ (m + i)) := rho_pos.trans_le hP
  calc Pq n m ≤ ∏ i ∈ range n, (1 - ρ ^ (m + i))⁻¹ := by
        refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
        have h1 : |1 - q ^ (m + i)| ≤ 1 + ρ ^ (m + i) := by
          have := abs_sub (1 : ℝ) (q ^ (m + i)); rw [abs_one, abs_q_pow] at this; exact this
        have h2 : 0 < 1 - ρ ^ (m + i) := sub_pos.2 (hlt i)
        refine h1.trans ?_
        have h3 : 0 < 1 + ρ ^ (m + i) := by have := pow_nonneg rho_pos.le (m + i); linarith
        rw [le_inv_comm₀ h3 h2, inv_eq_one_div, le_div_iff₀ h3]
        nlinarith [pow_nonneg rho_pos.le (m + i)]
    _ = (∏ i ∈ range n, (1 - ρ ^ (m + i)))⁻¹ := prod_inv_distrib _
    _ ≤ ρ⁻¹ := inv_anti₀ rho_pos hP
    _ = 1 / ρ := inv_eq_one_div ρ

lemma abs_Wr (n k : ℕ) : |Wr n (q ^ (k + n))| = ρ ^ (∑ i ∈ range n, i) * Pq n (k + 1) := by
  unfold Wr Pq
  rw [← prod_range_reflect (fun i => q ^ (k + n) - q ^ i) n]
  have h : ∀ i ∈ range n, q ^ (k + n) - q ^ (n - 1 - i) = q ^ (n - 1 - i) * -(1 - q ^ (k + 1 + i)) := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [show k + n = (n - 1 - i) + (k + 1 + i) by omega, pow_add]; ring
  rw [prod_congr rfl h, abs_prod]
  have h2 : ∀ i ∈ range n, |q ^ (n - 1 - i) * -(1 - q ^ (k + 1 + i))| =
      ρ ^ (n - 1 - i) * |1 - q ^ (k + 1 + i)| := by
    intro i _; rw [abs_mul, abs_neg, abs_q_pow]
  have hs : ∑ i ∈ range n, (n - 1 - i) = ∑ i ∈ range n, i := sum_range_reflect (fun i => i) n
  rw [prod_congr rfl h2, prod_mul_distrib, prod_pow_eq_pow_sum, hs]

lemma abs_Cr (n r : ℕ) : |Cr n (q ^ (r + n + 1))| = Pq n (r + 1) := by
  unfold Cr Pq
  rw [← prod_range_reflect (fun i => 1 - Qi ^ (i + 1) * q ^ (r + n + 1)) n, abs_prod]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have key : Qi ^ (n - 1 - i + 1) * q ^ (r + n + 1) = q ^ (r + 1 + i) := by
    rw [show r + n + 1 = (n - 1 - i + 1) + (r + 1 + i) by omega, pow_add q, ← mul_assoc,
      ← mul_pow, mul_comm Qi q, q_mul_Qi, one_pow, one_mul]
  rw [key]

/-- The size scale of `R_n`. -/
noncomputable def Bn (n : ℕ) : ℝ := ρ ^ (∑ i ∈ range n, i) * (z * ρ ^ n) ^ (n + 1)

lemma Bn_pos (n : ℕ) : 0 < Bn n :=
  mul_pos (pow_pos rho_pos _) (pow_pos (mul_pos z_pos (pow_pos rho_pos n)) _)

lemma abs_T (n k r : ℕ) : |T n k r| =
    ρ ^ (∑ i ∈ range n, i) * Pq n (k + 1) * ((z * ρ ^ (k + n)) ^ (r + n + 1) * Pq n (r + 1)) := by
  unfold T
  rw [abs_mul, abs_Wr, abs_mul, abs_pow, abs_Cr, abs_mul, abs_of_pos z_pos, abs_q_pow]

lemma T_upper (n k r : ℕ) : |T n k r| ≤ Bn n / ρ ^ 2 * ((ρ ^ n) ^ k * (ρ ^ n) ^ r) := by
  rw [abs_T]
  have hP1 := Pq_le (n := n) (m := k + 1) (by omega)
  have hP2 := Pq_le (n := n) (m := r + 1) (by omega)
  have hP1' : 0 ≤ Pq n (k + 1) := prod_nonneg fun _ _ => abs_nonneg _
  have hP2' : 0 ≤ Pq n (r + 1) := prod_nonneg fun _ _ => abs_nonneg _
  have hr := rho_pos
  have hz := z_pos
  have hpow : (z * ρ ^ (k + n)) ^ (r + n + 1) ≤ (z * ρ ^ n) ^ (n + 1) * ((ρ ^ n) ^ k * (ρ ^ n) ^ r) := by
    have e : (z * ρ ^ (k + n)) ^ (r + n + 1) =
        (z * ρ ^ n) ^ (n + 1) * ((z * ρ ^ n) ^ r * (ρ ^ k) ^ (r + n + 1)) := by
      rw [pow_add ρ k n]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) _)
    rw [mul_comm ((ρ ^ n) ^ k)]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ r) ?_ (by positivity) (by positivity)
    · exact mul_le_of_le_one_left (by positivity) z_lt_one.le
    · rw [← pow_mul, ← pow_mul, mul_comm n k]
      exact pow_le_pow_of_le_one hr.le rho_lt_one.le (by nlinarith)
  have hρ2 : 0 < ρ ^ 2 := by positivity
  calc ρ ^ (∑ i ∈ range n, i) * Pq n (k + 1) * ((z * ρ ^ (k + n)) ^ (r + n + 1) * Pq n (r + 1))
      ≤ ρ ^ (∑ i ∈ range n, i) * (1 / ρ) *
        ((z * ρ ^ n) ^ (n + 1) * ((ρ ^ n) ^ k * (ρ ^ n) ^ r) * (1 / ρ)) := by
        gcongr
    _ = Bn n / ρ ^ 2 * ((ρ ^ n) ^ k * (ρ ^ n) ^ r) := by unfold Bn; field_simp

lemma T00_lower (n : ℕ) : ρ ^ 2 * Bn n ≤ |T n 0 0| := by
  rw [abs_T]
  have hP1 := Pq_ge (n := n) (m := 0 + 1) (by omega)
  have hP2 := Pq_ge (n := n) (m := 0 + 1) (by omega)
  have hr := rho_pos
  have hz := z_pos
  unfold Bn
  simp only [zero_add] at hP1 hP2 ⊢
  have ha : 0 ≤ ρ ^ (∑ i ∈ range n, i) := by positivity
  have hb : 0 ≤ (z * ρ ^ n) ^ (n + 1) := by positivity
  calc ρ ^ 2 * (ρ ^ (∑ i ∈ range n, i) * (z * ρ ^ n) ^ (n + 1))
      = ρ ^ (∑ i ∈ range n, i) * ρ * ((z * ρ ^ n) ^ (n + 1) * ρ) := by ring
    _ ≤ ρ ^ (∑ i ∈ range n, i) * Pq n 1 * ((z * ρ ^ n) ^ (n + 1) * Pq n 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hP1 ha) (mul_le_mul_of_nonneg_left hP2 hb)
          (mul_nonneg hb hr.le) (mul_nonneg ha (hr.le.trans hP1))

lemma abs_tsum_geom {f : ℕ → ℝ} {K v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1)
    (h : ∀ r, |f r| ≤ K * v ^ r) : Summable f ∧ |∑' r, f r| ≤ K / (1 - v) := by
  have h' : ∀ r, ‖f r‖ ≤ K * v ^ r := fun r => by rw [Real.norm_eq_abs]; exact h r
  refine ⟨Summable.of_norm_bounded ((summable_geometric_of_lt_one hv0 hv1).mul_left K) h', ?_⟩
  have := tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hv0 hv1).mul_left K) h'
  rwa [div_eq_mul_inv, ← Real.norm_eq_abs]

lemma Rn_sub_T00 (n : ℕ) (hv : ρ ^ n ≤ 1 / 2) :
    |Rn n - T n 0 0| ≤ 8 * (Bn n / ρ ^ 2) * ρ ^ n := by
  set K := Bn n / ρ ^ 2 with hK
  set v := ρ ^ n with hvdef
  have hv0 : 0 ≤ v := pow_nonneg rho_pos.le n
  have hv1 : v < 1 := by linarith
  have hK0 : 0 ≤ K := div_nonneg (Bn_pos n).le (by positivity)
  -- rows
  have hrow : ∀ k, Summable (fun r => T n k r) ∧ |∑' r, T n k r| ≤ K * v ^ k / (1 - v) := by
    intro k
    refine abs_tsum_geom (K := K * v ^ k) hv0 hv1 fun r => ?_
    refine (T_upper n k r).trans (le_of_eq ?_); ring
  have hcol : Summable (fun k => ∑' r, T n k r) :=
    (abs_tsum_geom (K := K / (1 - v)) hv0 hv1 fun k => by
      refine (hrow k).2.trans (le_of_eq ?_); ring).1
  rw [Rn_eq_double, hcol.tsum_eq_zero_add, (hrow 0).1.tsum_eq_zero_add]
  have h1 : |∑' r, T n 0 (r + 1)| ≤ K * v / (1 - v) :=
    (abs_tsum_geom (K := K * v) hv0 hv1 fun r => by
      refine (T_upper n 0 (r + 1)).trans (le_of_eq ?_); ring).2
  have h2 : |∑' k, ∑' r, T n (k + 1) r| ≤ K * v / (1 - v) / (1 - v) :=
    (abs_tsum_geom (K := K * v / (1 - v)) hv0 hv1 fun k => by
      refine (hrow (k + 1)).2.trans (le_of_eq ?_); ring).2
  have hsub : T n 0 0 + ∑' r, T n 0 (r + 1) + ∑' k, ∑' r, T n (k + 1) r - T n 0 0 =
      ∑' r, T n 0 (r + 1) + ∑' k, ∑' r, T n (k + 1) r := by ring
  rw [hsub]
  have h1v : 1 / 2 ≤ 1 - v := by linarith
  have hKv : 0 ≤ K * v := mul_nonneg hK0 hv0
  have e1 : K * v / (1 - v) ≤ 2 * (K * v) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have e2 : K * v / (1 - v) / (1 - v) ≤ 4 * (K * v) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  calc _ ≤ |∑' r, T n 0 (r + 1)| + |∑' k, ∑' r, T n (k + 1) r| := abs_add_le _ _
    _ ≤ 2 * (K * v) + 4 * (K * v) := by linarith
    _ ≤ 8 * K * v := by nlinarith

lemma Rn_bounds (n : ℕ) (hv : 16 * ρ ^ n ≤ ρ ^ 4) :
    0 < |Rn n| ∧ |Rn n| ≤ 2 * Bn n / ρ ^ 2 := by
  have hr := rho_pos
  have hρ4 : ρ ^ 4 ≤ 1 := pow_le_one₀ hr.le rho_lt_one.le
  have hv' : ρ ^ n ≤ 1 / 2 := by linarith
  have h1 := Rn_sub_T00 n hv'
  have h2 := T00_lower n
  have h3 := T_upper n 0 0
  simp only [pow_zero, mul_one] at h3
  have hB := Bn_pos n
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hsmall : 8 * (Bn n / ρ ^ 2) * ρ ^ n ≤ ρ ^ 2 * Bn n / 2 := by
    rw [show 8 * (Bn n / ρ ^ 2) * ρ ^ n = (8 * Bn n * ρ ^ n) / ρ ^ 2 by ring, div_le_iff₀ hρ2]
    have : ρ ^ 2 * Bn n / 2 * ρ ^ 2 = Bn n * ρ ^ 4 / 2 := by ring
    rw [this]
    nlinarith
  constructor
  · have := abs_sub_abs_le_abs_sub (T n 0 0) (Rn n)
    rw [abs_sub_comm] at this
    nlinarith
  · have := abs_sub_abs_le_abs_sub (Rn n) (T n 0 0)
    have h4 : ρ ^ 2 * Bn n / 2 ≤ Bn n / ρ ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) hρ2]
      have : ρ ^ 2 * ρ ^ 2 = ρ ^ 4 := by ring
      nlinarith
    have h5 : 2 * Bn n / ρ ^ 2 = Bn n / ρ ^ 2 + Bn n / ρ ^ 2 := by ring
    rw [h5]
    linarith

/-! ### Membership in `ℤ[φ]` -/

lemma EP_mem (n : ℕ) : EP n ∈ G :=
  prod_mem fun l _ => sub_mem (one_mem _) (mul_mem zP_mem (pow_mem qP_mem l))
lemma DP_mem (n : ℕ) : DP n ∈ G := mul_mem s5P_mem (natCast_mem' _)
lemma DqP_mem (n s : ℕ) : DqP n s ∈ G := mul_mem (natCast_mem' _) (pow_mem ΦP_mem s)
lemma ΦjP_mem (j : ℕ) : ΦjP j ∈ G := mul_mem ΦP_mem (pow_mem QP_mem j)
lemma B0P_mem (n j : ℕ) : B0P n j ∈ G :=
  neg_mem (mul_mem (DP_mem n) (sum_mem fun m _ => mul_mem (mul_mem zP_mem (pow_mem qP_mem m))
    (prod_mem fun l _ => sub_mem (one_mem _) (mul_mem zP_mem (pow_mem qP_mem l)))))
lemma BpP_mem (n p j : ℕ) : BpP n p j ∈ G :=
  sub_mem (mul_mem (pow_mem (ΦjP_mem j) p) (B0P_mem n j))
    (sum_mem fun _ _ => mul_mem (pow_mem (ΦjP_mem j) _) (mul_mem (EP_mem n) (DqP_mem n _)))
lemma AP_mem (n : ℕ) : AP n ∈ G :=
  sum_mem fun p _ => sum_mem fun j _ =>
    mul_mem (mul_mem (wc_mem n p) (cc_mem n j)) (pow_mem (ΦjP_mem j) p)
lemma BP_mem (n : ℕ) : BP n ∈ G :=
  sum_mem fun p _ => sum_mem fun j _ => mul_mem (mul_mem (wc_mem n p) (cc_mem n j)) (BpP_mem n p j)
lemma MP_mem (n : ℕ) : MP n ∈ G := mul_mem (DP_mem n) (EP_mem n)

/-! ### Bounds on the conjugates -/

lemma abs_Qi : |Qi| = φ ^ 2 := by
  unfold Qi; rw [abs_neg, abs_of_nonneg (sq_nonneg _)]

lemma one_le_phi : 1 ≤ φ := one_lt_goldenRatio.le

lemma abs_psi : |ψ| = z := by unfold z; rw [abs_of_neg goldenConj_neg]

lemma l1_cc (n : ℕ) : ∑ j ∈ range (n + 1), |(cc n j).2| ≤ 2 ^ n := by
  have h := l1_coeff_prodLin (fun i => -(QP ^ (i + 1))) (fun _ => (1 : ℝ × ℝ)) n
  unfold cc Cpol
  refine h.trans ?_
  calc ∏ i ∈ range n, (|(-(QP ^ (i + 1))).2| + |(1 : ℝ × ℝ).2|) ≤ ∏ _i ∈ range n, (2 : ℝ) :=
        prod_le_prod₀ (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) fun i _ => by
          simp only [Prod.snd_neg, Prod.pow_snd, QP_snd, Prod.snd_one, abs_neg, abs_one, abs_q_pow]
          linarith [pow_le_one₀ rho_pos.le rho_lt_one.le (n := i + 1)]
    _ = 2 ^ n := by rw [prod_const, card_range]

lemma double_sum_bound (n : ℕ) (a b : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (M : ℝ)
    (hx : ∀ p ∈ range (n + 1), ∀ j ∈ range (n + 1), |x p j| ≤ M) :
    |∑ p ∈ range (n + 1), ∑ j ∈ range (n + 1), a p * b j * x p j| ≤
      (∑ p ∈ range (n + 1), |a p|) * (∑ j ∈ range (n + 1), |b j|) * M := by
  rw [sum_mul_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hx p hp j hj) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- `Σ_{i<n} i`. -/
def SW (n : ℕ) : ℕ := ∑ i ∈ range n, i

lemma l1_wc (n : ℕ) : ∑ p ∈ range (n + 1), |(wc n p).2| ≤ 2 ^ n * φ ^ (2 * SW n) := by
  have h := l1_coeff_prodLin (fun _ => (1 : ℝ × ℝ)) (fun i => -(qP ^ i)) n
  unfold wc Wpol
  refine h.trans ?_
  have hφ := one_le_phi
  calc ∏ i ∈ range n, (|(1 : ℝ × ℝ).2| + |(-(qP ^ i)).2|) ≤ ∏ i ∈ range n, (2 * φ ^ (2 * i)) :=
        prod_le_prod₀ (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) fun i _ => by
          simp only [Prod.snd_neg, Prod.pow_snd, qP_snd, Prod.snd_one, abs_neg, abs_one, abs_pow,
            abs_Qi, ← pow_mul]
          linarith [one_le_pow₀ hφ (n := 2 * i)]
    _ = 2 ^ n * φ ^ (2 * SW n) := by
        rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, SW, mul_sum]

lemma abs_ΦjP_snd (j : ℕ) : |(ΦjP j).2| ≤ 1 := by
  simp only [ΦjP, Prod.snd_mul, Prod.pow_snd, ΦP_snd, QP_snd, abs_mul, abs_psi, abs_q_pow]
  calc z * ρ ^ j ≤ 1 * 1 := mul_le_mul z_lt_one.le (pow_le_one₀ rho_pos.le rho_lt_one.le)
        (pow_nonneg rho_pos.le j) zero_le_one
    _ = 1 := one_mul 1

lemma AP_snd_bound (n : ℕ) : |(AP n).2| ≤ 2 ^ n * φ ^ (2 * SW n) * 2 ^ n := by
  have h := double_sum_bound n (fun p => (wc n p).2) (fun j => (cc n j).2)
    (fun p j => (ΦjP j).2 ^ p) 1 fun p _ j _ => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_ΦjP_snd j)
  simp only [AP, Prod.snd_sum, Prod.snd_mul, Prod.pow_snd]
  refine h.trans ?_
  rw [mul_one]
  exact mul_le_mul (l1_wc n) (l1_cc n) (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

/-- The bound for `|E'|`. -/
noncomputable def Ebd (n : ℕ) : ℝ := ∏ l ∈ range n, (1 + φ * (φ ^ 2) ^ l)

lemma abs_zqP_snd (l : ℕ) : |(zP * qP ^ l).2| = φ * (φ ^ 2) ^ l := by
  simp only [Prod.snd_mul, Prod.pow_snd, zP_snd, qP_snd, abs_mul, abs_neg, abs_pow, abs_Qi,
    abs_of_pos goldenRatio_pos]

lemma EP_snd_bound (n : ℕ) : |(EP n).2| ≤ Ebd n := by
  simp only [EP, Prod.snd_prod, abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => ?_
  have := abs_sub (1 : ℝ × ℝ).2 (zP * qP ^ l).2
  rw [Prod.snd_sub, abs_zqP_snd, Prod.snd_one, abs_one] at *
  exact this

lemma Ebd_le (n : ℕ) : Ebd n ≤ 2 ^ n * φ ^ (2 * SW n + n) := by
  have hφ := one_le_phi
  calc Ebd n ≤ ∏ l ∈ range n, (2 * (φ * φ ^ (2 * l))) :=
        prod_le_prod₀ (fun l _ => by positivity) fun l _ => by
          rw [← pow_mul]
          have : 1 ≤ φ * φ ^ (2 * l) := one_le_mul_of_one_le_of_one_le hφ (one_le_pow₀ hφ)
          linarith
    _ = 2 ^ n * φ ^ (2 * SW n + n) := by
        rw [prod_mul_distrib, prod_const, card_range, prod_mul_distrib, prod_const, card_range,
          prod_pow_eq_pow_sum, SW, mul_sum, pow_add]
        ring

lemma Ebd_nonneg (n : ℕ) : 0 ≤ Ebd n := prod_nonneg fun l _ => by
  have := goldenRatio_pos; positivity

lemma DP_snd (n : ℕ) : |(DP n).2| = √5 * Pn n := by
  simp only [DP, Prod.snd_mul, s5P_snd, Prod.snd_natCast, abs_mul, abs_neg, Nat.abs_cast,
    abs_of_nonneg (Real.sqrt_nonneg 5)]

lemma DqP_snd_le (n s : ℕ) : |(DqP n s).2| ≤ Pn n := by
  simp only [DqP, Prod.snd_mul, Prod.snd_natCast, Prod.pow_snd, ΦP_snd, abs_mul, Nat.abs_cast,
    abs_pow, abs_psi]
  have h1 : ((Pn n / Nat.fib s : ℕ) : ℝ) ≤ Pn n := by exact_mod_cast Nat.div_le_self _ _
  have h2 : z ^ s ≤ 1 := pow_le_one₀ z_pos.le z_lt_one.le
  calc ((Pn n / Nat.fib s : ℕ) : ℝ) * z ^ s ≤ Pn n * 1 :=
        mul_le_mul h1 h2 (pow_nonneg z_pos.le s) (Nat.cast_nonneg _)
    _ = Pn n := mul_one _

lemma B0P_snd_bound {n j : ℕ} (hj : j ≤ n) : |(B0P n j).2| ≤ √5 * Pn n * (n * Ebd n) := by
  simp only [B0P, Prod.snd_neg, Prod.snd_mul, abs_neg, abs_mul, DP_snd]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [Prod.snd_sum, Prod.snd_mul, Prod.snd_prod]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ m ∈ range j, |(zP * qP ^ m).2 * ∏ l ∈ (range n).erase m, (1 - zP * qP ^ l).2| ≤
      Ebd n := by
    intro m hm
    have hmn : m ∈ range n := mem_range.2 ((mem_range.1 hm).trans_le hj)
    rw [abs_mul, abs_prod]
    unfold Ebd
    rw [← mul_prod_erase _ _ hmn]
    have hz := abs_zqP_snd m
    have hφ := goldenRatio_pos
    refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    · rw [hz]; linarith
    · refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => ?_
      have := abs_sub (1 : ℝ × ℝ).2 (zP * qP ^ l).2
      rw [abs_zqP_snd, Prod.snd_one, abs_one] at this
      rw [Prod.snd_sub, Prod.snd_one]
      exact this
  calc ∑ m ∈ range j, |(zP * qP ^ m).2 * ∏ l ∈ (range n).erase m, (1 - zP * qP ^ l).2|
      ≤ ∑ _m ∈ range j, Ebd n := sum_le_sum hterm
    _ = j * Ebd n := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ n * Ebd n := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (Ebd_nonneg n)

lemma sqrt5_le_three : √5 ≤ 3 := by
  rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

lemma BpP_snd_bound {n p j : ℕ} (hp : p ≤ n) (hj : j ≤ n) :
    |(BpP n p j).2| ≤ 4 * n * Pn n * Ebd n := by
  simp only [BpP, Prod.snd_sub, Prod.snd_mul, Prod.pow_snd, Prod.snd_sum]
  have hΦ := abs_ΦjP_snd j
  have hP : (0 : ℝ) ≤ Pn n := Nat.cast_nonneg _
  have hE := Ebd_nonneg n
  have h1 : |(ΦjP j).2 ^ p * (B0P n j).2| ≤ √5 * Pn n * (n * Ebd n) := by
    rw [abs_mul, abs_pow]
    calc |(ΦjP j).2| ^ p * |(B0P n j).2| ≤ 1 * (√5 * Pn n * (n * Ebd n)) :=
          mul_le_mul (pow_le_one₀ (abs_nonneg _) hΦ) (B0P_snd_bound hj) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 : |∑ s ∈ range p, (ΦjP j).2 ^ (p - 1 - s) * ((EP n).2 * (DqP n (s + 1)).2)| ≤
      n * (Ebd n * Pn n) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s ∈ range p, |(ΦjP j).2 ^ (p - 1 - s) * ((EP n).2 * (DqP n (s + 1)).2)|
        ≤ ∑ _s ∈ range p, Ebd n * Pn n := sum_le_sum fun s _ => by
          rw [abs_mul, abs_mul, abs_pow]
          calc |(ΦjP j).2| ^ (p - 1 - s) * (|(EP n).2| * |(DqP n (s + 1)).2|)
              ≤ 1 * (Ebd n * Pn n) := mul_le_mul (pow_le_one₀ (abs_nonneg _) hΦ)
                (mul_le_mul (EP_snd_bound n) (DqP_snd_le n _) (abs_nonneg _) hE)
                (by positivity) zero_le_one
            _ = _ := one_mul _
      _ = p * (Ebd n * Pn n) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ n * (Ebd n * Pn n) := mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
  have h5 := sqrt5_le_three
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc _ ≤ |(ΦjP j).2 ^ p * (B0P n j).2| +
        |∑ s ∈ range p, (ΦjP j).2 ^ (p - 1 - s) * ((EP n).2 * (DqP n (s + 1)).2)| := abs_sub _ _
    _ ≤ √5 * Pn n * (n * Ebd n) + n * (Ebd n * Pn n) := add_le_add h1 h2
    _ ≤ 4 * n * Pn n * Ebd n := by
        have : 0 ≤ n * Pn n * Ebd n := by positivity
        nlinarith

lemma BP_snd_bound (n : ℕ) :
    |(BP n).2| ≤ 2 ^ n * φ ^ (2 * SW n) * 2 ^ n * (4 * n * Pn n * Ebd n) := by
  have h := double_sum_bound n (fun p => (wc n p).2) (fun j => (cc n j).2)
    (fun p j => (BpP n p j).2) (4 * n * Pn n * Ebd n) fun p hp j hj =>
      BpP_snd_bound (Nat.lt_succ_iff.1 (mem_range.1 hp)) (Nat.lt_succ_iff.1 (mem_range.1 hj))
  simp only [BP, Prod.snd_sum, Prod.snd_mul]
  refine h.trans ?_
  have : 0 ≤ 4 * (n : ℝ) * Pn n * Ebd n := by have := Ebd_nonneg n; positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul (l1_wc n) (l1_cc n)
    (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) this

lemma MP_snd_bound (n : ℕ) : |(MP n).2| ≤ √5 * Pn n * Ebd n := by
  rw [MP, Prod.snd_mul, abs_mul, DP_snd]
  exact mul_le_mul_of_nonneg_left (EP_snd_bound n) (by positivity)

lemma abs_E_fst_le (n : ℕ) : |∏ l ∈ range n, (1 - z * q ^ l)| ≤ 2 ^ n := by
  rw [abs_prod]
  calc ∏ l ∈ range n, |1 - z * q ^ l| ≤ ∏ _l ∈ range n, (2 : ℝ) :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => by
          have := abs_sub (1 : ℝ) (z * q ^ l)
          rw [abs_one] at this
          linarith [zq_pow_le_z l, z_lt_one]
    _ = 2 ^ n := by rw [prod_const, card_range]

/-! ### Arithmetic of `P_n` -/

lemma two_le_sqrt5 : 2 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)

lemma fib_le_phi_pow (s : ℕ) : (Nat.fib s : ℝ) ≤ φ ^ s := by
  rw [coe_fib_eq, div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ φ ^ s := one_le_pow₀ one_le_phi
  have h2 : |ψ ^ s| ≤ 1 := by rw [abs_pow, abs_psi]; exact pow_le_one₀ z_pos.le z_lt_one.le
  have h3 := neg_abs_le (ψ ^ s)
  have h4 := two_le_sqrt5
  nlinarith

/-- `Σ_{N < s ≤ 2N} s`. -/
def SP (N : ℕ) : ℕ := ∑ s ∈ Ioc N (2 * N), s

lemma SP_two_mul (N : ℕ) : 2 * SP N = 3 * N * N + N := by
  have h := sum_Ico_consecutive (fun i => i) (Nat.zero_le (N + 1)) (show N + 1 ≤ 2 * N + 1 by omega)
  rw [← range_eq_Ico, ← range_eq_Ico, Finset.Ico_add_one_add_one_eq_Ioc] at h
  have h1 := sum_range_id_mul_two (N + 1)
  have h2 := sum_range_id_mul_two (2 * N + 1)
  unfold SP
  rw [Nat.add_sub_cancel] at h1 h2
  have : (∑ s ∈ Ioc N (2 * N), s) * 2 + (N + 1) * N = (2 * N + 1) * (2 * N) := by
    rw [← h1, ← h2, ← h]; ring
  nlinarith

lemma Pn_le (N : ℕ) : (Pn (2 * N) : ℝ) ≤ φ ^ SP N := by
  unfold Pn SP
  rw [show 2 * N / 2 = N by omega, Nat.cast_prod, ← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun s _ => fib_le_phi_pow s

lemma Pn_pos (n : ℕ) : 0 < Pn n :=
  prod_pos fun s hs => Nat.fib_pos.2 (by have := (mem_Ioc.1 hs).1; omega)

lemma SW_two_mul (n : ℕ) : 2 * SW n + n = n * n := by
  have h := sum_range_id_mul_two n
  unfold SW
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel] at h; nlinarith

lemma phi_pow_mul_z_pow (A C : ℕ) : φ ^ A * z ^ (A + C) = z ^ C := by
  rw [pow_add, ← mul_assoc, ← mul_pow, phi_mul_z, one_pow, one_mul]

/-! ### The final estimate -/

lemma gamma1_bound (n b : ℕ) (hv : 16 * ρ ^ n ≤ ρ ^ 4) :
    |(b : ℝ) * √5 * (MP n).1 * Rn n| ≤ b * √5 * (√5 * Pn n * 2 ^ n) * (2 * Bn n / ρ ^ 2) := by
  have hR := (Rn_bounds n hv).2
  have hM : |(MP n).1| ≤ √5 * Pn n * 2 ^ n := by
    rw [MP_fst, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 5), Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (abs_E_fst_le n) (by positivity)
  rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (Real.sqrt_nonneg 5)]
  have : 0 ≤ (b : ℝ) * √5 := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hM this) hR (abs_nonneg _) (by positivity)

lemma gamma2_bound (n : ℕ) (a : ℤ) (b : ℕ) :
    |(MP n).2 * (a * (AP n).2) + (b * -√5) * (BP n).2| ≤
      (|(a : ℝ)| + b) * √5 * (4 * (n + 1)) * (4 ^ n * φ ^ (2 * SW n)) * Pn n * Ebd n := by
  have hM := MP_snd_bound n
  have hA := AP_snd_bound n
  have hB := BP_snd_bound n
  have hE := Ebd_nonneg n
  have hP : (0 : ℝ) ≤ Pn n := Nat.cast_nonneg _
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hφ : 0 ≤ φ ^ (2 * SW n) := pow_nonneg goldenRatio_pos.le _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs5 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have ha : 0 ≤ |(a : ℝ)| := abs_nonneg _
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have t1 : |(MP n).2 * (a * (AP n).2)| ≤
      |(a : ℝ)| * √5 * (4 * (n + 1)) * (4 ^ n * φ ^ (2 * SW n)) * Pn n * Ebd n := by
    rw [abs_mul, abs_mul]
    calc |(MP n).2| * (|(a : ℝ)| * |(AP n).2|)
        ≤ (√5 * Pn n * Ebd n) * (|(a : ℝ)| * (2 ^ n * φ ^ (2 * SW n) * 2 ^ n)) :=
          mul_le_mul hM (mul_le_mul_of_nonneg_left hA ha) (by positivity) (by positivity)
      _ = |(a : ℝ)| * √5 * 1 * (4 ^ n * φ ^ (2 * SW n)) * Pn n * Ebd n := by rw [h4]; ring
      _ ≤ _ := by
          gcongr
          linarith
  have t2 : |(b * -√5) * (BP n).2| ≤
      b * √5 * (4 * (n + 1)) * (4 ^ n * φ ^ (2 * SW n)) * Pn n * Ebd n := by
    rw [abs_mul, abs_mul, abs_neg, Nat.abs_cast, abs_of_nonneg hs5]
    calc (b : ℝ) * √5 * |(BP n).2|
        ≤ b * √5 * (2 ^ n * φ ^ (2 * SW n) * 2 ^ n * (4 * n * Pn n * Ebd n)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = b * √5 * (4 * n) * (4 ^ n * φ ^ (2 * SW n)) * Pn n * Ebd n := by rw [h4]; ring
      _ ≤ _ := by
          gcongr
          linarith
  calc _ ≤ |(MP n).2 * (a * (AP n).2)| + |(b * -√5) * (BP n).2| := abs_add_le _ _
    _ ≤ _ := by
        have := add_le_add t1 t2
        refine this.trans (le_of_eq ?_)
        ring

lemma Bn_le (n : ℕ) : Bn n ≤ z ^ (2 * SW n + 2 * (n * (n + 1))) := by
  have hz := z_pos
  have hr := rho_pos
  calc Bn n ≤ ρ ^ (SW n) * (ρ ^ n) ^ (n + 1) := by
        unfold Bn SW
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
        exact mul_le_of_le_one_left (by positivity) z_lt_one.le
    _ = z ^ (2 * SW n + 2 * (n * (n + 1))) := by
        rw [rho_eq, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]

lemma product_bound (N : ℕ) (a : ℤ) (b : ℕ) (hv : 16 * ρ ^ (2 * N) ≤ ρ ^ 4) :
    |(b : ℝ) * √5 * (MP (2 * N)).1 * Rn (2 * N)| *
      |(MP (2 * N)).2 * (a * (AP (2 * N)).2) + (b * -√5) * (BP (2 * N)).2| ≤
      (40 * √5 * b * (|(a : ℝ)| + b) / ρ ^ 2) * ((2 * N + 1) * 256 ^ N * z ^ (N * N + 3 * N)) := by
  set n := 2 * N with hn
  have h1 := gamma1_bound n b hv
  have h2 := gamma2_bound n a b
  have hPn := Pn_le N
  rw [← hn] at hPn
  have hEb := Ebd_le n
  have hBn := Bn_le n
  have hs5 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha : 0 ≤ |(a : ℝ)| := abs_nonneg _
  have hP : (0 : ℝ) ≤ Pn n := Nat.cast_nonneg _
  have hE := Ebd_nonneg n
  have hB := (Bn_pos n).le
  have hρ2 : 0 < ρ ^ 2 := pow_pos rho_pos 2
  have hφ := goldenRatio_pos
  have hz := z_pos
  -- the exponent bookkeeping
  have e1 := SP_two_mul N
  have e2 := SW_two_mul n
  have hexp : 2 * SW n + 2 * (n * (n + 1)) = (SP N + SP N + 2 * SW n + (2 * SW n + n)) +
      (N * N + 3 * N) := by
    rw [hn] at e2 ⊢
    nlinarith
  calc _ ≤ (b * √5 * (√5 * Pn n * 2 ^ n) * (2 * Bn n / ρ ^ 2)) *
        ((|(a : ℝ)| + b) * √5 * (4 * (n + 1)) * (4 ^ n * φ ^ (2 * SW n)) * Pn n * Ebd n) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (40 * √5 * b * (|(a : ℝ)| + b) / ρ ^ 2) * (n + 1) * (8 ^ n) *
        ((Pn n * Pn n) * φ ^ (2 * SW n) * Ebd n * Bn n) := by
        have : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
        rw [show (8 : ℝ) ^ n = 2 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
        linear_combination (8 * √5 * b * (|(a : ℝ)| + b) * (n + 1) * 2 ^ n * 4 ^ n * Pn n * Pn n *
          φ ^ (2 * SW n) * Ebd n * Bn n / ρ ^ 2) * this
    _ ≤ (40 * √5 * b * (|(a : ℝ)| + b) / ρ ^ 2) * (n + 1) * (8 ^ n) *
        ((φ ^ SP N * φ ^ SP N) * φ ^ (2 * SW n) * (2 ^ n * φ ^ (2 * SW n + n)) *
          z ^ (2 * SW n + 2 * (n * (n + 1)))) := by
        gcongr
    _ = (40 * √5 * b * (|(a : ℝ)| + b) / ρ ^ 2) * ((n + 1) * 16 ^ n * z ^ (N * N + 3 * N)) := by
        have hφz : φ ^ SP N * φ ^ SP N * φ ^ (2 * SW n) * φ ^ (2 * SW n + n) *
            z ^ (SP N + SP N + 2 * SW n + (2 * SW n + n)) = 1 := by
          rw [← pow_add, ← pow_add, ← pow_add, ← mul_pow, phi_mul_z, one_pow]
        rw [hexp, pow_add z (SP N + SP N + 2 * SW n + (2 * SW n + n)),
          show (16 : ℝ) ^ n = 8 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
        linear_combination ((40 * √5 * b * (|(a : ℝ)| + b) / ρ ^ 2) * (n + 1) * 8 ^ n * 2 ^ n *
          z ^ (N * N + 3 * N)) * hφz
    _ = _ := by
        rw [hn, show (16 : ℝ) ^ (2 * N) = 256 ^ N by rw [pow_mul]; norm_num]
        push_cast; ring

lemma exists_good_N (K : ℝ) (hK : 0 ≤ K) :
    ∃ N : ℕ, 16 * ρ ^ (2 * N) ≤ ρ ^ 4 ∧ K * ((2 * N + 1) * 256 ^ N * z ^ (N * N + 3 * N)) < 1 := by
  have hz := z_pos
  have hr := rho_pos
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 1024 by norm_num) z_lt_one
  obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (3 * K + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ρ ^ 4 / 16 by positivity) rho_lt_one
  refine ⟨N0 + N1 + N2, ?_, ?_⟩
  · have : ρ ^ (2 * (N0 + N1 + N2)) ≤ ρ ^ N2 :=
      pow_le_pow_of_le_one hr.le rho_lt_one.le (by omega)
    linarith
  · set N := N0 + N1 + N2
    have hzN : z ^ N ≤ 1 / 1024 :=
      ((pow_le_pow_of_le_one hz.le z_lt_one.le (show N0 ≤ N by omega)).trans hN0.le)
    have h1 : z ^ (N * N + 3 * N) ≤ (z ^ N) ^ N := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one hz.le z_lt_one.le (by omega)
    have h2 : (256 : ℝ) ^ N * (z ^ N) ^ N ≤ (1 / 4) ^ N := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) N
    have h3 : (2 * (N : ℝ) + 1) ≤ 3 * 2 ^ N := by
      have : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
      have : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
      linarith
    have h4 : (1 / 2 : ℝ) ^ N ≤ (1 / 2) ^ N1 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)
    have h5 : (2 : ℝ) ^ N * (1 / 4) ^ N = (1 / 2) ^ N := by rw [← mul_pow]; norm_num
    calc K * ((2 * N + 1) * 256 ^ N * z ^ (N * N + 3 * N))
        ≤ K * ((3 * 2 ^ N) * ((1 / 4) ^ N)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK
          calc (2 * (N : ℝ) + 1) * 256 ^ N * z ^ (N * N + 3 * N)
              ≤ (3 * 2 ^ N) * (256 ^ N * (z ^ N) ^ N) := by
                rw [mul_assoc]
                exact mul_le_mul h3 (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
                  (by positivity)
            _ ≤ (3 * 2 ^ N) * ((1 / 4) ^ N) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 * K * (1 / 2) ^ N := by rw [← h5]; ring
      _ ≤ 3 * K * (1 / (3 * K + 1)) := by
          exact mul_le_mul_of_nonneg_left (h4.trans hN1.le) (by positivity)
      _ < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]; linarith

/-- **André-Jeannin's theorem**: `Σ 1/F_n` is irrational. -/
theorem fib_irrational : Irrational (∑' k, 1 / (Nat.fib k : ℝ)) := by
  rw [fib_sum_eq]
  rintro ⟨r, hr⟩
  set a : ℤ := r.num with ha
  set b : ℕ := r.den with hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast r.den_pos
  have hab : (b : ℝ) * (√5 * σ) = a := by
    rw [← hr, Rat.cast_def]; field_simp
    simp only [a, b]
  set K : ℝ := 40 * √5 * b * (|(a : ℝ)| + b) / ρ ^ 2 with hK
  have hK0 : 0 ≤ K := by
    have := rho_pos; have := abs_nonneg (a : ℝ); positivity
  obtain ⟨N, hv, hsmall⟩ := exists_good_N K hK0
  set n := 2 * N with hn
  set γ : ℝ × ℝ := MP n * ((a : ℝ × ℝ) * AP n) + ((b : ℝ × ℝ) * s5P) * BP n with hγdef
  have hγ : γ ∈ G := add_mem (mul_mem (MP_mem n) (mul_mem (_root_.intCast_mem G a) (AP_mem n)))
    (mul_mem (mul_mem (natCast_mem G b) s5P_mem) (BP_mem n))
  have hγ1 : γ.1 = b * √5 * (MP n).1 * Rn n := by
    simp only [γ, Prod.fst_add, Prod.fst_mul, Prod.fst_intCast, Prod.fst_natCast, s5P_fst]
    have hm := main_identity n
    linear_combination (-(b : ℝ) * √5) * hm - ((MP n).1 * (AP n).1) * hab
  have hγ2 : γ.2 = (MP n).2 * (a * (AP n).2) + (b * -√5) * (BP n).2 := by
    simp only [γ, Prod.snd_add, Prod.snd_mul, Prod.snd_intCast, Prod.snd_natCast, s5P_snd]
  have hlt : |γ.1 * γ.2| < 1 := by
    rw [abs_mul, hγ1, hγ2]
    exact (product_bound N a b hv).trans_lt hsmall
  have h0 := G_fst_eq_zero hγ hlt
  rw [hγ1] at h0
  have hR : Rn n ≠ 0 := abs_pos.1 (Rn_bounds n hv).1
  have hM : (MP n).1 ≠ 0 := by
    rw [MP_fst]
    refine mul_ne_zero (mul_ne_zero (by positivity) ?_) ?_
    · exact_mod_cast (Pn_pos n).ne'
    · exact prod_ne_zero_iff.2 fun l _ => one_sub_zq_ne l
  have h5 : (0 : ℝ) < √5 := by positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb0.ne' h5.ne') hM) hR h0

end Erdos267FibInv

namespace Erdos267

/--
The sum $\sum_n \frac 1 {F_{n}}$ itself was proved to be irrational by André-Jeannin.

Ref: André-Jeannin, Richard, _Irrationalité de la somme des inverses de certaines suites récurrentes_.
-/
theorem erdos_267.variants.fibonacci_inverse_sum :
    Irrational <| ∑' k, 1 / (Nat.fib k) := by
  exact Erdos267FibInv.fib_irrational

end Erdos267
