module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

/-!
# Erdős Problem 305 — Prime Lower Bound

If `p` is prime, then `Dmax p ≫ p * log p`.

Proof outline:
1. Every rational `a / b` with `0 ≤ a < b` admits an Egyptian fraction representation by
   distinct positive integers (greedy Fibonacci–Sylvester algorithm), so the set defining
   `D a p` is nonempty.
2. For a prime `p ≥ 3`, let `m = Nat.log 2 (p - 2)`. The subset sums
   `∑ j ∈ J, (j : ZMod p)⁻¹` over `J ⊆ [1, m]` occupy at most `2^m ≤ p - 2 < p - 1`
   residues in `ZMod p`, so some `a ∈ [1, p)` avoids all of them.
3. Any Egyptian representation of `a / p` with maximum denominator `B < p * (m + 1)` splits
   into denominators coprime to `p` and multiples `p * j` with `j ∈ J ⊆ [1, m]`. Clearing
   denominators in `ℕ` and reducing mod `p` forces `∑ j ∈ J, (j : ZMod p)⁻¹ = (a : ZMod p)`,
   contradiction. Hence `Dmax p ≥ D a p ≥ p * (m + 1)`.
4. Since `p ≤ (p - 1)^2` and `p - 1 ≤ 2^(m + 1)`, we obtain
   `(1 / (2 * log 2)) * p * log p ≤ p * (m + 1) ≤ Dmax p`.
-/

@[expose] public section


open Filter Real

namespace Erdos305

/--
`D a b` is the minimal value of $n_k$ such that there exist integers $1\leq n_1<\cdots <n_k$ with
$\frac{a}{b}=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$.
-/
noncomputable def D (a b : ℕ) : ℕ :=
  sInf {B | ∃ E : Finset ℕ, 0 ∉ E ∧ (∀ n ∈ E, n ≤ B) ∧
    ∑ n ∈ E, (1 : ℚ) / n = a / b}

/-- $D(b)=\max_{1\leq a<b}D(a,b)$. -/
noncomputable def Dmax (b : ℕ) : ℕ := (Finset.Ico 1 b).sup fun a ↦ D a b

private lemma exists_egyptian_aux :
    ∀ a : ℕ, ∀ b : ℕ, a < b →
      ∃ E : Finset ℕ, (∀ n ∈ E, 0 < n ∧ b ≤ a * n) ∧ ∑ n ∈ E, (1 : ℚ) / n = a / b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨∅, by simp, by simp⟩
    · set N : ℕ := (b + a - 1) / a with hN_def
      have hdiv : a * N + (b + a - 1) % a = b + a - 1 := Nat.div_add_mod (b + a - 1) a
      have hmod : (b + a - 1) % a < a := Nat.mod_lt (b + a - 1) ha
      have hN_ge : b ≤ a * N := by omega
      have hN_lt : a * N < b + a := by omega
      have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hN_ge
        omega
      set a' : ℕ := a * N - b
      set b' : ℕ := b * N
      have ha'_lt : a' < a := by omega
      have hb_le_b' : b ≤ b' := Nat.le_mul_of_pos_right b hN_pos
      have ha'_lt_b' : a' < b' := lt_of_lt_of_le (lt_trans ha'_lt hab) hb_le_b'
      obtain ⟨E', hE'_prop, hE'_sum⟩ := ih a' ha'_lt b' ha'_lt_b'
      have hN_not_mem : N ∉ E' := by
        intro hmem
        have hle := (hE'_prop N hmem).2
        have hlt : a' * N < b * N := Nat.mul_lt_mul_of_pos_right (lt_trans ha'_lt hab) hN_pos
        omega
      refine ⟨insert N E', ?_, ?_⟩
      · intro n hn
        rcases Finset.mem_insert.mp hn with rfl | hn'
        · exact ⟨hN_pos, hN_ge⟩
        · obtain ⟨hn_pos, hle⟩ := hE'_prop n hn'
          refine ⟨hn_pos, ?_⟩
          have ha'_le : a' ≤ a := Nat.le_of_lt ha'_lt
          exact le_trans hb_le_b' (le_trans hle (Nat.mul_le_mul_right n ha'_le))
      · rw [Finset.sum_insert hN_not_mem, hE'_sum]
        have ha'_cast : (a' : ℚ) = (a : ℚ) * (N : ℚ) - (b : ℚ) := by
          dsimp [a']
          rw [Nat.cast_sub hN_ge, Nat.cast_mul]
        have hb'_cast : (b' : ℚ) = (b : ℚ) * (N : ℚ) := by
          dsimp [b']
          rw [Nat.cast_mul]
        have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
        have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [ha'_cast, hb'_cast]
        field_simp
        ring

private lemma egyptian_set_nonempty {a b : ℕ} (hab : a < b) :
    {B | ∃ E : Finset ℕ, 0 ∉ E ∧ (∀ n ∈ E, n ≤ B) ∧
      ∑ n ∈ E, (1 : ℚ) / n = a / b}.Nonempty := by
  obtain ⟨E, hE_prop, hE_sum⟩ := exists_egyptian_aux a b hab
  refine ⟨E.sup id, E, ?_, ?_, hE_sum⟩
  · intro h0
    exact Nat.lt_irrefl 0 (hE_prop 0 h0).1
  · intro n hn
    exact Finset.le_sup (f := id) hn

private lemma exists_residue_not_subset_sum {p : ℕ} (hp3 : 3 ≤ p) :
    ∃ a ∈ Finset.Ico 1 p,
      ∀ J ⊆ Finset.Icc 1 (Nat.log 2 (p - 2)),
        ∑ j ∈ J, ((j : ZMod p)⁻¹) ≠ (a : ZMod p) := by
  set m : ℕ := Nat.log 2 (p - 2)
  set f : Finset ℕ → ZMod p := fun J ↦ ∑ j ∈ J, ((j : ZMod p)⁻¹)
  set S : Finset (ZMod p) := (Finset.Icc 1 m).powerset.image f
  set T : Finset (ZMod p) := (Finset.Ico 1 p).image (fun a : ℕ ↦ (a : ZMod p))
  have hS_card : S.card ≤ 2 ^ m := by
    calc S.card ≤ (Finset.Icc 1 m).powerset.card := Finset.card_image_le
      _ = 2 ^ (Finset.Icc 1 m).card := Finset.card_powerset _
      _ = 2 ^ m := by simp
  have h2m_lt : 2 ^ m < p - 1 := by
    have hle : 2 ^ m ≤ p - 2 := Nat.pow_log_le_self 2 (by omega)
    omega
  have hT_card : T.card = p - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro x hx y hy hxy
      simp only [Finset.coe_Ico, Set.mem_Ico] at hx hy
      have hmod : x % p = y % p := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
      rwa [Nat.mod_eq_of_lt hx.2, Nat.mod_eq_of_lt hy.2] at hmod
  have hlt : S.card < T.card := by omega
  obtain ⟨x, hxT, hxS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨a, ha_mem, rfl⟩ := Finset.mem_image.mp hxT
  refine ⟨a, ha_mem, fun J hJ heq ↦ hxS ?_⟩
  exact Finset.mem_image.mpr ⟨J, Finset.mem_powerset.mpr hJ, heq⟩

private lemma bound_of_egyptian_rep {p a B : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha_not : ∀ J ⊆ Finset.Icc 1 (Nat.log 2 (p - 2)),
      ∑ j ∈ J, ((j : ZMod p)⁻¹) ≠ (a : ZMod p))
    {E : Finset ℕ} (h0 : 0 ∉ E) (hB : ∀ n ∈ E, n ≤ B)
    (hsum : ∑ n ∈ E, (1 : ℚ) / n = a / p) :
    p * (Nat.log 2 (p - 2) + 1) ≤ B := by
  have : Fact p.Prime := ⟨hp⟩
  set m : ℕ := Nat.log 2 (p - 2)
  have hm_lt_p : m < p := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m ≤ p - 2 := Nat.pow_log_le_self 2 (by omega)
    omega
  by_contra hlt
  have hlt : B < p * (m + 1) := Nat.lt_of_not_ge hlt
  set E₁ : Finset ℕ := E.filter (fun n ↦ ¬ p ∣ n)
  set E₂ : Finset ℕ := E.filter (fun n ↦ p ∣ n)
  set J : Finset ℕ := E₂.image (fun n ↦ n / p)
  have hsplit : ∑ n ∈ E₂, (1 : ℚ) / n + ∑ n ∈ E₁, (1 : ℚ) / n = a / p := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum]
  have hJ_sub : J ⊆ Finset.Icc 1 m := by
    intro j hj
    obtain ⟨n, hnE₂, rfl⟩ := Finset.mem_image.mp hj
    have hnE : n ∈ E := (Finset.mem_filter.mp hnE₂).1
    have hdvd : p ∣ n := (Finset.mem_filter.mp hnE₂).2
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
    have hn_ne : n ≠ 0 := fun h ↦ h0 (h ▸ hnE)
    have hj_pos : 1 ≤ n / p := Nat.pos_of_ne_zero fun h0' ↦ by
      rw [h0', mul_zero] at hmul
      exact hn_ne hmul.symm
    have hn_lt : n < p * (m + 1) := lt_of_le_of_lt (hB n hnE) hlt
    have hj_le : n / p ≤ m := by
      have : p * (n / p) < p * (m + 1) := by omega
      have : n / p < m + 1 := Nat.lt_of_mul_lt_mul_left this
      omega
    exact Finset.mem_Icc.mpr ⟨hj_pos, hj_le⟩
  have hE₂_sum : ∑ n ∈ E₂, (1 : ℚ) / n = (1 / (p : ℚ)) * ∑ j ∈ J, (1 : ℚ) / j := by
    have hinj : Set.InjOn (fun n ↦ n / p) (E₂ : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hdx : p ∣ x := (Finset.mem_filter.mp hx).2
      have hdy : p ∣ y := (Finset.mem_filter.mp hy).2
      rw [← Nat.mul_div_cancel' hdx, ← Nat.mul_div_cancel' hdy, hxy]
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hdvd : p ∣ n := (Finset.mem_filter.mp hn).2
    have hmul : (n : ℚ) = (p : ℚ) * ((n / p : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    rw [hmul]
    ring
  set P₁ : ℕ := ∏ n ∈ E₁, n
  set P₂ : ℕ := ∏ j ∈ J, j
  set P : ℕ := P₁ * P₂
  have hp_not_dvd_P₁ : ¬ p ∣ P₁ := by
    intro h
    obtain ⟨n, hnE₁, hdn⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact (Finset.mem_filter.mp hnE₁).2 hdn
  have hp_not_dvd_P₂ : ¬ p ∣ P₂ := by
    intro h
    obtain ⟨j, hjJ, hdj⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have hj_mem := Finset.mem_Icc.mp (hJ_sub hjJ)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hj_mem.2 hm_lt_p) hdj
  have hp_not_dvd_P : ¬ p ∣ P := by
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp_not_dvd_P₁ h1
    · exact hp_not_dvd_P₂ h2
  have hp_ne_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hQ_eq : ((∑ j ∈ J, P / j + p * ∑ n ∈ E₁, P / n : ℕ) : ℚ) = ((a * P : ℕ) : ℚ) := by
    have hmul_eq :
        ((1 / (p : ℚ)) * (∑ j ∈ J, (1 : ℚ) / j) + ∑ n ∈ E₁, (1 : ℚ) / n) * ((p : ℚ) * (P : ℚ)) =
          ((a : ℚ) / (p : ℚ)) * ((p : ℚ) * (P : ℚ)) := by
      rw [← hE₂_sum, hsplit]
    have hrhs : ((a : ℚ) / (p : ℚ)) * ((p : ℚ) * (P : ℚ)) = ((a * P : ℕ) : ℚ) := by
      calc ((a : ℚ) / (p : ℚ)) * ((p : ℚ) * (P : ℚ))
          = (a : ℚ) * (P : ℚ) := by field_simp
        _ = ((a * P : ℕ) : ℚ) := (Nat.cast_mul a P).symm
    have hterm1 : (1 / (p : ℚ)) * (∑ j ∈ J, (1 : ℚ) / j) * ((p : ℚ) * (P : ℚ)) =
        ((∑ j ∈ J, P / j : ℕ) : ℚ) := by
      have hcancel : (1 / (p : ℚ)) * (∑ j ∈ J, (1 : ℚ) / j) * ((p : ℚ) * (P : ℚ)) =
          ∑ j ∈ J, (P : ℚ) / (j : ℚ) := by
        rw [show (1 / (p : ℚ)) * (∑ j ∈ J, (1 : ℚ) / j) * ((p : ℚ) * (P : ℚ)) =
            ((1 / (p : ℚ)) * (p : ℚ)) * ((∑ j ∈ J, (1 : ℚ) / j) * (P : ℚ)) by ring]
        rw [one_div_mul_cancel hp_ne_q, one_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcancel, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hdvd : j ∣ P := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) P₁
      have hj_ne : (j : ℚ) ≠ 0 := by
        have := (Finset.mem_Icc.mp (hJ_sub hj)).1
        exact Nat.cast_ne_zero.mpr (by omega)
      exact (Nat.cast_div hdvd hj_ne).symm
    have hterm2 : (∑ n ∈ E₁, (1 : ℚ) / n) * ((p : ℚ) * (P : ℚ)) =
        ((p * ∑ n ∈ E₁, P / n : ℕ) : ℚ) := by
      rw [Nat.cast_mul p _, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hdvd : n ∣ P := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hn) P₂
      have hn_ne : (n : ℚ) ≠ 0 := by
        have hnE : n ∈ E := (Finset.mem_filter.mp hn).1
        exact Nat.cast_ne_zero.mpr (fun h ↦ h0 (h ▸ hnE))
      rw [Nat.cast_div hdvd hn_ne]
      ring
    rw [add_mul, hterm1, hterm2, hrhs] at hmul_eq
    simpa only [Nat.cast_add] using hmul_eq
  have hN_eq : ∑ j ∈ J, P / j + p * ∑ n ∈ E₁, P / n = a * P := Nat.cast_injective hQ_eq
  have hZ_eq : (∑ j ∈ J, ((P / j : ℕ) : ZMod p)) = (a : ZMod p) * (P : ZMod p) := by
    have h := congrArg (fun x : ℕ ↦ (x : ZMod p)) hN_eq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, ZMod.natCast_self, zero_mul, add_zero] at h
    exact h
  have hZ_term : ∀ j ∈ J, ((P / j : ℕ) : ZMod p) = (P : ZMod p) * ((j : ZMod p)⁻¹) := by
    intro j hj
    have hdvd : j ∣ P := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) P₁
    have hmul : (j : ZMod p) * ((P / j : ℕ) : ZMod p) = (P : ZMod p) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    have hj_mem := Finset.mem_Icc.mp (hJ_sub hj)
    have hj_not_dvd : ¬ p ∣ j :=
      Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hj_mem.2 hm_lt_p)
    have hj_ne : (j : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    calc ((P / j : ℕ) : ZMod p)
        = ((j : ZMod p)⁻¹) * ((j : ZMod p) * ((P / j : ℕ) : ZMod p)) := by
            rw [inv_mul_cancel_left₀ hj_ne]
      _ = ((j : ZMod p)⁻¹) * (P : ZMod p) := by rw [hmul]
      _ = (P : ZMod p) * ((j : ZMod p)⁻¹) := mul_comm _ _
  have hP_ne : (P : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hfinal : (P : ZMod p) * (∑ j ∈ J, ((j : ZMod p)⁻¹)) = (P : ZMod p) * (a : ZMod p) := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl hZ_term, hZ_eq, mul_comm]
  exact ha_not J hJ_sub (mul_left_cancel₀ hP_ne hfinal)

/-- If $b=p$ is a prime then $D(p) \gg p\log p$. -/
theorem erdos_305.variants.prime_lower_bound : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ p : ℕ in atTop, p.Prime → c * p * log p ≤ Dmax p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (2 * Real.log 2), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨3, fun p hp3 hp ↦ ?_⟩
  set m : ℕ := Nat.log 2 (p - 2)
  obtain ⟨a, ha_mem, ha_not⟩ := exists_residue_not_subset_sum hp3
  have ha_lt : a < p := (Finset.mem_Ico.mp ha_mem).2
  have hD_ge : p * (m + 1) ≤ D a p := by
    unfold D
    refine le_csInf (egyptian_set_nonempty ha_lt) ?_
    rintro B ⟨E, h0, hB, hsum⟩
    exact bound_of_egyptian_rep hp hp3 ha_not h0 hB hsum
  have hDmax_ge : p * (m + 1) ≤ Dmax p :=
    le_trans hD_ge (Finset.le_sup (f := fun a ↦ D a p) ha_mem)
  have hDmax_real : (p : ℝ) * ((m : ℝ) + 1) ≤ (Dmax p : ℝ) := by
    exact_mod_cast hDmax_ge
  have hp_le_sq : p ≤ (p - 1) ^ 2 := by
    have h1 : 2 ≤ p - 1 := by omega
    have h2 : p ≤ 2 * (p - 1) := by omega
    have h3 : 2 * (p - 1) ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right (p - 1) h1
    simpa [sq] using le_trans h2 h3
  have hp1_le_pow : p - 1 ≤ 2 ^ (m + 1) := by
    have hlt : p - 2 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 2)
    omega
  have hlog_p : Real.log (p : ℝ) ≤ (2 * Real.log 2) * ((m : ℝ) + 1) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < p - 1 by omega)
    have h1 : Real.log (p : ℝ) ≤ Real.log (((p - 1 : ℕ) : ℝ) ^ 2) :=
      Real.log_le_log hp_pos (by exact_mod_cast hp_le_sq)
    have h2 : Real.log ((p - 1 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (m + 1)) :=
      Real.log_le_log hp1_pos (by exact_mod_cast hp1_le_pow)
    rw [Real.log_pow] at h1 h2
    push_cast at h1 h2
    linarith
  have hstep : 1 / (2 * Real.log 2) * (p : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) * ((m : ℝ) + 1) := by
    have h2log2_pos : 0 < 2 * Real.log 2 := by positivity
    rw [show 1 / (2 * Real.log 2) * (p : ℝ) * Real.log (p : ℝ) =
        (p : ℝ) * (Real.log (p : ℝ) / (2 * Real.log 2)) by ring]
    gcongr
    exact (div_le_iff₀ h2log2_pos).mpr (by linarith)
  exact le_trans hstep hDmax_real

end Erdos305
