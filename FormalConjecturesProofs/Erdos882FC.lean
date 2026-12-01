module

public import Mathlib.Combinatorics.Colex
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Erdos882

def IsSubsetSumAntichain (A : Finset ℕ) : Prop :=
  ∀ S₁ ⊆ A, ∀ S₂ ⊆ A, S₁.Nonempty → S₂.Nonempty → S₁ ≠ S₂ →
    ¬ (∑ a ∈ S₁, a) ∣ (∑ a ∈ S₂, a)

noncomputable def maxAntichainCard (n : ℕ) : ℕ :=
  sSup {k | ∃ A ⊆ Finset.Icc 1 n, IsSubsetSumAntichain A ∧ A.card = k}

/-! ### Binary digit sum -/

/-- Number of ones in the binary expansion of `x`. -/
def pop (x : ℕ) : ℕ := x.bitIndices.length

lemma pop_two_mul (x : ℕ) : pop (2 * x) = pop x := by
  simp [pop]

lemma pop_two_mul_add_one (x : ℕ) : pop (2 * x + 1) = pop x + 1 := by
  simp [pop]

lemma pop_eq (x : ℕ) : pop x = x % 2 + pop (x / 2) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' x
  · rw [pop_two_mul, show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega, zero_add]
  · rw [pop_two_mul_add_one, show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 1) % 2 = 1 by omega, add_comm]

lemma pop_le_self (x : ℕ) : pop x ≤ x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [pop]
    · rw [pop_eq]
      have := ih (x / 2) (by omega)
      omega

lemma pop_lt_self {q : ℕ} (hq : 2 ≤ q) : pop q < q := by
  rw [pop_eq]
  have := pop_le_self (q / 2)
  omega

lemma pop_add_le : ∀ n x y : ℕ, x + y = n → pop (x + y) ≤ pop x + pop y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hxy
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx; subst hy; simp
    · rw [pop_eq (x + y), pop_eq x, pop_eq y]
      by_cases hc : x % 2 = 1 ∧ y % 2 = 1
      · have e1 : (x + y) % 2 = 0 := by omega
        have e2 : (x + y) / 2 = (x / 2 + y / 2) + 1 := by omega
        have h1 := ih ((x / 2 + y / 2) + 1) (by omega) (x / 2 + y / 2) 1 rfl
        have h2 := ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
        have h3 : pop 1 = 1 := by simp [pop]
        rw [e1, e2]; omega
      · have e1 : (x + y) % 2 = x % 2 + y % 2 := by omega
        have e2 : (x + y) / 2 = x / 2 + y / 2 := by omega
        have h2 := ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
        rw [e1, e2]; omega

lemma pop_mul_two_pow (q i : ℕ) : pop (q * 2 ^ i) = pop q := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ← mul_assoc, mul_comm _ 2, pop_two_mul, ih]

lemma pop_sum_le (s : Finset ℕ) (f : ℕ → ℕ) : pop (∑ i ∈ s, f i) ≤ ∑ i ∈ s, pop (f i) := by
  refine Finset.induction_on s ?_ ?_
  · simp [pop]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := pop_add_le _ (f a) (∑ i ∈ s, f i) rfl
    omega

lemma pop_sum_two_pow (s : Finset ℕ) : pop (∑ i ∈ s, 2 ^ i) = s.card := by
  unfold pop
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup,
    Finset.toFinset_bitIndices_sum_two_pow]

lemma pop_mul_sum_le (q : ℕ) (s : Finset ℕ) : pop (q * ∑ i ∈ s, 2 ^ i) ≤ s.card * pop q := by
  rw [Finset.mul_sum]
  refine (pop_sum_le s _).trans ?_
  simp only [pop_mul_two_pow, Finset.sum_const, smul_eq_mul, le_refl]

/-! ### Arithmetic core of Sándor's construction -/

lemma euclid {M a b c d : ℕ} (hb : b < M) (hd : d < M) (h : M * a + b = M * c + d) :
    a = c ∧ b = d := by
  have hM : 0 < M := by omega
  have h1 : (M * a + b) / M = (M * c + d) / M := by rw [h]
  have h2 : (M * a + b) % M = (M * c + d) % M := by rw [h]
  rw [Nat.mul_add_div hM, Nat.mul_add_div hM, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd] at h1
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at h2
  omega

lemma key_arith (m q c₁ c₂ r₁ r₂ : ℕ) (hm : 0 < m) (hr₁ : r₁ < 2 ^ m) (hr₂ : r₂ < 2 ^ m)
    (hc₁ : 1 ≤ c₁) (hc₂ : c₂ ≤ m)
    (hq : c₂ * (m * 2 ^ m) + r₂ = (c₁ * (m * 2 ^ m) + r₁) * q) :
    c₂ = q * c₁ ∧ r₂ = q * r₁ ∧ q ≤ m := by
  have hpow : 2 ^ m ≤ m * 2 ^ m := Nat.le_mul_of_pos_left _ hm
  have hMle : m * 2 ^ m ≤ c₁ * (m * 2 ^ m) + r₁ := by
    have := Nat.mul_le_mul_right (m * 2 ^ m) hc₁
    rw [one_mul] at this; omega
  have hq_le : q ≤ m := by
    have h1 : m * 2 ^ m * q ≤ (c₁ * (m * 2 ^ m) + r₁) * q := Nat.mul_le_mul_right q hMle
    have h2 : c₂ * (m * 2 ^ m) ≤ m * (m * 2 ^ m) := Nat.mul_le_mul_right _ hc₂
    have h3 : m * 2 ^ m * q < m * 2 ^ m * (m + 1) := by
      rw [mul_add, mul_one, mul_comm (m * 2 ^ m) m]; omega
    have := Nat.lt_of_mul_lt_mul_left h3
    omega
  have hqr : q * r₁ < m * 2 ^ m :=
    calc q * r₁ ≤ m * r₁ := Nat.mul_le_mul_right r₁ hq_le
      _ < m * 2 ^ m := Nat.mul_lt_mul_of_pos_left hr₁ hm
  have hq' : m * 2 ^ m * c₂ + r₂ = m * 2 ^ m * (q * c₁) + q * r₁ := by
    rw [mul_comm (m * 2 ^ m) c₂, hq]; ring
  obtain ⟨h1, h2⟩ := euclid (lt_of_lt_of_le hr₂ hpow) hqr hq'
  exact ⟨h1, h2, hq_le⟩

lemma key {m : ℕ} (I₁ I₂ : Finset ℕ) (h₁ : I₁ ⊆ range m) (h₂ : I₂ ⊆ range m)
    (hn₁ : I₁.Nonempty) (hn₂ : I₂.Nonempty) (hne : I₁ ≠ I₂) :
    ¬ (I₁.card * (m * 2 ^ m) + ∑ i ∈ I₁, 2 ^ i) ∣
      (I₂.card * (m * 2 ^ m) + ∑ i ∈ I₂, 2 ^ i) := by
  have hm : 0 < m := by
    obtain ⟨i, hi⟩ := hn₁
    have := Finset.mem_range.mp (h₁ hi); omega
  have hr₁ : ∑ i ∈ I₁, 2 ^ i < 2 ^ m :=
    Nat.geomSum_lt le_rfl (fun k hk => Finset.mem_range.mp (h₁ hk))
  have hr₂ : ∑ i ∈ I₂, 2 ^ i < 2 ^ m :=
    Nat.geomSum_lt le_rfl (fun k hk => Finset.mem_range.mp (h₂ hk))
  have hc₁ : 1 ≤ I₁.card := Finset.card_pos.mpr hn₁
  have hc₂pos : 1 ≤ I₂.card := Finset.card_pos.mpr hn₂
  have hc₂ : I₂.card ≤ m := by simpa using Finset.card_le_card h₂
  rintro ⟨q, hq⟩
  obtain ⟨hc, hr, -⟩ := key_arith m q _ _ _ _ hm hr₁ hr₂ hc₁ hc₂ hq
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    · rw [zero_mul] at hc; omega
    · rw [one_mul] at hr
      exact hne (Finset.geomSum_injective le_rfl hr).symm
  · have h1 := pop_mul_sum_le q I₁
    have h2 := pop_lt_self hq2
    have h3 : I₁.card * pop q < I₁.card * q := Nat.mul_lt_mul_of_pos_left h2 hc₁
    rw [← hr, pop_sum_two_pow, hc] at h1
    have := Nat.mul_comm q I₁.card
    omega

/-! ### Sándor's set -/

/-- `B m = {2 ^ i + m * 2 ^ m : i < m}`. -/
def B (m : ℕ) : Finset ℕ := (Finset.range m).image (fun i => 2 ^ i + m * 2 ^ m)

lemma g_inj (m : ℕ) : Function.Injective (fun i : ℕ => 2 ^ i + m * 2 ^ m) := by
  intro a b h
  have h' : 2 ^ a = 2 ^ b := by simp only at h; omega
  exact Nat.pow_right_injective le_rfl h'

lemma sum_B (m : ℕ) (I : Finset ℕ) :
    ∑ a ∈ I.image (fun i => 2 ^ i + m * 2 ^ m), a = I.card * (m * 2 ^ m) + ∑ i ∈ I, 2 ^ i := by
  rw [Finset.sum_image (fun a _ b _ h => g_inj m h), Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, add_comm]

lemma B_antichain (m : ℕ) : IsSubsetSumAntichain (B m) := by
  intro S₁ hS₁ S₂ hS₂ hn₁ hn₂ hne
  unfold B at hS₁ hS₂
  obtain ⟨I₁, hI₁, rfl⟩ := Finset.subset_image_iff.mp hS₁
  obtain ⟨I₂, hI₂, rfl⟩ := Finset.subset_image_iff.mp hS₂
  rw [sum_B, sum_B]
  refine key I₁ I₂ hI₁ hI₂ (Finset.image_nonempty.mp hn₁) (Finset.image_nonempty.mp hn₂) ?_
  rintro rfl
  exact hne rfl

lemma B_card (m : ℕ) : (B m).card = m := by
  unfold B
  rw [Finset.card_image_of_injective _ (g_inj m), Finset.card_range]

lemma B_subset (m n : ℕ) (h : (m + 1) * 2 ^ m ≤ n) : B m ⊆ Finset.Icc 1 n := by
  intro x hx
  unfold B at hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' := Finset.mem_range.mp hi
  have h1 : 2 ^ i < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hi'
  have h2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have h3 : (m + 1) * 2 ^ m = m * 2 ^ m + 2 ^ m := by ring
  rw [Finset.mem_Icc]
  constructor <;> omega

/-! ### The extremal set -/

lemma bdd (n : ℕ) :
    BddAbove {k | ∃ A ⊆ Finset.Icc 1 n, IsSubsetSumAntichain A ∧ A.card = k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨A, hA, -, rfl⟩
  simpa using Finset.card_le_card hA

lemma set_nonempty (n : ℕ) :
    {k | ∃ A ⊆ Finset.Icc 1 n, IsSubsetSumAntichain A ∧ A.card = k}.Nonempty := by
  refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
  intro S₁ h₁ S₂ h₂ hn₁ hn₂ hne
  rw [Finset.subset_empty.mp h₁] at hn₁
  exact absurd hn₁ Finset.not_nonempty_empty

lemma le_max_of (m n : ℕ) (h : (m + 1) * 2 ^ m ≤ n) : m ≤ maxAntichainCard n :=
  le_csSup (bdd n) ⟨B m, B_subset m n h, B_antichain m, B_card m⟩

lemma two_pow_card_le (n : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n)
    (hAC : IsSubsetSumAntichain A) : 2 ^ A.card ≤ A.card * n + 1 := by
  have hcard : (A.powerset.erase ∅).card = 2 ^ A.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset A), Finset.card_powerset]
  have hle : (A.powerset.erase ∅).card ≤ (Finset.Icc 1 (A.card * n)).card := by
    refine Finset.card_le_card_of_injOn (fun S => ∑ a ∈ S, a) ?_ ?_
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset] at hS
      obtain ⟨hne, hSA⟩ := hS
      rw [Finset.mem_coe, Finset.mem_Icc]
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hA (hSA ha))).1
      show 1 ≤ ∑ a ∈ S, a ∧ ∑ a ∈ S, a ≤ A.card * n
      constructor
      · exact ha1.trans (Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) ha)
      · calc ∑ a ∈ S, a ≤ S.card • n :=
              Finset.sum_le_card_nsmul S _ n (fun x hx => (Finset.mem_Icc.mp (hA (hSA hx))).2)
          _ = S.card * n := smul_eq_mul _ _
          _ ≤ A.card * n := Nat.mul_le_mul_right n (Finset.card_le_card hSA)
    · intro S₁ h₁ S₂ h₂ heq
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset] at h₁ h₂
      have heq' : ∑ a ∈ S₁, a = ∑ a ∈ S₂, a := heq
      by_contra hne
      exact hAC S₁ h₁.2 S₂ h₂.2 (Finset.nonempty_iff_ne_empty.mpr h₁.1)
        (Finset.nonempty_iff_ne_empty.mpr h₂.1) hne ⟨1, by rw [heq', mul_one]⟩
  rw [hcard, Nat.card_Icc] at hle
  have := Nat.one_le_two_pow (n := A.card)
  omega

lemma max_spec (n : ℕ) : 2 ^ maxAntichainCard n ≤ maxAntichainCard n * n + 1 := by
  obtain ⟨A, hA, hAC, hcard⟩ := Nat.sSup_mem (set_nonempty n) (bdd n)
  have := two_pow_card_le n A hA hAC
  unfold maxAntichainCard
  rw [← hcard]
  exact this

/-! ### Real-variable estimates -/

lemma succ_le_two_pow_half (k : ℕ) : k + 1 ≤ 2 ^ (k / 2 + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> norm_num
    · have h := ih (k - 2) (by omega)
      have e : k / 2 + 1 = (k - 2) / 2 + 1 + 1 := by omega
      rw [e, pow_succ, pow_succ]
      rw [pow_succ] at h
      have : 1 ≤ 2 ^ ((k - 2) / 2) := Nat.one_le_two_pow
      omega

lemma upper_nat (n k : ℕ) (hn : 1 ≤ n) (h : 2 ^ k ≤ k * n + 1) :
    2 ^ (k - (k / 2 + 1)) ≤ n := by
  have h1 : 2 ^ k ≤ 2 ^ (k / 2 + 1) * n := by
    calc 2 ^ k ≤ k * n + 1 := h
      _ ≤ (k + 1) * n := by rw [add_one_mul]; omega
      _ ≤ 2 ^ (k / 2 + 1) * n := Nat.mul_le_mul_right n (succ_le_two_pow_half k)
  rcases le_or_gt (k / 2 + 1) k with hk | hk
  · have e : 2 ^ k = 2 ^ (k / 2 + 1) * 2 ^ (k - (k / 2 + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [e] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  · rw [show k - (k / 2 + 1) = 0 by omega, pow_zero]; exact hn

lemma one_le_of_logb (n : ℕ) (h : 4 ≤ Real.logb 2 (n : ℝ)) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [Nat.cast_zero, Real.logb_zero] at h; linarith
  · exact hpos

lemma upper_real (n : ℕ) (hL4 : 4 ≤ Real.logb 2 (n : ℝ)) :
    (maxAntichainCard n : ℝ) ≤ Real.logb 2 (n : ℝ) + 2 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  have hn1 : 1 ≤ n := one_le_of_logb n hL4
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hspec := max_spec n
  generalize maxAntichainCard n = k at hspec ⊢
  obtain ⟨L, hLdef⟩ : ∃ L, Real.logb 2 (n : ℝ) = L := ⟨_, rfl⟩
  rw [hLdef] at hL4 ⊢
  have hLpos : 0 < L := by linarith
  -- step 1: a crude bound `k ≤ 2 L + 3`
  have hj := upper_nat n k hn1 hspec
  obtain ⟨j, hjdef⟩ : ∃ j, k - (k / 2 + 1) = j := ⟨_, rfl⟩
  rw [hjdef] at hj
  have hjL : (j : ℝ) ≤ L := by
    rw [← hLdef, Real.le_logb_iff_rpow_le one_lt_two hnpos, Real.rpow_natCast]
    exact_mod_cast hj
  have hkj : k ≤ 2 * j + 3 := by omega
  have hk1 : (k : ℝ) ≤ 2 * L + 3 := by
    have : (k : ℝ) ≤ 2 * (j : ℝ) + 3 := by exact_mod_cast hkj
    linarith
  -- step 2: `k ≤ L + logb 2 (k + 1)`
  have h2 : 2 ^ k ≤ (k + 1) * n := by
    calc 2 ^ k ≤ k * n + 1 := hspec
      _ ≤ (k + 1) * n := by rw [add_one_mul]; omega
  have hreal : (2 : ℝ) ^ k ≤ ((k : ℝ) + 1) * n := by exact_mod_cast h2
  have hlog := (Real.logb_le_logb one_lt_two (by positivity)
    (mul_pos (by positivity) hnpos)).mpr hreal
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
    Real.logb_mul (by positivity) hnpos.ne', hLdef] at hlog
  -- step 3: `k + 1 ≤ L ^ 2`
  have h4L : 4 * L ≤ L * L := mul_le_mul_of_nonneg_right hL4 hLpos.le
  have hkL : (k : ℝ) + 1 ≤ L * L := by linarith
  have hlog2 : Real.logb 2 ((k : ℝ) + 1) ≤ 2 * Real.logb 2 L := by
    calc Real.logb 2 ((k : ℝ) + 1) ≤ Real.logb 2 (L * L) :=
          (Real.logb_le_logb one_lt_two (by positivity) (by positivity)).mpr hkL
      _ = 2 * Real.logb 2 L := by rw [Real.logb_mul hLpos.ne' hLpos.ne']; ring
  linarith

lemma lower_real (n : ℕ) (hL4 : 4 ≤ Real.logb 2 (n : ℝ)) :
    Real.logb 2 (n : ℝ) - Real.logb 2 (Real.logb 2 (n : ℝ)) - 2 ≤ (maxAntichainCard n : ℝ) := by
  have hn1 : 1 ≤ n := one_le_of_logb n hL4
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨L, hLdef⟩ : ∃ L, Real.logb 2 (n : ℝ) = L := ⟨_, rfl⟩
  rw [hLdef] at hL4 ⊢
  have hLpos : 0 < L := by linarith
  have hlogL : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by linarith)
  obtain ⟨x, hx⟩ : ∃ x, L - Real.logb 2 L - 1 = x := ⟨_, rfl⟩
  have hm := Nat.lt_floor_add_one x
  have hkey : (⌊x⌋₊ + 1) * 2 ^ ⌊x⌋₊ ≤ n := by
    rcases lt_or_ge x 0 with hneg | hpos
    · rw [Nat.floor_eq_zero.mpr (by linarith)]
      simpa using hn1
    · have hmx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hpos
      have hm1 : (⌊x⌋₊ : ℝ) + 1 ≤ L := by linarith
      have h1 : Real.logb 2 ((⌊x⌋₊ : ℝ) + 1) ≤ Real.logb 2 L :=
        (Real.logb_le_logb one_lt_two (by positivity) hLpos).mpr hm1
      have h2 : Real.logb 2 (((⌊x⌋₊ : ℝ) + 1) * 2 ^ ⌊x⌋₊) ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
          Real.logb_self_eq_one one_lt_two, mul_one, hLdef]
        linarith
      have h3 := (Real.logb_le_logb one_lt_two (by positivity) hnpos).mp h2
      exact_mod_cast h3
  have hle := le_max_of _ n hkey
  have hcast : ((⌊x⌋₊ : ℕ) : ℝ) ≤ (maxAntichainCard n : ℝ) := by exact_mod_cast hle
  linarith

lemma lower_ratio (n : ℕ) (hL4 : 4 ≤ Real.logb 2 (n : ℝ)) :
    1 - (Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) + 2 / Real.logb 2 (n : ℝ)) ≤
      (maxAntichainCard n : ℝ) / Real.logb 2 (n : ℝ) := by
  have h := lower_real n hL4
  generalize Real.logb 2 (n : ℝ) = L at hL4 h ⊢
  have hLpos : 0 < L := by linarith
  rw [le_div_iff₀ hLpos, sub_mul, add_mul, div_mul_cancel₀ _ hLpos.ne',
    div_mul_cancel₀ _ hLpos.ne', one_mul]
  linarith

lemma upper_ratio (n : ℕ) (hL4 : 4 ≤ Real.logb 2 (n : ℝ)) :
    (maxAntichainCard n : ℝ) / Real.logb 2 (n : ℝ) ≤
      1 + 2 * (Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)) := by
  have h := upper_real n hL4
  generalize Real.logb 2 (n : ℝ) = L at hL4 h ⊢
  have hLpos : 0 < L := by linarith
  rw [div_le_iff₀ hLpos, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hLpos.ne']
  linarith

lemma logb_div_self_tendsto :
    Filter.Tendsto (fun x : ℝ => Real.logb 2 x / x) Filter.atTop (nhds 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).div_const (Real.log 2)
  simp only [pow_one, one_mul, add_zero, zero_div] at h
  refine h.congr (fun x => ?_)
  simp only [Real.logb]
  ring

lemma upper_tendsto :
    Filter.Tendsto (fun x : ℝ => 1 + 2 * (Real.logb 2 x / x)) Filter.atTop (nhds 1) := by
  have h := (logb_div_self_tendsto.const_mul 2).const_add 1
  rwa [mul_zero, add_zero] at h

lemma lower_tendsto :
    Filter.Tendsto (fun x : ℝ => 1 - (Real.logb 2 x / x + 2 / x)) Filter.atTop (nhds 1) := by
  have h2 : Filter.Tendsto (fun x : ℝ => 2 / x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (logb_div_self_tendsto.add h2)
  rwa [add_zero, sub_zero] at h

theorem erdos_882 :
    Filter.Tendsto (fun n : ℕ => (maxAntichainCard n : ℝ) / Real.logb 2 n)
      Filter.atTop (nhds 1) := by
  have hL : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lower_tendsto.comp hL)
    (upper_tendsto.comp hL) ?_ ?_
  · filter_upwards [hL.eventually_ge_atTop 4] with n hn
    exact lower_ratio n hn
  · filter_upwards [hL.eventually_ge_atTop 4] with n hn
    exact upper_ratio n hn

theorem erdos_882.variants.greedy :
    ∀ᶠ n : ℕ in Filter.atTop, (Real.logb 3 n - 1 : ℝ) ≤ (maxAntichainCard n : ℝ) := by
  have h2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc : Real.log 2 / Real.log 3 < 1 := by
    rw [div_lt_one h3pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hL : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.Tendsto.eventually_const_lt hc Erdos882.erdos_882,
    hL.eventually_gt_atTop 0] with n h1 h2
  rw [lt_div_iff₀ h2] at h1
  have e : Real.log 2 / Real.log 3 * Real.logb 2 n = Real.logb 3 n := by
    simp only [Real.logb]
    field_simp
  linarith

end Erdos882
