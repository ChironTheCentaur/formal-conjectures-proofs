module

public import Mathlib

@[expose] public section

open Filter
open scoped Topology

namespace Erdos263

/--
We call a **strictly increasing** sequence $a_n$ of positive integers an
_irrationality sequence_ if for any sequence $b_n$ of positive integers with
$\frac{a_n}{b_n} \to 1$ as $n \to \infty$,
the sum $\sum \frac{1}{b_n}$ converges to an irrational number.
-/
def IsIrrationalitySequence (a : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, a n > 0) ∧
    StrictMono a ∧
    (∀ b : ℕ → ℕ, (∀ n : ℕ, b n > 0) ∧
      atTop.Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) (𝓝 1) →
      Irrational (∑' n, 1 / (b n : ℝ)))

private def blockData : ℕ → ℕ × ℕ
  | 0 => (2, 0)
  | k + 1 =>
    let p := blockData k
    let Nk1 := p.2 + (p.1 + 2)
    (2 * ((p.1 + 2) * Nk1 + k + 10), Nk1)

private def expSeq (k : ℕ) : ℕ := (blockData k).1
private def idxSeq (k : ℕ) : ℕ := (blockData k).2
private def lenSeq (k : ℕ) : ℕ := expSeq k + 2
private def halfExp (k : ℕ) : ℕ := (expSeq k + 2) * idxSeq (k + 1) + k + 10

private lemma idxSeq_zero : idxSeq 0 = 0 := rfl

private lemma idxSeq_succ (k : ℕ) : idxSeq (k + 1) = idxSeq k + lenSeq k := rfl

private lemma expSeq_succ (k : ℕ) : expSeq (k + 1) = 2 * halfExp k := rfl

private lemma two_le_expSeq (k : ℕ) : 2 ≤ expSeq k := by
  cases k with
  | zero => decide
  | succ k =>
    rw [expSeq_succ]
    unfold halfExp
    omega

private lemma ten_le_halfExp (k : ℕ) : 10 ≤ halfExp k := by
  unfold halfExp
  omega

private lemma idxSeq_lt_succ (k : ℕ) : idxSeq k < idxSeq (k + 1) := by
  rw [idxSeq_succ]
  unfold lenSeq
  omega

private lemma strictMono_idxSeq : StrictMono idxSeq :=
  strictMono_nat_of_lt_succ idxSeq_lt_succ

private lemma le_idxSeq (k : ℕ) : k ≤ idxSeq k :=
  strictMono_idxSeq.id_le k

private lemma idxSeq_add_le (k d : ℕ) : idxSeq k + d ≤ idxSeq (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : idxSeq (k + d) < idxSeq (k + (d + 1)) := by
      simpa [Nat.add_assoc] using idxSeq_lt_succ (k + d)
    omega

private lemma expSeq_add_one_lt_succ (k : ℕ) : expSeq k + 1 < expSeq (k + 1) := by
  rw [expSeq_succ]
  unfold halfExp
  have hN : 1 ≤ idxSeq (k + 1) := by
    have := le_idxSeq (k + 1)
    omega
  have hmul : expSeq k + 2 ≤ (expSeq k + 2) * idxSeq (k + 1) :=
    Nat.le_mul_of_pos_right _ hN
  omega

private lemma strictMono_expSeq : StrictMono expSeq :=
  strictMono_nat_of_lt_succ (fun k => by have := expSeq_add_one_lt_succ k; omega)

private lemma halfExp_lt_succ (k : ℕ) : halfExp k < halfExp (k + 1) := by
  unfold halfExp
  have he : expSeq k + 2 ≤ expSeq (k + 1) + 2 :=
    Nat.add_le_add_right (strictMono_expSeq.monotone (Nat.le_succ k)) 2
  have hN : idxSeq (k + 1) ≤ idxSeq (k + 1 + 1) :=
    strictMono_idxSeq.monotone (Nat.le_succ (k + 1))
  have hmul : (expSeq k + 2) * idxSeq (k + 1) ≤ (expSeq (k + 1) + 2) * idxSeq (k + 1 + 1) :=
    Nat.mul_le_mul he hN
  omega

private lemma halfExp_add_le (k d : ℕ) : halfExp k + d ≤ halfExp (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : halfExp (k + d) < halfExp (k + (d + 1)) := by
      simpa [Nat.add_assoc] using halfExp_lt_succ (k + d)
    omega

private lemma add_one_lt_two_pow {m : ℕ} (hm : 2 ≤ m) : m + 1 < 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : 2 ≤ m
    · have h1 := ih hm2
      have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    · have : m = 1 := by omega
      subst this
      decide

private lemma four_mul_add_four_le_two_pow {m : ℕ} (hm : 6 ≤ m) : 4 * m + 4 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm6 : 6 ≤ m
    · have h1 := ih hm6
      rw [pow_succ']
      omega
    · have : m = 5 := by omega
      subst this
      decide

private lemma exists_lt_idxSeq_succ (n : ℕ) : ∃ k, n < idxSeq (k + 1) :=
  ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_idxSeq (n + 1))⟩

private def blockOf (n : ℕ) : ℕ := Nat.find (exists_lt_idxSeq_succ n)

private lemma lt_idxSeq_blockOf_succ (n : ℕ) : n < idxSeq (blockOf n + 1) :=
  Nat.find_spec (exists_lt_idxSeq_succ n)

private lemma idxSeq_blockOf_le (n : ℕ) : idxSeq (blockOf n) ≤ n := by
  cases h : blockOf n with
  | zero => simp [idxSeq_zero]
  | succ k =>
    have hlt : k < Nat.find (exists_lt_idxSeq_succ n) := by
      change blockOf n = k + 1 at h
      unfold blockOf at h
      omega
    have hmin := Nat.find_min (exists_lt_idxSeq_succ n) hlt
    omega

private lemma blockOf_eq {n k : ℕ} (hle : idxSeq k ≤ n) (hlt : n < idxSeq (k + 1)) :
    blockOf n = k := by
  have h1 : blockOf n ≤ k := Nat.find_min' (exists_lt_idxSeq_succ n) hlt
  by_contra hne
  have hlt' : blockOf n + 1 ≤ k := by omega
  have h2 : idxSeq (blockOf n + 1) ≤ idxSeq k := strictMono_idxSeq.monotone hlt'
  have h3 := lt_idxSeq_blockOf_succ n
  omega

private def seqA (n : ℕ) : ℕ :=
  2 ^ expSeq (blockOf n) + (n - idxSeq (blockOf n))

private lemma seqA_pos (n : ℕ) : 0 < seqA n := by
  unfold seqA
  have : 0 < 2 ^ expSeq (blockOf n) := by positivity
  omega

private lemma seqA_lt_two_pow_succ (n : ℕ) : seqA n < 2 ^ (expSeq (blockOf n) + 1) := by
  unfold seqA
  have hlt := lt_idxSeq_blockOf_succ n
  rw [idxSeq_succ] at hlt
  unfold lenSeq at hlt
  have hsub : n - idxSeq (blockOf n) ≤ expSeq (blockOf n) + 1 := by omega
  have hpow : expSeq (blockOf n) + 1 < 2 ^ expSeq (blockOf n) :=
    add_one_lt_two_pow (two_le_expSeq (blockOf n))
  rw [pow_succ']
  omega

private lemma seqA_le_of_lt_idxSeq_succ {n k : ℕ} (hn : n < idxSeq (k + 1)) :
    seqA n ≤ 2 ^ (expSeq k + 1) := by
  have hbk : blockOf n ≤ k := Nat.find_min' (exists_lt_idxSeq_succ n) hn
  have h1 : seqA n < 2 ^ (expSeq (blockOf n) + 1) := seqA_lt_two_pow_succ n
  have h2 : expSeq (blockOf n) + 1 ≤ expSeq k + 1 :=
    Nat.add_le_add_right (strictMono_expSeq.monotone hbk) 1
  have h3 : 2 ^ (expSeq (blockOf n) + 1) ≤ 2 ^ (expSeq k + 1) :=
    Nat.pow_le_pow_right (by norm_num) h2
  omega

private lemma strictMono_seqA : StrictMono seqA := by
  intro n₁ n₂ hlt
  have hbk : blockOf n₁ ≤ blockOf n₂ := by
    by_contra hgt
    have h1 : blockOf n₂ + 1 ≤ blockOf n₁ := by omega
    have h2 : idxSeq (blockOf n₂ + 1) ≤ idxSeq (blockOf n₁) := strictMono_idxSeq.monotone h1
    have h3 := lt_idxSeq_blockOf_succ n₂
    have h4 := idxSeq_blockOf_le n₁
    omega
  rcases eq_or_lt_of_le hbk with heq | hltb
  · unfold seqA
    rw [heq]
    have h4 := idxSeq_blockOf_le n₁
    rw [heq] at h4
    omega
  · have h1 : seqA n₁ < 2 ^ (expSeq (blockOf n₁) + 1) := seqA_lt_two_pow_succ n₁
    have h2 : expSeq (blockOf n₁) + 1 ≤ expSeq (blockOf n₂) := by
      have ha := expSeq_add_one_lt_succ (blockOf n₁)
      have hb : expSeq (blockOf n₁ + 1) ≤ expSeq (blockOf n₂) :=
        strictMono_expSeq.monotone (by omega)
      omega
    have h3 : 2 ^ (expSeq (blockOf n₁) + 1) ≤ 2 ^ expSeq (blockOf n₂) :=
      Nat.pow_le_pow_right (by norm_num) h2
    have h4 : 2 ^ expSeq (blockOf n₂) ≤ seqA n₂ := by
      unfold seqA
      omega
    omega

private lemma geom_half_sum_le (D : ℕ) :
    ∑ d ∈ Finset.range D, ((1 : ℝ) / 2) ^ d ≤ 2 := by
  suffices h : ∑ d ∈ Finset.range D, ((1 : ℝ) / 2) ^ d + 2 * ((1 : ℝ) / 2) ^ D = 2 by
    have hnn : 0 ≤ 2 * ((1 : ℝ) / 2) ^ D := by positivity
    linarith
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

private lemma sum_range_blocks (f : ℕ → ℝ) (k D : ℕ) :
    ∑ n ∈ Finset.range (idxSeq (k + 1 + D) - idxSeq (k + 1)), f (n + idxSeq (k + 1)) =
      ∑ d ∈ Finset.range D,
        ∑ i ∈ Finset.range (lenSeq (k + 1 + d)), f (idxSeq (k + 1 + d) + i) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have hle : idxSeq (k + 1) ≤ idxSeq (k + 1 + D) :=
      strictMono_idxSeq.monotone (by omega)
    have hsplit : idxSeq (k + 1 + (D + 1)) - idxSeq (k + 1) =
        (idxSeq (k + 1 + D) - idxSeq (k + 1)) + lenSeq (k + 1 + D) := by
      have hsucc : idxSeq (k + 1 + (D + 1)) = idxSeq (k + 1 + D) + lenSeq (k + 1 + D) := by
        simpa [Nat.add_assoc] using idxSeq_succ (k + 1 + D)
      omega
    rw [hsplit, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    omega

private lemma block_sum_le {b : ℕ → ℕ} {n₀ : ℕ}
    (hb_pos : ∀ n, 0 < b n)
    (hb_lower : ∀ n, n₀ ≤ n → (seqA n : ℝ) ≤ 2 * (b n : ℝ))
    {m : ℕ} (hm : n₀ ≤ idxSeq (m + 1)) :
    ∑ i ∈ Finset.range (lenSeq (m + 1)), (1 : ℝ) / (b (idxSeq (m + 1) + i) : ℝ) ≤
      ((1 : ℝ) / 2) ^ halfExp m := by
  have hterm : ∀ i ∈ Finset.range (lenSeq (m + 1)),
      (1 : ℝ) / (b (idxSeq (m + 1) + i) : ℝ) ≤
        2 / (2 : ℝ) ^ expSeq (m + 1) := by
    intro i hi
    have hi_lt : i < lenSeq (m + 1) := Finset.mem_range.mp hi
    have hge : n₀ ≤ idxSeq (m + 1) + i := by omega
    have hlow := hb_lower (idxSeq (m + 1) + i) hge
    have hbk : blockOf (idxSeq (m + 1) + i) = m + 1 :=
      blockOf_eq (by omega) (by have := idxSeq_succ (m + 1); omega)
    have ha_ge : (2 : ℝ) ^ expSeq (m + 1) ≤ (seqA (idxSeq (m + 1) + i) : ℝ) := by
      unfold seqA
      rw [hbk]
      exact_mod_cast Nat.le_add_right _ _
    have hbp : (0 : ℝ) < (b (idxSeq (m + 1) + i) : ℝ) := by exact_mod_cast hb_pos _
    have h2p : (0 : ℝ) < (2 : ℝ) ^ expSeq (m + 1) := by positivity
    rw [div_le_div_iff₀ hbp h2p]
    linarith
  calc ∑ i ∈ Finset.range (lenSeq (m + 1)), (1 : ℝ) / (b (idxSeq (m + 1) + i) : ℝ)
      ≤ ∑ _i ∈ Finset.range (lenSeq (m + 1)), (2 : ℝ) / (2 : ℝ) ^ expSeq (m + 1) :=
        Finset.sum_le_sum hterm
    _ = (lenSeq (m + 1) : ℝ) * (2 / (2 : ℝ) ^ expSeq (m + 1)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((2 * lenSeq (m + 1) : ℕ) : ℝ) / ((2 : ℝ) ^ halfExp m * (2 : ℝ) ^ halfExp m) := by
        rw [expSeq_succ, two_mul, pow_add]
        push_cast
        ring
    _ ≤ (2 : ℝ) ^ halfExp m / ((2 : ℝ) ^ halfExp m * (2 : ℝ) ^ halfExp m) := by
        have hnat : 2 * lenSeq (m + 1) ≤ 2 ^ halfExp m := by
          have h10 : 6 ≤ halfExp m := by have := ten_le_halfExp m; omega
          have h4 := four_mul_add_four_le_two_pow h10
          unfold lenSeq
          rw [expSeq_succ]
          omega
        have hreal : ((2 * lenSeq (m + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ halfExp m := by
          exact_mod_cast hnat
        exact div_le_div_of_nonneg_right hreal (by positivity)
    _ = ((1 : ℝ) / 2) ^ halfExp m := by
        have hpos : (2 : ℝ) ^ halfExp m ≠ 0 := by positivity
        rw [one_div, inv_pow]
        field_simp [hpos]

private lemma tail_partial_sum_le {b : ℕ → ℕ} {n₀ : ℕ}
    (hb_pos : ∀ n, 0 < b n)
    (hb_lower : ∀ n, n₀ ≤ n → (seqA n : ℝ) ≤ 2 * (b n : ℝ))
    {k : ℕ} (hk : n₀ ≤ idxSeq (k + 1)) (M : ℕ) :
    ∑ n ∈ Finset.range M, (1 : ℝ) / (b (n + idxSeq (k + 1)) : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ halfExp k := by
  have hM : M ≤ idxSeq (k + 1 + M) - idxSeq (k + 1) := by
    have := idxSeq_add_le (k + 1) M
    omega
  have hsub : Finset.range M ⊆ Finset.range (idxSeq (k + 1 + M) - idxSeq (k + 1)) :=
    Finset.range_mono hM
  calc ∑ n ∈ Finset.range M, (1 : ℝ) / (b (n + idxSeq (k + 1)) : ℝ)
      ≤ ∑ n ∈ Finset.range (idxSeq (k + 1 + M) - idxSeq (k + 1)),
          (1 : ℝ) / (b (n + idxSeq (k + 1)) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ d ∈ Finset.range M,
          ∑ i ∈ Finset.range (lenSeq (k + 1 + d)),
            (1 : ℝ) / (b (idxSeq (k + 1 + d) + i) : ℝ) :=
        sum_range_blocks (fun n => (1 : ℝ) / (b n : ℝ)) k M
    _ ≤ ∑ d ∈ Finset.range M, ((1 : ℝ) / 2) ^ halfExp k * ((1 : ℝ) / 2) ^ d := by
        apply Finset.sum_le_sum
        intro d _
        have hidx : n₀ ≤ idxSeq (k + d + 1) := by
          have hmono : idxSeq (k + 1) ≤ idxSeq (k + d + 1) :=
            strictMono_idxSeq.monotone (by omega)
          omega
        have hblk := block_sum_le hb_pos hb_lower (m := k + d) hidx
        have hrew : k + 1 + d = k + d + 1 := by omega
        rw [hrew]
        have hpow : ((1 : ℝ) / 2) ^ halfExp (k + d) ≤
            ((1 : ℝ) / 2) ^ (halfExp k + d) := by
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (halfExp_add_le k d)
        calc ∑ i ∈ Finset.range (lenSeq (k + d + 1)),
              (1 : ℝ) / (b (idxSeq (k + d + 1) + i) : ℝ)
            ≤ ((1 : ℝ) / 2) ^ halfExp (k + d) := hblk
          _ ≤ ((1 : ℝ) / 2) ^ (halfExp k + d) := hpow
          _ = ((1 : ℝ) / 2) ^ halfExp k * ((1 : ℝ) / 2) ^ d := pow_add _ _ _
    _ = ((1 : ℝ) / 2) ^ halfExp k * ∑ d ∈ Finset.range M, ((1 : ℝ) / 2) ^ d := by
        rw [Finset.mul_sum]
    _ ≤ ((1 : ℝ) / 2) ^ halfExp k * 2 := by
        exact mul_le_mul_of_nonneg_left (geom_half_sum_le M) (by positivity)
    _ = 2 * ((1 : ℝ) / 2) ^ halfExp k := by ring

private lemma denom_prod_le {b : ℕ → ℕ} {n₀ k : ℕ}
    (hb_upper : ∀ n, n₀ ≤ n → b n ≤ 2 * seqA n)
    (hk : n₀ ≤ idxSeq (k + 1)) :
    (∏ n ∈ Finset.range (idxSeq (k + 1)), b n) ≤
      (∏ n ∈ Finset.range n₀, b n) * 2 ^ ((expSeq k + 2) * idxSeq (k + 1)) := by
  have hsplit : idxSeq (k + 1) = n₀ + (idxSeq (k + 1) - n₀) := by omega
  calc ∏ n ∈ Finset.range (idxSeq (k + 1)), b n
      = ∏ n ∈ Finset.range (n₀ + (idxSeq (k + 1) - n₀)), b n := by rw [← hsplit]
    _ = (∏ n ∈ Finset.range n₀, b n) *
          ∏ i ∈ Finset.range (idxSeq (k + 1) - n₀), b (n₀ + i) := by
        rw [Finset.prod_range_add]
    _ ≤ (∏ n ∈ Finset.range n₀, b n) *
          ∏ _i ∈ Finset.range (idxSeq (k + 1) - n₀), 2 ^ (expSeq k + 2) := by
        apply Nat.mul_le_mul_left
        apply Finset.prod_le_prod
        intro i hi
        have hi_lt : i < idxSeq (k + 1) - n₀ := Finset.mem_range.mp hi
        have h1 : b (n₀ + i) ≤ 2 * seqA (n₀ + i) := hb_upper (n₀ + i) (by omega)
        have h2 : seqA (n₀ + i) ≤ 2 ^ (expSeq k + 1) :=
          seqA_le_of_lt_idxSeq_succ (by omega)
        have h3 : 2 * 2 ^ (expSeq k + 1) = 2 ^ (expSeq k + 2) := by
          rw [pow_add, pow_add]
          ring
        omega
    _ = (∏ n ∈ Finset.range n₀, b n) * (2 ^ (expSeq k + 2)) ^ (idxSeq (k + 1) - n₀) := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ (∏ n ∈ Finset.range n₀, b n) * (2 ^ (expSeq k + 2)) ^ (idxSeq (k + 1)) := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)
    _ = (∏ n ∈ Finset.range n₀, b n) * 2 ^ ((expSeq k + 2) * idxSeq (k + 1)) := by
        rw [← pow_mul]

private lemma prod_mul_recip_sum_eq {b : ℕ → ℕ} (hb_pos : ∀ n, 0 < b n) (M : ℕ) :
    ((∏ n ∈ Finset.range M, b n : ℕ) : ℝ) *
        (∑ n ∈ Finset.range M, (1 : ℝ) / (b n : ℝ)) =
      ((∑ n ∈ Finset.range M, (∏ m ∈ Finset.range M, b m) / b n : ℕ) : ℝ) := by
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hdvd : b n ∣ ∏ m ∈ Finset.range M, b m := Finset.dvd_prod_of_mem b hn
  have hbp : (b n : ℝ) ≠ 0 := by exact_mod_cast (hb_pos n).ne'
  have hmul : (b n : ℝ) * (((∏ m ∈ Finset.range M, b m) / b n : ℕ) : ℝ) =
      ((∏ m ∈ Finset.range M, b m : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [mul_one_div, div_eq_iff hbp, mul_comm]
  exact hmul.symm

private lemma no_int_in_unit_interval {q D S : ℕ} {p : ℤ} {T : ℝ}
    (hq : 0 < q) (hD : 0 < D) (hT_pos : 0 < T)
    (heq : (q : ℝ) * (S : ℝ) + (q : ℝ) * (D : ℝ) * T = (D : ℝ) * (p : ℝ))
    (hlt : (q : ℝ) * (D : ℝ) * T < 1) : False := by
  let z : ℤ := (D : ℤ) * p - ((q * S : ℕ) : ℤ)
  have hz_eq : (z : ℝ) = (q : ℝ) * (D : ℝ) * T := by
    dsimp [z]
    push_cast
    linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := by
    rw [hz_eq]
    have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    positivity
  have hz_ge_one : (1 : ℝ) ≤ (z : ℝ) := by
    have hz_int : (0 : ℤ) < z := by exact_mod_cast hz_pos
    have : (1 : ℤ) ≤ z := by omega
    exact_mod_cast this
  linarith

private lemma tail_bound_lt_one {q C₀ D k : ℕ} {T : ℝ}
    (hD_le : D ≤ C₀ * 2 ^ ((expSeq k + 2) * idxSeq (k + 1)))
    (hk_big : 2 * q * C₀ < 2 ^ (k + 10))
    (hT_pos : 0 < T)
    (hT_le : T ≤ 2 * ((1 : ℝ) / 2) ^ halfExp k) :
    (q : ℝ) * (D : ℝ) * T < 1 := by
  have hD_real : (D : ℝ) ≤ (C₀ : ℝ) * (2 : ℝ) ^ ((expSeq k + 2) * idxSeq (k + 1)) := by
    exact_mod_cast hD_le
  have hbig_real : ((2 * q * C₀ : ℕ) : ℝ) < (2 : ℝ) ^ (k + 10) := by
    exact_mod_cast hk_big
  have hhe : halfExp k = (expSeq k + 2) * idxSeq (k + 1) + (k + 10) := by
    unfold halfExp
    omega
  have hpow_half : ((1 : ℝ) / 2) ^ halfExp k =
      1 / ((2 : ℝ) ^ ((expSeq k + 2) * idxSeq (k + 1)) * (2 : ℝ) ^ (k + 10)) := by
    rw [hhe, pow_add, one_div, inv_pow, inv_pow, ← mul_inv, one_div]
  calc (q : ℝ) * (D : ℝ) * T
      ≤ (q : ℝ) * ((C₀ : ℝ) * (2 : ℝ) ^ ((expSeq k + 2) * idxSeq (k + 1))) *
          (2 * ((1 : ℝ) / 2) ^ halfExp k) := by
        have h1 : (q : ℝ) * (D : ℝ) ≤
            (q : ℝ) * ((C₀ : ℝ) * (2 : ℝ) ^ ((expSeq k + 2) * idxSeq (k + 1))) :=
          mul_le_mul_of_nonneg_left hD_real (by positivity)
        exact mul_le_mul h1 hT_le (le_of_lt hT_pos) (by positivity)
    _ = ((2 * q * C₀ : ℕ) : ℝ) / (2 : ℝ) ^ (k + 10) := by
        rw [hpow_half]
        have hpos1 : (2 : ℝ) ^ ((expSeq k + 2) * idxSeq (k + 1)) ≠ 0 := by positivity
        have hpos2 : (2 : ℝ) ^ (k + 10) ≠ 0 := by positivity
        push_cast
        field_simp [hpos1, hpos2]
    _ < 1 := (div_lt_one (by positivity)).mpr hbig_real

private lemma not_rat_of_bounds {b : ℕ → ℕ} {n₀ : ℕ}
    (hb_pos : ∀ n, 0 < b n)
    (hb_lower : ∀ n, n₀ ≤ n → (seqA n : ℝ) ≤ 2 * (b n : ℝ))
    (hb_upper : ∀ n, n₀ ≤ n → b n ≤ 2 * seqA n)
    (hsum_all : Summable (fun n => (1 : ℝ) / (b n : ℝ)))
    (r : ℚ) (hr : (r : ℝ) = ∑' n, (1 : ℝ) / (b n : ℝ)) : False := by
  let q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  let C₀ : ℕ := ∏ n ∈ Finset.range n₀, b n
  let k : ℕ := max n₀ (2 * q * C₀)
  have hk_ge_n0 : n₀ ≤ idxSeq (k + 1) := by
    have h1 : n₀ ≤ k := le_max_left _ _
    have h2 : k + 1 ≤ idxSeq (k + 1) := le_idxSeq (k + 1)
    omega
  have hk_big : 2 * q * C₀ < 2 ^ (k + 10) := by
    have h1 : 2 * q * C₀ ≤ k := le_max_right _ _
    have h2 : k + 10 < 2 ^ (k + 10) := Nat.lt_two_pow_self
    omega
  let M : ℕ := idxSeq (k + 1)
  let D : ℕ := ∏ n ∈ Finset.range M, b n
  have hD_pos : 0 < D := Finset.prod_pos (fun n _ => hb_pos n)
  have hD_le : D ≤ C₀ * 2 ^ ((expSeq k + 2) * idxSeq (k + 1)) :=
    denom_prod_le hb_upper hk_ge_n0
  let T : ℝ := ∑' n, (1 : ℝ) / (b (n + M) : ℝ)
  have hsum_tail : Summable (fun n => (1 : ℝ) / (b (n + M) : ℝ)) :=
    (summable_nat_add_iff (f := fun n => (1 : ℝ) / (b n : ℝ)) M).mpr hsum_all
  have hT_pos : 0 < T := by
    have h0 : (0 : ℝ) < (1 : ℝ) / (b (0 + M) : ℝ) := by
      have : (0 : ℝ) < (b (0 + M) : ℝ) := by exact_mod_cast hb_pos _
      positivity
    have hle : (1 : ℝ) / (b (0 + M) : ℝ) ≤ T :=
      hsum_tail.le_tsum 0 (fun _ _ => by positivity)
    linarith
  have hT_le : T ≤ 2 * ((1 : ℝ) / 2) ^ halfExp k :=
    Real.tsum_le_of_sum_range_le (fun _ => by positivity)
      (tail_partial_sum_le hb_pos hb_lower hk_ge_n0)
  have hdecomp :
      (∑ n ∈ Finset.range M, (1 : ℝ) / (b n : ℝ)) + T = (r : ℝ) := by
    rw [hsum_all.sum_add_tsum_nat_add M, hr]
  let S : ℕ := ∑ n ∈ Finset.range M, D / b n
  have hDS : (D : ℝ) * (∑ n ∈ Finset.range M, (1 : ℝ) / (b n : ℝ)) = (S : ℝ) :=
    prod_mul_recip_sum_eq hb_pos M
  have hqr : (q : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    rw [Rat.cast_def]
    have hqp : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    change (q : ℝ) * ((r.num : ℝ) / (q : ℝ)) = (r.num : ℝ)
    field_simp [hqp]
  have heq : (q : ℝ) * (S : ℝ) + (q : ℝ) * (D : ℝ) * T = (D : ℝ) * (r.num : ℝ) := by
    have h1 : (q : ℝ) * (D : ℝ) *
        ((∑ n ∈ Finset.range M, (1 : ℝ) / (b n : ℝ)) + T) =
        (q : ℝ) * (D : ℝ) * (r : ℝ) := by
      rw [hdecomp]
    have h2 : (q : ℝ) * (D : ℝ) * (r : ℝ) = (D : ℝ) * (r.num : ℝ) := by
      calc (q : ℝ) * (D : ℝ) * (r : ℝ) = (D : ℝ) * ((q : ℝ) * (r : ℝ)) := by ring
        _ = (D : ℝ) * (r.num : ℝ) := by rw [hqr]
    have h3 : (q : ℝ) * (D : ℝ) *
        (∑ n ∈ Finset.range M, (1 : ℝ) / (b n : ℝ)) =
        (q : ℝ) * (S : ℝ) := by
      calc (q : ℝ) * (D : ℝ) *
            (∑ n ∈ Finset.range M, (1 : ℝ) / (b n : ℝ))
          = (q : ℝ) * ((D : ℝ) *
              (∑ n ∈ Finset.range M, (1 : ℝ) / (b n : ℝ))) := by ring
        _ = (q : ℝ) * (S : ℝ) := by rw [hDS]
    linarith
  have hlt : (q : ℝ) * (D : ℝ) * T < 1 :=
    tail_bound_lt_one hD_le hk_big hT_pos hT_le
  exact no_int_in_unit_interval hq_pos hD_pos hT_pos heq hlt

private lemma isIrrationalitySequence_seqA : IsIrrationalitySequence seqA := by
  refine ⟨seqA_pos, strictMono_seqA, ?_⟩
  intro b ⟨hb_pos, hlim⟩
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  have hb_lower : ∀ n, n₀ ≤ n → (seqA n : ℝ) ≤ 2 * (b n : ℝ) := by
    intro n hn
    have hdist := hn₀ n hn
    rw [Real.dist_eq, abs_lt] at hdist
    have hbp : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb_pos n
    have hlt : (seqA n : ℝ) / (b n : ℝ) < 2 := by linarith
    exact le_of_lt ((div_lt_iff₀ hbp).mp hlt)
  have hb_upper : ∀ n, n₀ ≤ n → b n ≤ 2 * seqA n := by
    intro n hn
    have hdist := hn₀ n hn
    rw [Real.dist_eq, abs_lt] at hdist
    have hbp : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb_pos n
    have hgt : (1 : ℝ) / 2 < (seqA n : ℝ) / (b n : ℝ) := by linarith
    have hmul : (b n : ℝ) < 2 * (seqA n : ℝ) := by
      have := (lt_div_iff₀ hbp).mp hgt
      linarith
    exact_mod_cast le_of_lt hmul
  have hsum_all : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := by
    have hk0 : n₀ ≤ idxSeq (n₀ + 1) := by
      have := le_idxSeq (n₀ + 1)
      omega
    have hst : Summable (fun n => (1 : ℝ) / (b (n + idxSeq (n₀ + 1)) : ℝ)) :=
      summable_of_sum_range_le (fun _ => by positivity)
        (tail_partial_sum_le hb_pos hb_lower hk0)
    exact (summable_nat_add_iff (f := fun n => (1 : ℝ) / (b n : ℝ)) (idxSeq (n₀ + 1))).mp hst
  intro ⟨r, hr⟩
  exact not_rat_of_bounds hb_pos hb_lower hb_upper hsum_all r hr

/--
Must every irrationality sequence $a_n$ in the above sense
satisfy $a_n^{1/n} \to \infty$ as $n \to \infty$?

The answer is no. [Liam Price's construction](https://www.erdosproblems.com/forum/thread/263#post-6338)
gives a strictly increasing irrationality sequence with $\liminf a_n^{1/n} = 1$.
-/
theorem erdos_263.parts.ii :
    ¬ (∀ a : ℕ → ℕ,
      IsIrrationalitySequence a →
        atTop.Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) atTop) := by
  intro hall
  have htend := hall seqA isIrrationalitySequence_seqA
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend 3)
  let m : ℕ := idxSeq (K + 1) - 1
  have hm_ge_K : K ≤ m := by
    have := le_idxSeq (K + 1)
    omega
  have hm_ge_exp : expSeq K + 1 ≤ m := by
    have hsucc := idxSeq_succ K
    unfold lenSeq at hsucc
    omega
  have hm_pos : 0 < m := by
    have := two_le_expSeq K
    omega
  have hm_lt : m < idxSeq (K + 1) := by
    have := le_idxSeq (K + 1)
    omega
  have ha_le : seqA m ≤ 2 ^ m := by
    have h1 : seqA m ≤ 2 ^ (expSeq K + 1) := seqA_le_of_lt_idxSeq_succ hm_lt
    have h2 : 2 ^ (expSeq K + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_ge_exp
    omega
  have hrpow_le : (seqA m : ℝ) ^ (1 / (m : ℝ)) ≤ 2 := by
    have ha_real : (seqA m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast ha_le
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    calc (seqA m : ℝ) ^ (1 / (m : ℝ))
        ≤ ((2 : ℝ) ^ m) ^ (1 / (m : ℝ)) :=
          Real.rpow_le_rpow (by positivity) ha_real (by positivity)
      _ = ((2 : ℝ) ^ (m : ℝ)) ^ (1 / (m : ℝ)) := by rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((m : ℝ) * (1 / (m : ℝ))) := by
          rw [← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (1 : ℝ) := by
          rw [mul_one_div_cancel hm_rpos.ne']
      _ = 2 := Real.rpow_one 2
  have hge3 : (3 : ℝ) ≤ (seqA m : ℝ) ^ (1 / (m : ℝ)) := hK m hm_ge_K
  linarith

end Erdos263
