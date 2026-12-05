/-
Statements, definitions and docstrings below are copied from google-deepmind/formal-conjectures
@ 5df6107b116f (Apache-2.0, © The Formal Conjectures Authors):
`FormalConjectures/ErdosProblems/12.lean` and `FormalConjecturesForMathlib/Data/Set/Density.lean`.

Proof of `erdos_sarkozy_density_0`: the halving induction on arithmetic progressions follows the
Apache-2.0 proof in Jaaaayden/erdos-lean-proofs (`ErdosLeanProofs/Erdos12/erdos_sarkozy_density_0.lean`;
an earlier proof of the same declaration is lefttosolve2/open-math-agents PR #2761). The Lean code
here is our own write-up of that route.
-/
module

public import Mathlib
public import FormalConjecturesProofs.Erdos418CototientFC

@[expose] public section

open Filter
open scoped Topology

namespace Set

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.

When `β = ℕ` this by default defines the natural density of a set
(i.e., relative to all of `ℕ`).
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos12

open Set

/--
A set `A` is "good" if it is infinite and there are no distinct `a,b,c` in `A`
such that `a ∣ (b+c)` and `b > a`, `c > a`.
-/
abbrev IsGood (A : Set ℕ) : Prop := A.Infinite ∧
  ∀ᵉ (a ∈ A) (b ∈ A) (c ∈ A), a ∣ b + c → a < b →
  a < c → b = c

/-! ## Density zero (Erdős–Sárközy) -/

section Density

variable (A : Set ℕ) [DecidablePred (· ∈ A)]

/-- Count of indices `n < N` with `V + U n ∈ A`. -/
noncomputable def apCount (U V N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun n => V + U * n ∈ A)).card

omit [DecidablePred (· ∈ A)] in
/-- Two elements of `A` in the sub-progressions `j` and `s` (mod `X = V + U n0 ∈ A`) with
`j + s ≡ 2 n0`, both at height `m, m' ≥ 2`, coincide. -/
theorem pair_eq
    (h : ∀ᵉ (a ∈ A) (b ∈ A) (c ∈ A), a ∣ b + c → a < b → a < c → b = c)
    {U V n0 X : ℕ} (hU : 1 ≤ U) (hX : X = V + U * n0) (hXA : X ∈ A) [NeZero X]
    {j s : ZMod X} (hjs : j + s = 2 * (n0 : ZMod X)) {m m' : ℕ} (hm : 2 ≤ m) (hm' : 2 ≤ m')
    (h1 : V + U * j.val + U * X * m ∈ A) (h2 : V + U * s.val + U * X * m' ∈ A) :
    j = s ∧ m = m' := by
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (NeZero.ne X)
  have hdvd : X ∣ (V + U * j.val + U * X * m) + (V + U * s.val + U * X * m') := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h0 : ((V + U * n0 : ℕ) : ZMod X) = 0 := by rw [← hX]; exact ZMod.natCast_self X
    push_cast at h0 ⊢
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination 2 * h0 + (U : ZMod X) * hjs
  have hUX : X ≤ U * X := Nat.le_mul_of_pos_left X hU
  have hb : X < V + U * j.val + U * X * m := by nlinarith
  have hc : X < V + U * s.val + U * X * m' := by nlinarith
  have heq := h X hXA _ h1 _ h2 hdvd hb hc
  have e2 : j.val + X * m = s.val + X * m' := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < U by omega)
    have : U * (j.val + X * m) = U * j.val + U * X * m := by ring
    have : U * (s.val + X * m') = U * s.val + U * X * m' := by ring
    omega
  have e3 : j.val = s.val := by
    have := congrArg (· % X) e2
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt j),
      Nat.mod_eq_of_lt (ZMod.val_lt s)] using this
  refine ⟨ZMod.val_injective X e3, ?_⟩
  rw [e3] at e2
  exact Nat.eq_of_mul_eq_mul_left (show 0 < X by omega) (by omega)

/-- Splitting a progression into `X` sub-progressions. -/
theorem apCount_split (U V X N : ℕ) [NeZero X] :
    apCount A U V (X * N) ≤ ∑ j : ZMod X, apCount A (U * X) (V + U * j.val) N := by
  unfold apCount
  calc ((Finset.range (X * N)).filter (fun n => V + U * n ∈ A)).card
      ≤ (Finset.univ.biUnion (fun j : ZMod X =>
          ((Finset.range N).filter (fun m => V + U * j.val + U * X * m ∈ A)).image
            (fun m => j.val + X * m))).card := by
        apply Finset.card_le_card
        intro n hn
        rw [Finset.mem_filter, Finset.mem_range] at hn
        rw [Finset.mem_biUnion]
        refine ⟨(n : ZMod X), Finset.mem_univ _, ?_⟩
        rw [Finset.mem_image]
        have hd := Nat.mod_add_div n X
        rw [ZMod.val_natCast]
        refine ⟨n / X, ?_, hd⟩
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.div_lt_of_lt_mul hn.1, ?_⟩
        have e : V + U * (n % X) + U * X * (n / X) = V + U * n := by
          conv_rhs => rw [← hd]
          ring
        rw [e]; exact hn.2
    _ ≤ ∑ j : ZMod X, (((Finset.range N).filter
          (fun m => V + U * j.val + U * X * m ∈ A)).image (fun m => j.val + X * m)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ j : ZMod X, apCount A (U * X) (V + U * j.val) N := by
        apply Finset.sum_le_sum; intro j _
        unfold apCount
        refine (Finset.card_image_le).trans (le_of_eq ?_)
        congr 1

/-- At most three indices `m` when all large ones coincide. -/
theorem card_filter_le_three (P : ℕ → Prop) [DecidablePred P] (N : ℕ)
    (hP : ∀ m m', 2 ≤ m → 2 ≤ m' → P m → P m' → m = m') :
    ((Finset.range N).filter P).card ≤ 3 := by
  have h1 : (Finset.range N).filter P ⊆
      Finset.range 2 ∪ ((Finset.range N).filter P).filter (fun m => 2 ≤ m) := by
    intro x hx
    rw [Finset.mem_union]
    by_cases hx2 : 2 ≤ x
    · exact Or.inr (Finset.mem_filter.2 ⟨hx, hx2⟩)
    · exact Or.inl (Finset.mem_range.2 (by omega))
  have h2 : (((Finset.range N).filter P).filter (fun m => 2 ≤ m)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    exact hP a b ha.2 hb.2 ha.1.2 hb.1.2
  calc _ ≤ _ := Finset.card_le_card h1
    _ ≤ (Finset.range 2).card + _ := Finset.card_union_le _ _
    _ ≤ 3 := by rw [Finset.card_range]; omega

theorem apCount_mono (U V : ℕ) {N N' : ℕ} (h : N ≤ N') : apCount A U V N ≤ apCount A U V N' := by
  unfold apCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

/-- In a pair `j, 2 n0 - j` of sub-progressions, one of them holds at most three elements. -/
theorem pair_small
    (h : ∀ᵉ (a ∈ A) (b ∈ A) (c ∈ A), a ∣ b + c → a < b → a < c → b = c)
    {U V n0 X : ℕ} (hU : 1 ≤ U) (hX : X = V + U * n0) (hXA : X ∈ A) [NeZero X]
    (j s : ZMod X) (hjs : j + s = 2 * (n0 : ZMod X)) (N : ℕ) :
    apCount A (U * X) (V + U * j.val) N ≤ 3 ∨ apCount A (U * X) (V + U * s.val) N ≤ 3 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hj, hs⟩ := hcon
  unfold apCount at hj hs
  simp only [mul_assoc] at hj hs
  -- a large element in the `s` progression
  have hexs : ∃ m', 2 ≤ m' ∧ V + U * s.val + U * X * m' ∈ A := by
    by_contra hne
    push Not at hne
    have := card_filter_le_three (fun m => V + U * s.val + U * (X * m) ∈ A) N
      (fun m m' hm hm' hPm _ => absurd (by simpa [mul_assoc] using hPm) (hne m hm))
    omega
  obtain ⟨m', hm', hm'A⟩ := hexs
  have := card_filter_le_three (fun m => V + U * j.val + U * (X * m) ∈ A) N (by
    intro m m'' hm hm'' hPm hPm''
    have e1 := (pair_eq A h hU hX hXA hjs hm hm' (by simpa [mul_assoc] using hPm) hm'A).2
    have e2 := (pair_eq A h hU hX hXA hjs hm'' hm' (by simpa [mul_assoc] using hPm'') hm'A).2
    omega)
  omega

set_option maxHeartbeats 800000 in
/-- Halving induction: the relative upper density of `A` on any progression is `≤ 2⁻ᵏ`. -/
theorem apCount_le
    (h : ∀ᵉ (a ∈ A) (b ∈ A) (c ∈ A), a ∣ b + c → a < b → a < c → b = c) (k : ℕ) :
    ∀ U V : ℕ, 1 ≤ U → ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (apCount A U V N : ℝ) ≤ (1 / 2 ^ k + ε) * N := by
  induction k with
  | zero =>
    intro U V _ ε hε
    refine ⟨0, fun N _ => ?_⟩
    have h1 : apCount A U V N ≤ N := by
      unfold apCount
      exact (Finset.card_filter_le _ _).trans (Finset.card_range N).le
    have h2 : (apCount A U V N : ℝ) ≤ N := by exact_mod_cast h1
    have h3 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    norm_num
    nlinarith
  | succ k ih =>
    intro U V hU ε hε
    by_cases hex : ∃ n0, 1 ≤ n0 ∧ V + U * n0 ∈ A
    · obtain ⟨n0, hn0, hn0A⟩ := hex
      set X := V + U * n0 with hXdef
      have hX1 : 1 ≤ X := by
        have : 1 ≤ U * n0 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
        omega
      have : NeZero X := ⟨by omega⟩
      have hε4 : 0 < ε / 4 := by positivity
      choose N0 hN0 using fun j : ZMod X => ih (U * X) (V + U * j.val)
        (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))) (ε / 4) hε4
      set N1 := Finset.univ.sup N0
      refine ⟨X * N1 + X + ⌈4 * X / ε⌉₊, fun N hN => ?_⟩
      set N' := N / X + 1 with hN'
      have hN'1 : N1 ≤ N' := by
        have : X * N1 ≤ N := by omega
        have : N1 ≤ N / X := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [mul_comm X N1])
        omega
      set B : ℝ := (1 / 2 ^ k + ε / 4) * N'
      have hc : ∀ j : ZMod X, (apCount A (U * X) (V + U * j.val) N' : ℝ) ≤ B := fun j =>
        hN0 j N' ((Finset.le_sup (f := N0) (Finset.mem_univ j)).trans hN'1)
      set c : ZMod X → ℝ := fun j => (apCount A (U * X) (V + U * j.val) N' : ℝ)
      set σ : ZMod X ≃ ZMod X := Equiv.subLeft (2 * (n0 : ZMod X))
      have hpair : ∀ j, c j + c (σ j) ≤ B + 3 := by
        intro j
        have hjs : j + σ j = 2 * (n0 : ZMod X) := by simp [σ]
        rcases pair_small A h hU hXdef hn0A j (σ j) hjs N' with h1 | h1
        · have : (apCount A (U * X) (V + U * j.val) N' : ℝ) ≤ 3 := by exact_mod_cast h1
          have := hc (σ j); simp only [c]; linarith
        · have : (apCount A (U * X) (V + U * (σ j).val) N' : ℝ) ≤ 3 := by exact_mod_cast h1
          have := hc j; simp only [c]; linarith
      have hsumσ : ∑ j, c (σ j) = ∑ j, c j := Equiv.sum_comp σ c
      have hsum : ∑ j, c j ≤ X * (B + 3) / 2 := by
        have : ∑ j, (c j + c (σ j)) ≤ ∑ _j : ZMod X, (B + 3) := Finset.sum_le_sum fun j _ => hpair j
        rw [Finset.sum_add_distrib, hsumσ, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul] at this
        linarith
      have hsplit : (apCount A U V N : ℝ) ≤ ∑ j, c j := by
        have h1 : apCount A U V N ≤ apCount A U V (X * N') := apCount_mono A U V (by
          have := Nat.lt_mul_div_succ N (show 0 < X by omega)
          rw [hN']; omega)
        have h2 := apCount_split A U V X N'
        simp only [c]
        exact_mod_cast h1.trans h2
      -- arithmetic
      have hXN : (X : ℝ) * N' ≤ N + X := by
        have : X * N' ≤ N + X := by rw [hN', mul_add, mul_one]; linarith [Nat.mul_div_le N X]
        exact_mod_cast this
      have hXε : 4 * (X : ℝ) ≤ ε * N := by
        have h1 : (⌈4 * X / ε⌉₊ : ℝ) ≤ N := by exact_mod_cast (show ⌈4 * X / ε⌉₊ ≤ N by omega)
        have h2 := Nat.le_ceil (4 * (X : ℝ) / ε)
        rw [div_le_iff₀ hε] at h2
        nlinarith
      have hXleN : (X : ℝ) ≤ N := by exact_mod_cast (show X ≤ N by nlinarith)
      have hk : (0:ℝ) < 2 ^ k := by positivity
      have hk2 : (1:ℝ) / 2 ^ (k + 1) = 1 / 2 ^ k / 2 := by rw [pow_succ]; field_simp
      have hk1 : (1:ℝ) / 2 ^ k ≤ 1 := by
        rw [div_le_one hk]; exact one_le_pow₀ (by norm_num)
      have hB : (X : ℝ) * (B + 3) / 2 = (1 / 2 ^ k / 2 + ε / 8) * (X * N') + 3 * X / 2 := by
        simp only [B]; ring
      rw [hk2]
      have hpos : (0:ℝ) ≤ 1 / 2 ^ k / 2 + ε / 8 := by positivity
      have : (1 / 2 ^ k / 2 + ε / 8) * (X * N') ≤ (1 / 2 ^ k / 2 + ε / 8) * (N + X) :=
        mul_le_mul_of_nonneg_left hXN hpos
      nlinarith
    · push Not at hex
      refine ⟨⌈1 / ε⌉₊, fun N hN => ?_⟩
      have h1 : apCount A U V N ≤ 1 := by
        unfold apCount
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        have : a = 0 := by by_contra h0; exact hex a (by omega) ha.2
        have : b = 0 := by by_contra h0; exact hex b (by omega) hb.2
        omega
      have h2 : (apCount A U V N : ℝ) ≤ 1 := by exact_mod_cast h1
      have h3 : 1 ≤ ε * N := by
        have := Nat.le_ceil (1 / ε)
        have h4 : (⌈1 / ε⌉₊ : ℝ) ≤ N := by exact_mod_cast hN
        rw [div_le_iff₀ hε] at this
        nlinarith
      have : (0:ℝ) ≤ 1 / 2 ^ (k + 1) * N := by positivity
      nlinarith

end Density

/--
Erdős and Sárközy proved that such an $A$ must have density 0.
[ErSa70] Erd\H os, P. and Sárk\"ozi, A., On the divisibility properties of sequences of integers.
    Proc. London Math. Soc. (3) (1970), 97-101
-/
theorem erdos_12.variants.erdos_sarkozy_density_0 (A : Set ℕ) (hA : IsGood A) : A.HasDensity 0 := by
  classical
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (apCount A 1 0 N : ℝ) ≤ ε * N := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1:ℝ) / 2 < 1 by norm_num)
    obtain ⟨N0, hN0⟩ := apCount_le A hA.2 k 1 0 le_rfl (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N0] with N hN
    have := hN0 N hN
    have hk' : (1:ℝ) / 2 ^ k < ε / 2 := by rw [one_div, ← inv_pow]; simpa using hk
    have : (0:ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hcount : ∀ N : ℕ, Set.partialDensity A Set.univ N = (apCount A 1 0 N : ℝ) / N := by
    intro N
    have h1 : (A ∩ Set.univ) ∩ Set.Iio N = ↑((Finset.range N).filter (fun n => 0 + 1 * n ∈ A)) := by
      ext n; simp [and_comm]
    have h2 : (Set.univ ∩ Set.Iio N : Set ℕ) = ↑(Finset.range N) := by ext n; simp
    simp only [Set.partialDensity]
    rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]
    rfl
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (key (ε / 2) (half_pos hε))
  refine ⟨N0 + 1, fun N hN => ?_⟩
  rw [hcount, Real.dist_eq, sub_zero]
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have := hN0 N (by omega)
  rw [abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  nlinarith


/-! ## The Erdős–Sárközy construction

Block `k` is `{n : M ≤ n, 2n < 3M, n ≡ 1 (mod L)}` with `L = (2 Q k)!` (divisible by every
earlier element) and `M = Q (k+1) = 2 L R + 1`, where `R` is so large that `f > 4L` from `R` on.
Inside one block `b + c` lies strictly between `2a` and `3a`; across blocks `b ≡ 1 (mod a)`. -/

section Construction

theorem not_dvd_of_lt_of_lt {a x t : ℕ} (h1 : t * a < x) (h2 : x < (t + 1) * a) : ¬ a ∣ x := by
  rintro ⟨u, rfl⟩
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at h1
    · exact h
  have : t < u := lt_of_mul_lt_mul_right (by linarith [mul_comm a u] : t * a < u * a) (Nat.zero_le _)
  have : u < t + 1 := lt_of_mul_lt_mul_right (by linarith [mul_comm a u] : u * a < (t + 1) * a) (Nat.zero_le _)
  omega

/-- The block-start recursion: `g m = 2 (2m)! (R ((2m)!) + 1) + 1`. -/
def blockStart (R : ℕ → ℕ) (m : ℕ) : ℕ := 2 * (2 * m).factorial * (R (2 * m).factorial + 1) + 1

/-- `Q 0 = 2`, `Q (k+1) = blockStart R (Q k)`. -/
def blockSeq (R : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => blockStart R (blockSeq R k)

/-- Membership in block `k`. -/
def InBlock (R : ℕ → ℕ) (k n : ℕ) : Prop :=
  blockSeq R (k + 1) ≤ n ∧ 2 * n < 3 * blockSeq R (k + 1) ∧
    n ≡ 1 [MOD (2 * blockSeq R k).factorial]

variable (R : ℕ → ℕ)

theorem two_mul_le_blockStart (m : ℕ) : 2 * m < blockStart R m := by
  unfold blockStart
  have h1 := Nat.self_le_factorial (2 * m)
  have h2 : 1 ≤ R (2 * m).factorial + 1 := by omega
  have : (2 * m).factorial ≤ (2 * m).factorial * (R (2 * m).factorial + 1) :=
    Nat.le_mul_of_pos_right _ h2
  have e : 2 * (2 * m).factorial * (R (2 * m).factorial + 1) =
      2 * ((2 * m).factorial * (R (2 * m).factorial + 1)) := by ring
  omega

theorem blockSeq_succ_gt (k : ℕ) : 2 * blockSeq R k < blockSeq R (k + 1) :=
  two_mul_le_blockStart R _

theorem blockSeq_ge_two (k : ℕ) : 2 ≤ blockSeq R k := by
  induction k with
  | zero => simp [blockSeq]
  | succ k ih => have := blockSeq_succ_gt R k; omega

theorem blockSeq_mono : Monotone (blockSeq R) :=
  monotone_nat_of_le_succ fun k => by have := blockSeq_succ_gt R k; omega

theorem blockSeq_ge (k : ℕ) : k ≤ blockSeq R k := by
  induction k with
  | zero => simp
  | succ k ih => have := blockSeq_succ_gt R k; omega

/-- Elements of earlier blocks are smaller. -/
theorem InBlock.lt_of_lt {i j a b : ℕ} (ha : InBlock R i a) (hb : InBlock R j b) (hij : i < j) :
    a < b := by
  have h1 : 2 * blockSeq R (i + 1) ≤ 2 * blockSeq R j := by
    have := blockSeq_mono R (show i + 1 ≤ j by omega); omega
  have h2 := blockSeq_succ_gt R j
  have := ha.2.1; have := hb.1
  omega

theorem InBlock.le_of_lt {i j a b : ℕ} (ha : InBlock R i a) (hb : InBlock R j b) (hab : a < b) :
    i ≤ j := by
  by_contra h
  have := InBlock.lt_of_lt R hb ha (by omega)
  omega

/-- An element of a later block is `≡ 1` modulo every element of an earlier block. -/
theorem InBlock.modEq_one {i j a b : ℕ} (ha : InBlock R i a) (hb : InBlock R j b) (hij : i < j) :
    b ≡ 1 [MOD a] := by
  apply Nat.ModEq.of_dvd _ hb.2.2
  apply Nat.dvd_factorial
  · have := blockSeq_ge_two R (i + 1); have := ha.1; omega
  · have := blockSeq_mono R (show i + 1 ≤ j by omega); have := ha.2.1; omega

theorem InBlock.three_le {i a : ℕ} (ha : InBlock R i a) : 3 ≤ a := by
  have := blockSeq_succ_gt R i; have := blockSeq_ge_two R i; have := ha.1; omega

theorem same_block_not_dvd_succ {i a c : ℕ} (ha : InBlock R i a) (hc : InBlock R i c)
    (hac : a < c) : ¬ a ∣ c + 1 := by
  apply not_dvd_of_lt_of_lt (t := 1)
  · omega
  · have := ha.1; have := hc.2.1; have := ha.three_le R; omega

theorem same_block_not_dvd_add {i a b c : ℕ} (ha : InBlock R i a) (hb : InBlock R i b)
    (hc : InBlock R i c) (hab : a < b) (hac : a < c) : ¬ a ∣ b + c := by
  apply not_dvd_of_lt_of_lt (t := 2)
  · omega
  · have := ha.1; have := hb.2.1; have := hc.2.1; omega

theorem isGood_blocks : IsGood {n | ∃ k, InBlock R k n} := by
  refine ⟨?_, ?_⟩
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    have hmem : InBlock R B (blockSeq R (B + 1)) := by
      refine ⟨le_rfl, ?_, ?_⟩
      · have := blockSeq_ge_two R (B + 1); omega
      · show blockStart R (blockSeq R B) ≡ 1 [MOD _]
        unfold blockStart
        exact ((Nat.modEq_iff_dvd' (by omega)).2 ⟨2 * (R (2 * blockSeq R B).factorial + 1), by
          rw [Nat.add_sub_cancel]; ring⟩).symm
    have := hB ⟨B, hmem⟩
    have := blockSeq_ge R (B + 1)
    omega
  · rintro a ⟨i, ha⟩ b ⟨j, hb⟩ c ⟨l, hc⟩ hdvd hab hac
    exfalso
    have hij := InBlock.le_of_lt R ha hb hab
    have hil := InBlock.le_of_lt R ha hc hac
    have h3 := ha.three_le R
    rcases hij.lt_or_eq with hij | rfl <;> rcases hil.lt_or_eq with hil | rfl
    · have hb1 := InBlock.modEq_one R ha hb hij
      have hc1 := InBlock.modEq_one R ha hc hil
      have : 2 ≡ 0 [MOD a] := ((hb1.add hc1).symm.trans
        ((Nat.modEq_zero_iff_dvd).2 hdvd))
      have := Nat.le_of_dvd (by norm_num) ((Nat.modEq_zero_iff_dvd).1 this)
      omega
    · have hb1 := InBlock.modEq_one R ha hb hij
      apply same_block_not_dvd_succ R ha hc hac
      have : c + 1 ≡ c + b [MOD a] := (Nat.ModEq.refl c).add hb1.symm
      exact (Nat.modEq_zero_iff_dvd).1 (this.trans ((Nat.modEq_zero_iff_dvd).2 (by
        rwa [add_comm])))
    · have hc1 := InBlock.modEq_one R ha hc hil
      apply same_block_not_dvd_succ R ha hb hab
      have : b + 1 ≡ b + c [MOD a] := (Nat.ModEq.refl b).add hc1.symm
      exact (Nat.modEq_zero_iff_dvd).1 (this.trans ((Nat.modEq_zero_iff_dvd).2 hdvd))
    · exact same_block_not_dvd_add R ha hb hc hab hac hdvd

end Construction

/--
Given any function $f(x)\to \infty$ as $x\to \infty$ there exists a set $A$ with the property
that there are no distinct $a,b,c \in A$ such that $a \mid (b+c)$ and $b,c > a$, such that there are
infinitely many $N$ such that $$\lvert A\cap\{1,\ldots,N\}\rvert > \frac{N}{f(N)}.
-/
theorem erdos_12.variants.erdos_sarkozy (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) :
    ∃ A, IsGood A ∧ {N : ℕ | (N : ℝ) / f N < (A ∩ Icc 1 N).ncard}.Infinite := by
  choose R hR using fun L : ℕ => eventually_atTop.1 (hf.eventually_ge_atTop (4 * L + 1))
  refine ⟨{n | ∃ k, InBlock R k n}, isGood_blocks R, ?_⟩
  -- witnesses `N_k = M + L R'` with `M = 2 L R' + 1`
  set L : ℕ → ℕ := fun k => (2 * blockSeq R k).factorial
  set R' : ℕ → ℕ := fun k => R (L k) + 1
  set Nk : ℕ → ℕ := fun k => blockSeq R (k + 1) + L k * R' k
  have hM : ∀ k, blockSeq R (k + 1) = 2 * L k * R' k + 1 := fun k => rfl
  have hL : ∀ k, 1 ≤ L k := fun k => Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hR'1 : ∀ k, R (L k) + 1 = R' k := fun k => rfl
  have hmem : ∀ k, Nk k ∈ {N : ℕ | (N : ℝ) / f N < ({n | ∃ k, InBlock R k n} ∩ Icc 1 N).ncard} := by
    intro k
    simp only [Set.mem_ofPred_eq]
    -- count
    have hsub : (Finset.image (fun m => blockSeq R (k + 1) + L k * m) (Finset.range (R' k + 1)) :
        Set ℕ) ⊆ {n | ∃ k, InBlock R k n} ∩ Icc 1 (Nk k) := by
      intro n hn
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      refine ⟨⟨k, ?_, ?_, ?_⟩, ?_, ?_⟩
      · omega
      · rw [hM]
        have : L k * m ≤ L k * R' k := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      · show blockSeq R (k + 1) + L k * m ≡ 1 [MOD L k]
        rw [hM]
        exact ((Nat.modEq_iff_dvd' (by omega)).2 ⟨2 * R' k + m, by
          rw [show 2 * L k * R' k + 1 + L k * m - 1 = 2 * L k * R' k + L k * m by omega]; ring⟩).symm
      · have := blockSeq_ge_two R (k + 1); omega
      · show _ ≤ blockSeq R (k + 1) + L k * R' k
        have : L k * m ≤ L k * R' k := Nat.mul_le_mul_left _ (by omega)
        omega
    have hfin : ({n | ∃ k, InBlock R k n} ∩ Icc 1 (Nk k)).Finite :=
      (Set.finite_Icc 1 (Nk k)).subset Set.inter_subset_right
    have hcard : R' k + 1 ≤ ({n | ∃ k, InBlock R k n} ∩ Icc 1 (Nk k)).ncard := by
      have := Set.ncard_le_ncard hsub hfin
      rwa [Set.ncard_coe_finset, Finset.card_image_of_injective _ (by
        intro x y hxy; simpa [Nat.mul_left_cancel_iff (hL k)] using hxy), Finset.card_range] at this
    -- f is large at `N_k`
    have hfN : 4 * L k + 1 ≤ f (Nk k) := hR (L k) _ (by
      show R (L k) ≤ blockSeq R (k + 1) + L k * R' k
      have : R' k ≤ L k * R' k := Nat.le_mul_of_pos_left _ (hL k)
      have := hR'1 k
      omega)
    have hNk : Nk k ≤ 4 * L k * R' k := by
      show blockSeq R (k + 1) + L k * R' k ≤ _
      rw [hM]
      have : 1 ≤ L k * R' k := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := hL k; omega)
        (by have := hR'1 k; omega))
      nlinarith
    have hfpos : (0:ℝ) < f (Nk k) := by exact_mod_cast (show 0 < f (Nk k) by omega)
    rw [div_lt_iff₀ hfpos]
    have e1 : (Nk k : ℝ) ≤ 4 * L k * R' k := by exact_mod_cast hNk
    have e2 : (4 * L k + 1 : ℝ) ≤ f (Nk k) := by exact_mod_cast hfN
    have e3 : ((R' k + 1 : ℕ) : ℝ) ≤ (({n | ∃ k, InBlock R k n} ∩ Icc 1 (Nk k)).ncard : ℕ) := by
      exact_mod_cast hcard
    push_cast at e3
    have e4 : (0:ℝ) ≤ L k := Nat.cast_nonneg _
    have e5 : (1:ℝ) ≤ R' k := by exact_mod_cast (show 1 ≤ R' k by have := hR'1 k; omega)
    nlinarith
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have := hB (hmem B)
  have : B + 1 ≤ Nk B := by
    have := blockSeq_ge R (B + 1)
    show B + 1 ≤ blockSeq R (B + 1) + _
    omega
  omega

end Erdos12

/-! ## The example `{p² : p ≡ 3 (mod 4)}`

Analytic input: `#{p ≤ y : p ≡ 3 (mod 4)} ≥ y / (2·2⁶⁴·log y)` for large `y`, from an elementary
Mertens estimate mod 4. `Σ_{n≤N} χ₄(n)Λ(n)/n = O(1)` comes from `Σ χ₄(n) log n / n = O(1)`
(alternating), the convolution `χ₄ log / id = (χ₄Λ/id) ∗ (χ₄/id)` and `L(N) = Σ_{m≤N} χ₄(m)/m ≥ 1/2`;
`Σ_{n≤N} Λ(n)/n = log N + O(1)` comes from `log N! = Σ_d Λ(d)⌊N/d⌋`, Stirling and Chebyshev's
`ψ(x) ≤ (log 4 + 4) x`. A window `(y/2⁶⁴, y]` then carries `≥ y/(2⁶⁴ log y)` prime powers
`≡ 3 (mod 4)`, of which at most `(√y+1)(log₂ y+1)` are not prime. -/

namespace Erdos12Ex

open Finset Real
open ArithmeticFunction hiding log

/-- The non-principal character mod 4, as a real function. -/
noncomputable def chi (n : ℕ) : ℝ := if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

theorem chi_eq (n : ℕ) : chi n = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
  unfold chi
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h2 : n % 2 = n % 4 % 2 := (Nat.mod_mod_of_dvd n (by norm_num)).symm
  rw [h2]
  interval_cases n % 4 <;> simp

theorem chi_mul (m n : ℕ) : chi (m * n) = chi m * chi n := by
  simp only [chi_eq]
  have : m * n % 4 = (m % 4) * (n % 4) % 4 := Nat.mul_mod _ _ _
  rw [this]
  have hm : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hn : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases m % 4 <;> interval_cases n % 4 <;> norm_num

theorem chi_zero : chi 0 = 0 := by simp [chi]

theorem abs_chi_le (n : ℕ) : |chi n| ≤ 1 := by
  unfold chi; split_ifs <;> simp

/-- Partial sums of `chi`. -/
noncomputable def chiSum (n : ℕ) : ℝ := ∑ m ∈ range n, chi m

theorem chiSum_eq (n : ℕ) : chiSum n = if n % 4 = 2 ∨ n % 4 = 3 then 1 else 0 := by
  induction n with
  | zero => simp [chiSum]
  | succ n ih =>
    unfold chiSum at ih ⊢
    rw [sum_range_succ, ih, chi_eq]
    have h : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
    rw [h]
    have hn : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases n % 4 <;> norm_num

theorem chiSum_nonneg (n : ℕ) : 0 ≤ chiSum n := by rw [chiSum_eq]; split_ifs <;> norm_num
theorem chiSum_le_one (n : ℕ) : chiSum n ≤ 1 := by rw [chiSum_eq]; split_ifs <;> norm_num

/-- Alternating-sum bound (Abel summation against the bounded partial sums of `chi`). -/
theorem abs_sum_chi_mul_le {h : ℕ → ℝ} {a : ℕ} (h0 : ∀ n, a ≤ n → 0 ≤ h n)
    (hmono : ∀ n, a ≤ n → h (n + 1) ≤ h n) (b : ℕ) :
    |∑ n ∈ Ico a b, chi n * h n| ≤ h a := by
  rcases le_or_gt b a with hba | hab
  · rw [Ico_eq_empty_of_le hba]; simp [h0 a le_rfl]
  -- invariant
  have key : ∀ b, a ≤ b →
      0 ≤ (∑ n ∈ Ico a b, chi n * h n) - chiSum b * h b + chiSum a * h a ∧
      (∑ n ∈ Ico a b, chi n * h n) - chiSum b * h b + chiSum a * h a ≤ h a - h b := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [sum_Ico_succ_top hb]
      have hX : chiSum (b + 1) = chiSum b + chi b := by simp [chiSum, sum_range_succ]
      have e : (∑ n ∈ Ico a b, chi n * h n) + chi b * h b - chiSum (b + 1) * h (b + 1) +
          chiSum a * h a = ((∑ n ∈ Ico a b, chi n * h n) - chiSum b * h b + chiSum a * h a) +
          chiSum (b + 1) * (h b - h (b + 1)) := by rw [hX]; ring
      rw [e]
      have h1 := chiSum_nonneg (b + 1)
      have h2 := chiSum_le_one (b + 1)
      have h3 := hmono b hb
      constructor
      · nlinarith [ih.1]
      · nlinarith [ih.2]
  obtain ⟨k1, k2⟩ := key b hab.le
  have := chiSum_nonneg b; have := chiSum_le_one b
  have := chiSum_nonneg a; have := chiSum_le_one a
  have hb0 := h0 b hab.le; have ha0 := h0 a le_rfl
  rw [abs_le]
  constructor <;> nlinarith

/-- `L(N) = Σ_{m ≤ N} χ(m)/m`. -/
noncomputable def Lsum (N : ℕ) : ℝ := ∑ m ∈ Ioc 0 N, chi m / m

theorem Ioc_eq_Ico (a b : ℕ) : Ioc a b = Ico (a + 1) (b + 1) := by
  ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega

theorem inv_antitone_aux : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) := by
  intro n hn
  apply one_div_le_one_div_of_le (by exact_mod_cast hn) (by push_cast; linarith)

theorem abs_Lsum_sub_le {N N' : ℕ} (h : N ≤ N') : |Lsum N' - Lsum N| ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
  have hsplit : Lsum N' - Lsum N = ∑ m ∈ Ioc N N', chi m * (1 / (m : ℝ)) := by
    unfold Lsum
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le N) h]
    simp [div_eq_mul_inv]
  rw [hsplit, Ioc_eq_Ico]
  exact abs_sum_chi_mul_le (h := fun m => 1 / (m : ℝ)) (fun n _ => by positivity)
    (fun n hn => inv_antitone_aux n (by omega)) _

theorem Lsum_ge {N : ℕ} (hN : 1 ≤ N) : 1 / 2 ≤ Lsum N := by
  have h1 : Lsum 1 = 1 := by simp [Lsum, chi]
  have := abs_Lsum_sub_le hN
  rw [h1] at this
  have := (abs_le.1 this).1
  norm_num at this
  linarith

/-- `G(N) = Σ_{n ≤ N} χ(n) log n / n`. -/
noncomputable def Gsum (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, chi n * log n / n

theorem abs_Gsum_le (N : ℕ) : |Gsum N| ≤ 1 := by
  have hsub : Ico 3 (N + 1) ⊆ Ioc 0 N := by intro n; simp; omega
  have : Gsum N = ∑ n ∈ Ico 3 (N + 1), chi n * (log n / n) := by
    unfold Gsum
    rw [← Finset.sum_subset hsub]
    · simp [mul_div_assoc]
    · intro n hn hn'
      simp at hn hn'
      have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> simp [chi]
  rw [this]
  have he : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  refine (abs_sum_chi_mul_le (h := fun n => log n / n) (fun n hn => ?_) (fun n hn => ?_) _).trans ?_
  · have : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact div_nonneg (log_nonneg this) (by linarith)
  · have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    have := Real.log_div_self_antitoneOn (a := (n:ℝ)) (b := ((n + 1 : ℕ) : ℝ))
      (Set.mem_Ici.2 (he.trans h3)) (Set.mem_Ici.2 (by push_cast; linarith)) (by push_cast; linarith)
    simpa using this
  · show log ((3:ℕ):ℝ) / ((3:ℕ):ℝ) ≤ 1
    rw [div_le_one (by norm_num)]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((3:ℕ):ℝ) by norm_num)
    linarith

/-- `S₁(N) = Σ_{n ≤ N} χ(n) Λ(n)/n`. -/
noncomputable def S1 (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, chi n * Λ n / n

noncomputable def fA : ArithmeticFunction ℝ := ⟨fun n => chi n * Λ n / n, by simp⟩
noncomputable def gA : ArithmeticFunction ℝ := ⟨fun n => chi n / n, by simp⟩

theorem fA_mul_gA (n : ℕ) : (fA * gA) n = chi n * log n / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ArithmeticFunction.mul_apply]
  have : ∀ x ∈ n.divisorsAntidiagonal, fA x.1 * gA x.2 = chi n / n * Λ x.1 := by
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨hx, -⟩ := hx
    have h1 : x.1 ≠ 0 := by rintro h; rw [h] at hx; simp at hx; omega
    have h2 : x.2 ≠ 0 := by rintro h; rw [h] at hx; simp at hx; omega
    simp only [fA, gA, ArithmeticFunction.coe_mk]
    rw [← hx, chi_mul]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum,
    Nat.sum_divisorsAntidiagonal (f := fun a _ => Λ a), vonMangoldt_sum]
  ring

theorem Gsum_eq (N : ℕ) : Gsum N = ∑ d ∈ Ioc 0 N, chi d * Λ d / d * Lsum (N / d) := by
  have := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum fA gA N
  simp only [fA_mul_gA] at this
  rw [Gsum, this]
  rfl

theorem psi_nat_le (N : ℕ) : ∑ d ∈ Ioc 0 N, Λ d ≤ (log 4 + 4) * N := by
  have := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (Nat.cast_nonneg N)
  simpa [Chebyshev.psi] using this

theorem abs_S1_le (N : ℕ) : |S1 N| ≤ 16 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S1]
  have hL := Lsum_ge hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  -- G = L(N) S1 + error
  have hdecomp : Gsum N = Lsum N * S1 N +
      ∑ d ∈ Ioc 0 N, chi d * Λ d / d * (Lsum (N / d) - Lsum N) := by
    rw [Gsum_eq, S1, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d _; ring
  have herr : |∑ d ∈ Ioc 0 N, chi d * Λ d / d * (Lsum (N / d) - Lsum N)| ≤ log 4 + 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ d ∈ Ioc 0 N, |chi d * Λ d / d * (Lsum (N / d) - Lsum N)| ≤ Λ d / N := by
      intro d hd
      rw [Finset.mem_Ioc] at hd
      have hd0 : (0:ℝ) < d := by exact_mod_cast hd.1
      have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
      have h1 : |Lsum (N / d) - Lsum N| ≤ 1 / ((N / d + 1 : ℕ) : ℝ) := by
        rw [abs_sub_comm]; exact abs_Lsum_sub_le (Nat.div_le_self _ _)
      have h2 : 1 / ((N / d + 1 : ℕ) : ℝ) ≤ d / N := by
        rw [div_le_div_iff₀ (by positivity) hNr]
        have : N < d * (N / d + 1) := by
          have := Nat.lt_div_mul_add (a := N) hd.1; linarith [mul_comm d (N / d + 1)]
        have : (N : ℝ) < d * (N / d + 1 : ℕ) := by exact_mod_cast this
        linarith
      rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hΛ, abs_of_pos hd0]
      have hc := abs_chi_le d
      calc |chi d| * Λ d / d * |Lsum (N / d) - Lsum N| ≤ 1 * Λ d / d * (d / N) := by
            gcongr; exact h1.trans h2
        _ = Λ d / N := by field_simp
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.sum_div, div_le_iff₀ hNr]
    exact psi_nat_le N
  have hG := abs_Gsum_le N
  have h4 : log 4 < 2 := by
    have := Real.log_two_lt_d9
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hprod : |Lsum N * S1 N| ≤ 8 := by
    have : Lsum N * S1 N = Gsum N - ∑ d ∈ Ioc 0 N, chi d * Λ d / d * (Lsum (N / d) - Lsum N) := by
      rw [hdecomp]; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    linarith
  rw [abs_mul, abs_of_pos (by linarith)] at hprod
  nlinarith [mul_le_mul_of_nonneg_right hL (abs_nonneg (S1 N))]

theorem log_factorial_eq (N : ℕ) : Real.log (N.factorial : ℕ) = ∑ n ∈ Ioc 0 N, Real.log n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), ← ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos N).ne'), add_comm]

theorem log_factorial_eq_sum_vonMangoldt (N : ℕ) :
    Real.log (N.factorial : ℕ) = ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
  rw [log_factorial_eq, ← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
  simp [ArithmeticFunction.log_apply]

/-- `S₀(N) = Σ_{n ≤ N} Λ(n)/n`. -/
noncomputable def S0 (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n / n

theorem S0_ge {N : ℕ} (hN : 1 ≤ N) : Real.log N - 1 ≤ S0 N := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : Real.log (N.factorial : ℕ) ≤ N * S0 N := by
    rw [log_factorial_eq_sum_vonMangoldt, S0, Finset.mul_sum]
    apply Finset.sum_le_sum; intro d hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.1 hd).1
    have := Nat.cast_div_le (α := ℝ) (m := N) (n := d)
    have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * (N / d) := mul_le_mul_of_nonneg_left this hΛ
      _ = N * (Λ d / d) := by ring
  have h2 := Stirling.le_log_factorial_stirling (n := N) (by omega)
  have h3 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h4 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have : N * (Real.log N - 1) ≤ N * S0 N := by nlinarith
  exact le_of_mul_le_mul_left this hNr

theorem S0_le {N : ℕ} (hN : 1 ≤ N) : S0 N ≤ Real.log N + 6 := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : N * S0 N - ∑ d ∈ Ioc 0 N, Λ d ≤ Real.log (N.factorial : ℕ) := by
    rw [log_factorial_eq_sum_vonMangoldt, S0, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro d hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.1 hd).1
    have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
    have : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
      have h := Nat.lt_div_mul_add (a := N) (Finset.mem_Ioc.1 hd).1
      have h' : (N : ℝ) < (N / d : ℕ) * d + d := by exact_mod_cast h
      rw [div_sub_one hd0.ne', div_le_iff₀ hd0]; linarith
    calc N * (Λ d / d) - Λ d = Λ d * (N / d - 1) := by field_simp
      _ ≤ Λ d * ((N / d : ℕ) : ℝ) := mul_le_mul_of_nonneg_left this hΛ
  have h2 : Real.log (N.factorial : ℕ) ≤ N * Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) (by exact_mod_cast Nat.factorial_le_pow N)
  have h3 := psi_nat_le N
  have h4 : Real.log 4 < 2 := by
    have := Real.log_two_lt_d9
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have : N * S0 N ≤ N * (Real.log N + 6) := by nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- Even part `E(N) = Σ_{n ≤ N, 2 ∣ n} Λ(n)/n` (only powers of two contribute). -/
theorem even_part_le (N : ℕ) : ∑ n ∈ Ioc 0 N with n % 2 = 0, Λ n / n ≤ 2 := by
  rw [← Finset.sum_filter_ne_zero]
  have hsub : {n ∈ {n ∈ Ioc 0 N | n % 2 = 0} | Λ n / n ≠ 0} ⊆ (range (N + 1)).image (2 ^ ·) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨⟨hn0, hnN⟩, hev⟩, hne⟩ := hn
    have hΛ : Λ n ≠ 0 := by rintro h; simp [h] at hne
    obtain ⟨p, k, hp, hk, rfl⟩ := (vonMangoldt_ne_zero_iff.1 hΛ)
    have hp' := hp.nat_prime
    have h2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hev)
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp').1 h2).symm
    subst hp2
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨k, by have := Nat.lt_two_pow_self (n := k); omega, rfl⟩
  have hnn : ∀ n ∈ (range (N + 1)).image (2 ^ ·), 0 ≤ Λ n / n := fun n _ => by
    have := vonMangoldt_nonneg (n := n); positivity
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hnn n hn)).trans ?_
  rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective le_rfl h)]
  refine (Finset.sum_le_sum (g := fun k => (1 / (2:ℝ)) ^ k) fun k _ => ?_).trans
    (sum_geometric_two_le _)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime Nat.prime_two]
    have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    push_cast
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_right this (by positivity)

/-- `T(N) = Σ_{n ≤ N, n ≡ 3 (4)} Λ(n)/n`. -/
noncomputable def T3 (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N with n % 4 = 3, Λ n / n

theorem T3_eq (N : ℕ) :
    T3 N = (S0 N - S1 N) / 2 - (∑ n ∈ Ioc 0 N with n % 2 = 0, Λ n / n) / 2 := by
  unfold T3 S0 S1
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.sum_div,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro n _
  rw [chi_eq]
  have h2 : n % 2 = n % 4 % 2 := (Nat.mod_mod_of_dvd n (by norm_num)).symm
  rw [h2]
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 4 <;> norm_num
  ring

theorem T3_ge {N : ℕ} (hN : 1 ≤ N) : Real.log N / 2 - 10 ≤ T3 N := by
  rw [T3_eq]
  have := S0_ge hN; have := abs_le.1 (abs_S1_le N); have := even_part_le N
  linarith

theorem T3_le {N : ℕ} (hN : 1 ≤ N) : T3 N ≤ Real.log N / 2 + 11 := by
  rw [T3_eq]
  have := S0_le hN; have := abs_le.1 (abs_S1_le N)
  have : 0 ≤ ∑ n ∈ Ioc 0 N with n % 2 = 0, Λ n / n :=
    Finset.sum_nonneg fun n _ => by have := vonMangoldt_nonneg (n := n); positivity
  linarith

/-- The fixed ratio of the dyadic-like window `(y/K, y]`. -/
def Kw : ℕ := 2 ^ 64

theorem Kw_pos : 0 < Kw := by unfold Kw; positivity

theorem log_Kw : 44 ≤ Real.log Kw := by
  unfold Kw
  have := Real.log_two_gt_d9
  rw [Nat.cast_pow, Real.log_pow]; push_cast; nlinarith

/-- Window sum: `Σ_{y/K < n ≤ y, n ≡ 3 (4)} Λ(n)/n ≥ 1`. -/
theorem window_sum_ge {y : ℕ} (hy : Kw ≤ y) :
    1 ≤ ∑ n ∈ Ioc (y / Kw) y with n % 4 = 3, Λ n / n := by
  have hK := Kw_pos
  have hyK : 1 ≤ y / Kw := (Nat.one_le_div_iff hK).2 hy
  have hsplit : ∑ n ∈ Ioc (y / Kw) y with n % 4 = 3, Λ n / n = T3 y - T3 (y / Kw) := by
    unfold T3
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (y / Kw)) (Nat.div_le_self y Kw)]
    ring
  rw [hsplit]
  have h1 := T3_ge (show 1 ≤ y by omega)
  have h2 := T3_le hyK
  have hyKr : (0:ℝ) < ((y / Kw : ℕ) : ℝ) := by exact_mod_cast hyK
  have hKr : (0:ℝ) < (Kw : ℝ) := by exact_mod_cast hK
  have h3 : Real.log ((y / Kw : ℕ) : ℝ) ≤ Real.log y - Real.log Kw := by
    rw [← Real.log_div (by exact_mod_cast (show y ≠ 0 by omega)) hKr.ne']
    exact Real.log_le_log hyKr Nat.cast_div_le
  have := log_Kw
  linarith

/-- The window holds at least `y / (K log y)` prime powers `≡ 3 (mod 4)`. -/
theorem window_card_ge {y : ℕ} (hy : Kw ≤ y) :
    (y : ℝ) / Kw ≤ ((Ioc (y / Kw) y).filter (fun n => n % 4 = 3 ∧ Λ n ≠ 0)).card * Real.log y := by
  have hK := Kw_pos
  have hKr : (0:ℝ) < (Kw : ℝ) := by exact_mod_cast hK
  have hy1 : 2 ≤ y := by have : 2 ≤ Kw := by unfold Kw; norm_num
                         omega
  have hlogy : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  set F := (Ioc (y / Kw) y).filter (fun n => n % 4 = 3 ∧ Λ n ≠ 0)
  have hsum : ∑ n ∈ Ioc (y / Kw) y with n % 4 = 3, Λ n / n = ∑ n ∈ F, Λ n / n := by
    simp only [F]
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro n _
    by_cases h3 : n % 4 = 3 <;> by_cases hΛ : Λ n = 0 <;> simp [h3, hΛ]
  have hterm : ∀ n ∈ F, Λ n / n ≤ Real.log y / ((y / Kw : ℕ) + 1 : ℕ) := by
    intro n hn
    simp only [F, Finset.mem_filter, Finset.mem_Ioc] at hn
    have hn1 : ((y / Kw : ℕ) + 1 : ℕ) ≤ n := hn.1.1
    have hnpos : (0:ℝ) < ((y / Kw : ℕ) + 1 : ℕ) := by positivity
    have hΛ : Λ n ≤ Real.log y := vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hn.1.2))
    have hΛ0 : 0 ≤ Λ n := vonMangoldt_nonneg
    calc Λ n / n ≤ Real.log y / n := div_le_div_of_nonneg_right hΛ (by positivity)
      _ ≤ Real.log y / ((y / Kw : ℕ) + 1 : ℕ) :=
        div_le_div_of_nonneg_left hlogy.le hnpos (by exact_mod_cast hn1)
  have hle := Finset.sum_le_card_nsmul F _ _ hterm
  rw [nsmul_eq_mul, ← hsum] at hle
  have hw := window_sum_ge hy
  have hden : (y : ℝ) / Kw ≤ ((y / Kw : ℕ) + 1 : ℕ) := by
    rw [div_le_iff₀ hKr]
    have := Nat.lt_div_mul_add (a := y) hK
    have : (y : ℝ) < (y / Kw : ℕ) * Kw + Kw := by exact_mod_cast this
    push_cast; nlinarith
  have hpos : (0:ℝ) < ((y / Kw : ℕ) + 1 : ℕ) := by positivity
  have : 1 ≤ F.card * Real.log y / ((y / Kw : ℕ) + 1 : ℕ) := by
    rw [mul_div_assoc]; linarith
  rw [le_div_iff₀ hpos] at this
  linarith

/-- Prime powers that are not primes are few. -/
theorem card_primePow_not_prime_le (y : ℕ) :
    ((Icc 1 y).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤
      (Nat.sqrt y + 1) * (Nat.log 2 y + 1) := by
  have hsub : (Icc 1 y).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆
      ((range (Nat.sqrt y + 1)) ×ˢ (range (Nat.log 2 y + 1))).image (fun q => q.1 ^ q.2) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hny⟩, hpp, hnp⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hp' := hp.nat_prime
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst this; exact hnp (by simpa using hp')
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    refine ⟨(p, k), ⟨?_, ?_⟩, rfl⟩
    · have : p * p ≤ y := le_trans (by
        calc p * p = p ^ 2 := by ring
          _ ≤ p ^ k := Nat.pow_le_pow_right hp'.pos hk2) hny
      exact Nat.lt_succ_of_le (Nat.le_sqrt.2 this)
    · have : 2 ^ k ≤ y := le_trans (Nat.pow_le_pow_left hp'.two_le k) hny
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) this)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- Primes `≡ 3 (mod 4)` up to `y`. -/
noncomputable def P3 (y : ℕ) : Finset ℕ := (Icc 1 y).filter (fun n => n.Prime ∧ n % 4 = 3)

theorem window_sub (y : ℕ) :
    ((Ioc (y / Kw) y).filter (fun n => n % 4 = 3 ∧ Λ n ≠ 0)).card ≤
      (P3 y).card + (Nat.sqrt y + 1) * (Nat.log 2 y + 1) := by
  refine le_trans ?_ (Nat.add_le_add_left (card_primePow_not_prime_le y) _)
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
  obtain ⟨⟨hn1, hny⟩, h3, hΛ⟩ := hn
  have hpp := vonMangoldt_ne_zero_iff.1 hΛ
  simp only [P3, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  by_cases hp : n.Prime
  · exact Or.inl ⟨⟨by omega, hny⟩, hp, h3⟩
  · exact Or.inr ⟨⟨by omega, hny⟩, hpp, hp⟩

/-- Chebyshev-type lower bound for primes `≡ 3 (mod 4)`:
`#{p ≤ y : p ≡ 3 (4)} ≥ y / (2 K log y)` for all large `y`. -/
theorem P3_card_ge : ∀ᶠ y : ℕ in Filter.atTop,
    (y : ℝ) / (2 * Kw * Real.log y) ≤ (P3 y).card := by
  have hK := Kw_pos
  have hKr : (0:ℝ) < (Kw : ℝ) := by exact_mod_cast hK
  -- √y (log y)² = o(y)
  have hlo : (fun x : ℝ => √x * Real.log x ^ 2) =o[Filter.atTop] (fun x : ℝ => x) := by
    have h1 : (fun x : ℝ => Real.log x) =o[Filter.atTop] (fun x : ℝ => x ^ (1/4 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have h2 := h1.pow (n := 2) (by norm_num)
    have h3 := (Asymptotics.isBigO_refl (fun x : ℝ => √x) Filter.atTop).mul_isLittleO h2
    refine h3.congr' (Filter.Eventually.of_forall fun x => rfl) ?_
    filter_upwards [Filter.eventually_ge_atTop 0] with x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Real.sqrt_eq_rpow, ← Real.rpow_add' hx (by norm_num)]
    norm_num
  have hb := hlo.bound (c := 1 / (12 * Kw)) (by positivity)
  have hb' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hb
  filter_upwards [hb', Filter.eventually_ge_atTop Kw, Filter.eventually_ge_atTop 3] with y hy hyK hy3
  have hyr : (3:ℝ) ≤ y := by exact_mod_cast hy3
  have hlogy : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hsq1 : 1 ≤ √(y:ℝ) := Real.one_le_sqrt.2 (by linarith)
  simp only [Real.norm_eq_abs] at hy
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hy
  have hw := window_card_ge hyK
  have hs := window_sub y
  -- bound the non-prime part
  have hsqrt : (Nat.sqrt y : ℝ) ≤ √(y:ℝ) := Real.nat_sqrt_le_real_sqrt
  have hlog2 : (Nat.log 2 y : ℝ) ≤ 2 * Real.log y := by
    have h := Nat.pow_log_le_self 2 (show y ≠ 0 by omega)
    have h' : ((2 ^ Nat.log 2 y : ℕ) : ℝ) ≤ y := by exact_mod_cast h
    have := Real.log_le_log (by positivity) h'
    push_cast at this
    rw [Real.log_pow] at this
    have := Real.log_two_gt_d9
    nlinarith
  have hQ : (((Nat.sqrt y + 1) * (Nat.log 2 y + 1) : ℕ) : ℝ) ≤ 6 * √(y:ℝ) * Real.log y := by
    push_cast
    have e1 : (Nat.sqrt y : ℝ) + 1 ≤ 2 * √(y:ℝ) := by linarith
    have e2 : (Nat.log 2 y : ℝ) + 1 ≤ 3 * Real.log y := by linarith
    calc ((Nat.sqrt y : ℝ) + 1) * ((Nat.log 2 y : ℝ) + 1) ≤ (2 * √(y:ℝ)) * (3 * Real.log y) :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = 6 * √(y:ℝ) * Real.log y := by ring
  have hs' : (((Ioc (y / Kw) y).filter (fun n => n % 4 = 3 ∧ Λ n ≠ 0)).card : ℝ) ≤
      (P3 y).card + 6 * √(y:ℝ) * Real.log y := by
    have : (((Ioc (y / Kw) y).filter (fun n => n % 4 = 3 ∧ Λ n ≠ 0)).card : ℝ) ≤
        (P3 y).card + (((Nat.sqrt y + 1) * (Nat.log 2 y + 1) : ℕ) : ℝ) := by exact_mod_cast hs
    linarith
  have hlogpos : 0 < Real.log y := by linarith
  rw [div_le_iff₀ (by positivity)]
  -- y/K ≤ card·log y ≤ (P + 6√y log y) log y,  and 6√y (log y)² ≤ y/(2K)
  have hA : (y : ℝ) / Kw ≤ ((P3 y).card + 6 * √(y:ℝ) * Real.log y) * Real.log y :=
    hw.trans (mul_le_mul_of_nonneg_right hs' hlogpos.le)
  have hB : 6 * √(y:ℝ) * Real.log y * Real.log y ≤ (y : ℝ) / (2 * Kw) := by
    have : 6 * (√(y:ℝ) * Real.log y ^ 2) ≤ 6 * (1 / (12 * Kw) * y) := by linarith
    calc 6 * √(y:ℝ) * Real.log y * Real.log y = 6 * (√(y:ℝ) * Real.log y ^ 2) := by ring
      _ ≤ 6 * (1 / (12 * Kw) * y) := this
      _ = (y : ℝ) / (2 * Kw) := by field_simp; ring
  have hC : (y : ℝ) / (2 * Kw) ≤ (P3 y).card * Real.log y := by
    have e : (y : ℝ) / Kw = (y : ℝ) / (2 * Kw) + (y : ℝ) / (2 * Kw) := by field_simp; ring
    nlinarith
  have e : (y : ℝ) / (2 * Kw) = y / (2 * Kw * Real.log y) * Real.log y := by
    field_simp
  calc (y : ℝ) = (y : ℝ) / (2 * Kw * Real.log y) * (2 * Kw * Real.log y) := by field_simp
    _ ≤ (P3 y).card * (2 * Kw * Real.log y) := by
      have : (y : ℝ) / (2 * Kw * Real.log y) ≤ (P3 y).card := by
        rw [div_le_iff₀ (by positivity)]
        calc (y : ℝ) = 2 * Kw * ((y : ℝ) / (2 * Kw)) := by field_simp
          _ ≤ 2 * Kw * ((P3 y).card * Real.log y) := by gcongr
          _ = (P3 y).card * (2 * Kw * Real.log y) := by ring
      exact mul_le_mul_of_nonneg_right this (by positivity)

end Erdos12Ex

namespace Erdos12

open Set

theorem exampleSet_isGood :
    IsGood {p ^ 2 | (p : ℕ) (_ : p.Prime) (_ : p ≡ 3 [MOD 4])} := by
  refine ⟨?_, ?_⟩
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    have hu : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
    obtain ⟨p, hpB, hp, hp3⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu B
    have hp3' : p ≡ 3 [MOD 4] := by
      have : ((p : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by simpa using hp3
      exact (ZMod.natCast_eq_natCast_iff' p 3 4).1 this
    have := hB ⟨p, hp, hp3', rfl⟩
    nlinarith
  · rintro a ⟨p, hp, hp3, rfl⟩ b ⟨q, hq, hq3, rfl⟩ c ⟨r, hr, hr3, rfl⟩ hdvd hab hac
    exfalso
    have hpq : p ∣ q := by
      have := Fact.mk hp
      by_contra hnd
      have hq0 : ((q : ℕ) : ZMod p) ≠ 0 := by
        rwa [Ne, ZMod.natCast_eq_zero_iff]
      have hsum : ((q ^ 2 + r ^ 2 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 ((Dvd.intro_left _ (pow_two p).symm).trans hdvd)
      push_cast at hsum
      have : ((r : ℕ) : ZMod p) ^ 2 = -((q : ℕ) : ZMod p) ^ 2 := by linear_combination hsum
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hq0 this hp3
    have := (Nat.prime_dvd_prime_iff_eq hp hq).1 hpq
    subst this
    exact lt_irrefl _ hab

/-- Lower bound: `#A ∩ [1,N] · log N / √N ≥ 1 / (2K)` eventually. -/
theorem example_lower :
    ∀ᶠ N : ℕ in atTop, (1 : ℝ) / (2 * Erdos12Ex.Kw) ≤
      ({p ^ 2 | (p : ℕ) (_ : p.Prime) (_ : p ≡ 3 [MOD 4])} ∩ Icc 1 N).ncard *
        (N : ℝ).log / √N := by
  have hsq : Tendsto Nat.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; exact ⟨b * b, fun n hn => Nat.le_sqrt.2 hn⟩
  have hK : (0:ℝ) < Erdos12Ex.Kw := by exact_mod_cast Erdos12Ex.Kw_pos
  filter_upwards [hsq.eventually Erdos12Ex.P3_card_ge, hsq.eventually (eventually_ge_atTop 2)]
    with N hP hy2
  set y := Nat.sqrt N
  have hyr : (2:ℝ) ≤ y := by exact_mod_cast hy2
  have hN1 : 1 ≤ N := by
    have := Nat.sqrt_le_self N; omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hsqN : 0 < √(N:ℝ) := Real.sqrt_pos.2 (by linarith)
  have hyle : (y:ℝ) ≤ √(N:ℝ) := Real.nat_sqrt_le_real_sqrt
  have hyge : √(N:ℝ) ≤ y + 1 := Real.real_sqrt_le_nat_sqrt_succ
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogN : Real.log N = 2 * Real.log √(N:ℝ) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have hlogyN : Real.log y ≤ Real.log √(N:ℝ) := Real.log_le_log (by linarith) hyle
  -- the count
  have hcount : ((Erdos12Ex.P3 y).card : ℝ) ≤
      ({p ^ 2 | (p : ℕ) (_ : p.Prime) (_ : p ≡ 3 [MOD 4])} ∩ Icc 1 N).ncard := by
    have hsub : (((Erdos12Ex.P3 y).image (· ^ 2) : Finset ℕ) : Set ℕ) ⊆
        {p ^ 2 | (p : ℕ) (_ : p.Prime) (_ : p ≡ 3 [MOD 4])} ∩ Icc 1 N := by
      intro n hn
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Erdos12Ex.P3,
        Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨p, ⟨⟨hp1, hpy⟩, hp, hp3⟩, rfl⟩ := hn
      refine ⟨⟨p, hp, hp3, rfl⟩, ?_, ?_⟩
      · exact Nat.one_le_pow _ _ hp.pos
      · have := Nat.sqrt_le' N
        calc p ^ 2 = p * p := by ring
          _ ≤ y * y := Nat.mul_le_mul hpy hpy
          _ ≤ N := by simpa [sq] using this
    have hfin : ({p ^ 2 | (p : ℕ) (_ : p.Prime) (_ : p ≡ 3 [MOD 4])} ∩ Icc 1 N).Finite :=
      (Set.finite_Icc 1 N).subset Set.inter_subset_right
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _
      (Nat.pow_left_injective (by norm_num))] at this
    exact_mod_cast this
  have hP' : (y : ℝ) / (2 * Erdos12Ex.Kw * Real.log y) * Real.log N / √N ≤
      ({p ^ 2 | (p : ℕ) (_ : p.Prime) (_ : p ≡ 3 [MOD 4])} ∩ Icc 1 N).ncard * Real.log N / √N := by
    have hlN : 0 ≤ Real.log N := Real.log_nonneg hNr
    gcongr
    exact hP.trans hcount
  refine le_trans ?_ hP'
  have hden : 0 < 2 * (Erdos12Ex.Kw : ℝ) * Real.log y := by positivity
  have key : √(N:ℝ) * Real.log y ≤ y * Real.log N := by
    rw [hlogN]
    have h1 : 0 ≤ Real.log √(N:ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlogyN hsqN.le, mul_le_mul_of_nonneg_right
      (show √(N:ℝ) ≤ 2 * y by linarith) h1]
  rw [div_mul_eq_mul_div, div_div, le_div_iff₀ (by positivity)]
  calc 1 / (2 * (Erdos12Ex.Kw : ℝ)) * (2 * Erdos12Ex.Kw * Real.log y * √(N:ℝ))
      = √(N:ℝ) * Real.log y := by field_simp
    _ ≤ y * Real.log N := key

/-- Upper bound: `#A ∩ [1,N] · log N / √N ≤ 2 (log 4 + 1)` eventually. -/
theorem example_upper :
    ∀ᶠ N : ℕ in atTop,
      ({p ^ 2 | (p : ℕ) (_ : p.Prime) (_ : p ≡ 3 [MOD 4])} ∩ Icc 1 N).ncard *
        (N : ℝ).log / √N ≤ 2 * (Real.log 4 + 1) := by
  have hs : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos),
    eventually_ge_atTop 4] with N hπ hN4
  have hNr : (4:ℝ) ≤ N := by exact_mod_cast hN4
  have hsqN : 2 ≤ √(N:ℝ) := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hNr
  have hlogs : 0 < Real.log √(N:ℝ) := Real.log_pos (by linarith)
  have hlogN : Real.log N = 2 * Real.log √(N:ℝ) := by
    rw [Real.log_sqrt (by linarith)]; ring
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt] at hπ
  -- count ≤ π(√N)
  have hcount : ({p ^ 2 | (p : ℕ) (_ : p.Prime) (_ : p ≡ 3 [MOD 4])} ∩ Icc 1 N).ncard ≤
      Nat.primeCounting (Nat.sqrt N) := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn Nat.sqrt
    · rintro n ⟨⟨p, hp, _, rfl⟩, _, hpN⟩
      simp only [Finset.mem_coe, Nat.mem_primesLE]
      rw [show p ^ 2 = p * p by ring, Nat.sqrt_eq]
      exact ⟨Nat.le_sqrt.2 (by nlinarith), hp⟩
    · rintro n ⟨⟨p, _, _, rfl⟩, _⟩ m ⟨⟨q, _, _, rfl⟩, _⟩ h
      simp only [show ∀ x : ℕ, x ^ 2 = x * x from fun x => by ring, Nat.sqrt_eq] at h
      rw [h]
  have hc : (({p ^ 2 | (p : ℕ) (_ : p.Prime) (_ : p ≡ 3 [MOD 4])} ∩ Icc 1 N).ncard : ℝ) ≤
      (Real.log 4 + 1) * √(N:ℝ) / Real.log √(N:ℝ) := by
    have : ((Nat.primeCounting (Nat.sqrt N) : ℕ) : ℝ) ≤ (Real.log 4 + 1) * √(N:ℝ) / Real.log √(N:ℝ) :=
      hπ
    exact le_trans (by exact_mod_cast hcount) this
  have hpos : 0 < √(N:ℝ) := by linarith
  rw [div_le_iff₀ hpos, hlogN]
  have h4 : 0 ≤ Real.log 4 + 1 := by have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); linarith
  calc _ = (({p ^ 2 | (p : ℕ) (_ : p.Prime) (_ : p ≡ 3 [MOD 4])} ∩ Icc 1 N).ncard : ℝ) *
        (2 * Real.log √(N:ℝ)) := rfl
    _ ≤ (Real.log 4 + 1) * √(N:ℝ) / Real.log √(N:ℝ) * (2 * Real.log √(N:ℝ)) := by gcongr
    _ = 2 * (Real.log 4 + 1) * √(N:ℝ) := by field_simp

/--
An example of an $A$ with the property that there are no distinct $a,b,c \in A$ such that
$a \mid (b+c)$ and $b,c > a$ and such that
$$\liminf \frac{\lvert A\cap\{1,\ldots,N\}\rvert}{N^{1/2}}\log N > 0$$
is given by the set of $p^2$, where $p\equiv 3\pmod{4}$ is prime.
-/
theorem erdos_12.variants.example (A : Set ℕ)
    (hA : A = {p ^ 2 | (p : ℕ) (_ : p.Prime) (_ : p ≡ 3 [MOD 4])}) :
    IsGood A ∧ 0 < atTop.liminf (fun (N : ℕ) ↦ (A ∩ Icc 1 N).ncard * (N : ℝ).log / √N) := by
  subst hA
  refine ⟨exampleSet_isGood, ?_⟩
  have hK : (0:ℝ) < Erdos12Ex.Kw := by exact_mod_cast Erdos12Ex.Kw_pos
  refine lt_of_lt_of_le (by positivity : (0:ℝ) < 1 / (2 * Erdos12Ex.Kw)) ?_
  exact le_liminf_of_le (isBoundedUnder_of_eventually_le example_upper).isCoboundedUnder_ge
    example_lower

end Erdos12
