module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 195: permutations of `ℤ` without monotone 5-term progressions

We prove `Erdos195.erdos_195.variants.leq_4_bound` (Adenwalla's bound `k ≤ 4`) and, as a
corollary, `Erdos195.erdos_195.variants.leq_5_bound` (Geneson's bound `k ≤ 5`). Statements and
the definitions they use are copied from `google-deepmind/formal-conjectures` @ `5df6107b116f`
(`FormalConjectures/ErdosProblems/195.lean` and
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`).

The permutation used here is our own block construction (the papers [Ge19], [Ad22] were not
consulted). Order `ℤ` as
`0, P₀, Q₀, P₁, Q₁, …` where `Pₗ = [8^l, 8^(l+1))` and `Qₗ = -Pₗ`, and order each block by the
2-adic order (`x` before `y` iff bit `v₂(y - x)` of `x` is `0`), reversed on the blocks with
`⌊blk/2⌋` odd. Two facts drive the proof:

* **pair parity** (`kill`): if `x, x+e` lie in one block and `x+ke, x+(k+1)e` in another, and both
  pairs appear in increasing order, then `⌊b/2⌋ + ⌊b'/2⌋ + k` is even. In particular (`k = 1`,
  same block) no block contains three consecutive terms of a monotone progression;
* **magnitudes**: a monotone progression has at most two terms on the side of `0` it leaves, and
  its four remaining terms lie in two consecutive levels, where the pair-parity fact kills it.

The final case split is linear arithmetic, discharged by `omega`.

*References:*
- [Ad22] Adenwalla, S., Avoiding Monotone Arithmetic Progressions in Permutations of Integers.
  arXiv:2211.04451 (2022).
- [Ge19] Geneson, Jesse, Forbidden arithmetic progressions in permutations of subsets of the
  integers. Discrete Math. (2019), 1489-1491.
-/

@[expose] public section

section APDefs

variable {α : Type*} [AddCommMonoid α]

/--
A list version of `Set.IsAPOfLengthWith`. Useful when order preservation is required, for example
when considering images under arbitrary functions.
-/
def List.IsAPOfLengthWith (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n ↦ a + n • d) ∨ s = (List.range l).reverse.map (fun n ↦ a + n • d)

/--
A list version of `Set.IsAPOfLength`. Useful when order preservation is required, for example
when considering images under arbitrary functions.
-/
def List.IsAPOfLength (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/--
A function `f : β → α` has a monotone `k`-term arithmetic progression if there exists a choice
of indices `b 1 < b 2 < ... < b k` such that the subsequence `f (b i)` forms an increasing or
decreasing arithmetic progression of length `k`.
-/
def HasMonotoneAP {β : Type*} [Preorder β] (f : β → α) (k : ℕ) : Prop :=
  ∃ l : List β, (l.map f).IsAPOfLength k ∧ l.Pairwise (· < ·)

end APDefs

namespace Erdos195

namespace Construction

/-! ### Truncated 2-adic bit reversal -/

/-- `rev K x` reads the lowest `K` binary digits of `x` (2-adically) in reverse order. -/
def rev : ℕ → ℤ → ℕ
  | 0, _ => 0
  | K + 1, x => (x % 2).toNat * 2 ^ K + rev K (x / 2)

lemma rev_lt : ∀ (K : ℕ) (x : ℤ), rev K x < 2 ^ K
  | 0, _ => by simp [rev]
  | K + 1, x => by
      have h := rev_lt K (x / 2)
      simp only [rev, pow_succ]
      rcases Int.emod_two_eq_zero_or_one x with h2 | h2 <;> rw [h2] <;> simp <;> omega

/-- Comparison of bit reversals: it is decided by bit `v` of `x`, where `2^v ‖ (y - x)`. -/
lemma rev_lt_iff : ∀ (v K : ℕ) (x o : ℤ), v < K → o % 2 = 1 →
    (rev K x < rev K (x + 2 ^ v * o) ↔ (x / 2 ^ v) % 2 = 0)
  | _, 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, K + 1, x, o, _, ho => by
      simp only [pow_zero, one_mul, Int.ediv_one, rev]
      have h1 := rev_lt K (x / 2)
      have h2 := rev_lt K ((x + o) / 2)
      rcases Int.emod_two_eq_zero_or_one x with hx | hx
      · have hy : (x + o) % 2 = 1 := by omega
        rw [hx, hy]; simp; omega
      · have hy : (x + o) % 2 = 0 := by omega
        rw [hx, hy]; simp; omega
  | v + 1, K + 1, x, o, h, ho => by
      have ih := rev_lt_iff v K (x / 2) o (by omega) ho
      have hm : (x + 2 ^ (v + 1) * o) % 2 = x % 2 := by
        rw [pow_succ, mul_comm (2 ^ v : ℤ) 2, mul_assoc, Int.add_mul_emod_self_left]
      have hd : (x + 2 ^ (v + 1) * o) / 2 = x / 2 + 2 ^ v * o := by
        rw [pow_succ, mul_comm (2 ^ v : ℤ) 2, mul_assoc, Int.add_mul_ediv_left _ _ (by norm_num)]
      have hx : x / 2 ^ (v + 1) = x / 2 / 2 ^ v := by
        rw [Int.ediv_ediv_of_nonneg (by norm_num), pow_succ, mul_comm]
      simp only [rev, hm, hd, hx]
      rw [← ih]
      omega

/-! ### Blocks and the rank function -/

/-- The level of `x ≠ 0`: `8 ^ lv x ≤ |x| < 8 ^ (lv x + 1)`. -/
def lv (x : ℤ) : ℕ := Nat.log 8 x.natAbs

/-- Block index: `0 ↦ 0`, `Pₗ ↦ 2l+1`, `Qₗ ↦ 2l+2`. Blocks are listed in this order. -/
def blk (x : ℤ) : ℕ := if x = 0 then 0 else if 0 < x then 2 * lv x + 1 else 2 * lv x + 2

/-- Number of binary digits used inside the block of `x`. -/
def KK (x : ℤ) : ℕ := 3 * blk x + 3

/-- Position of `x` in the arrangement, up to an order isomorphism. -/
def rk (x : ℤ) : ℕ :=
  2 ^ KK x + (if (blk x / 2) % 2 = 1 then 2 ^ KK x - 1 - rev (KK x) x else rev (KK x) x)

lemma lv_bounds (x : ℤ) (hx : x ≠ 0) :
    (8 : ℤ) ^ lv x ≤ (x.natAbs : ℤ) ∧ (x.natAbs : ℤ) < 8 * 8 ^ lv x := by
  have h1 := Nat.pow_log_le_self 8 (Int.natAbs_ne_zero.mpr hx)
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 8) x.natAbs
  unfold lv
  constructor
  · exact_mod_cast h1
  · rw [Nat.pow_succ] at h2
    have : ((8 ^ Nat.log 8 x.natAbs * 8 : ℕ) : ℤ) = 8 * 8 ^ Nat.log 8 x.natAbs := by
      push_cast; ring
    rw [← this]; exact_mod_cast h2

/-- The facts about a single term that the final `omega` uses. -/
lemma blk_facts (x : ℤ) :
    (x = 0 ∧ blk x = 0 ∧ lv x = 0) ∨
    (0 < x ∧ blk x = 2 * lv x + 1 ∧ (8 : ℤ) ^ lv x ≤ x ∧ x < 8 * 8 ^ lv x) ∨
    (x < 0 ∧ blk x = 2 * lv x + 2 ∧ (8 : ℤ) ^ lv x ≤ -x ∧ -x < 8 * 8 ^ lv x) := by
  rcases lt_trichotomy x 0 with h | h | h
  · right; right
    have hb := lv_bounds x h.ne
    have : (x.natAbs : ℤ) = -x := Int.ofNat_natAbs_of_nonpos h.le
    refine ⟨h, by simp [blk, h.ne, not_lt.mpr h.le], ?_, ?_⟩ <;> omega
  · left; simp [h, blk, lv]
  · right; left
    have hb := lv_bounds x h.ne'
    have : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg h.le
    refine ⟨h, by simp [blk, h.ne', h], ?_, ?_⟩ <;> omega

/-- Comparison facts between the levels of two terms. -/
lemma pow_facts (l m : ℕ) :
    (0 : ℤ) < 8 ^ l ∧ (l < m → 8 * (8 : ℤ) ^ l ≤ 8 ^ m) ∧ (l = m → (8 : ℤ) ^ l = 8 ^ m) ∧
    (l + 2 ≤ m → 64 * (8 : ℤ) ^ l ≤ 8 ^ m) := by
  refine ⟨by positivity, fun h => ?_, fun h => by rw [h], fun h => ?_⟩
  · calc 8 * (8 : ℤ) ^ l = 8 ^ (l + 1) := by ring
      _ ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) h
  · calc 64 * (8 : ℤ) ^ l = 8 ^ (l + 2) := by ring
      _ ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) h

lemma inner_lt (x : ℤ) :
    (if (blk x / 2) % 2 = 1 then 2 ^ KK x - 1 - rev (KK x) x else rev (KK x) x) < 2 ^ KK x := by
  have h := rev_lt (KK x) x
  have : 0 < 2 ^ KK x := by positivity
  split_ifs <;> omega

lemma rk_lt_of_blk_lt {x y : ℤ} (h : blk x < blk y) : rk x < rk y := by
  have h1 := inner_lt x
  have h2 : 2 ^ KK x * 2 ≤ 2 ^ KK y := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by unfold KK; omega)
  unfold rk; omega

lemma blk_le_of_rk_lt {x y : ℤ} (h : rk x < rk y) : blk x ≤ blk y := by
  by_contra h'
  exact absurd (rk_lt_of_blk_lt (not_le.mp h')) (not_lt.mpr h.le)

/-- Within one block, the difference of two terms is below `2 ^ KK`. -/
lemma diff_lt {x y : ℤ} (h : blk x = blk y) : |y - x| < 2 ^ KK x := by
  have hx := blk_facts x
  have hy := blk_facts y
  have hK : (8 : ℤ) * 8 ^ lv x ≤ 2 ^ KK x := by
    calc (8 : ℤ) * 8 ^ lv x = 2 ^ (3 * lv x + 3) := by rw [pow_add, pow_mul]; ring
      _ ≤ 2 ^ KK x := pow_le_pow_right₀ (by norm_num) (by unfold KK; rcases hx with h | h | h <;> omega)
  have hpos : (0 : ℤ) < 2 ^ KK x := by positivity
  have hl : lv x = lv y → (8 : ℤ) ^ lv x = 8 ^ lv y := fun e => by rw [e]
  rw [abs_lt]; constructor <;> rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    omega

/-- Every nonzero integer is `2 ^ v * o` with `o` odd and `2 ^ v ≤ |e|`. -/
lemma two_adic_split {e : ℤ} (he : e ≠ 0) : ∃ v : ℕ, ∃ o : ℤ, e = 2 ^ v * o ∧ o % 2 = 1 ∧
    (2 : ℤ) ^ v ≤ |e| := by
  obtain ⟨v, m, hm, hn⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr he)
  have hm1 : 1 ≤ m := hm.pos
  have hmod : (m : ℤ) % 2 = 1 := by
    obtain ⟨r, rfl⟩ := hm; push_cast; omega
  have hab : (e.natAbs : ℤ) = 2 ^ v * m := by rw [hn]; push_cast; ring
  have hle : (2 : ℤ) ^ v ≤ |e| := by
    rw [Int.abs_eq_natAbs, hab]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm1)
  rcases lt_or_gt_of_ne he with h | h
  · refine ⟨v, -(m : ℤ), ?_, by omega, hle⟩
    have : (e.natAbs : ℤ) = -e := Int.ofNat_natAbs_of_nonpos h.le
    linarith
  · refine ⟨v, m, ?_, hmod, hle⟩
    have : (e.natAbs : ℤ) = e := Int.natAbs_of_nonneg h.le
    linarith

lemma v_lt {x e : ℤ} {v : ℕ} (h : blk x = blk (x + e)) (hv : (2 : ℤ) ^ v ≤ |e|) : v < KK x := by
  have := diff_lt h
  rw [add_sub_cancel_left] at this
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp (lt_of_le_of_lt hv this)

/-- Order of two terms in a common block. -/
lemma rk_pair {x : ℤ} {v : ℕ} {o : ℤ} (ho : o % 2 = 1) (hb : blk x = blk (x + 2 ^ v * o))
    (hv : v < KK x) :
    rk x < rk (x + 2 ^ v * o) ↔ ((x / 2 ^ v) % 2 + blk x / 2) % 2 = 0 := by
  have hK : KK (x + 2 ^ v * o) = KK x := by unfold KK; rw [hb]
  have h1 := rev_lt (KK x) x
  have h2 := rev_lt (KK x) (x + 2 ^ v * o)
  have hshift : (x + 2 ^ v * o) / 2 ^ v = x / 2 ^ v + o :=
    Int.add_mul_ediv_left _ _ (by positivity)
  unfold rk
  rw [hK, ← hb]
  split_ifs with hflip
  · -- reversed block
    have hback := rev_lt_iff v (KK x) (x + 2 ^ v * o) (-o) hv (by omega)
    have e : x + 2 ^ v * o + 2 ^ v * -o = x := by ring
    rw [e, hshift] at hback
    constructor
    · intro h
      have : rev (KK x) (x + 2 ^ v * o) < rev (KK x) x := by omega
      have := hback.mp this
      omega
    · intro h
      have : rev (KK x) (x + 2 ^ v * o) < rev (KK x) x := hback.mpr (by omega)
      omega
  · have := rev_lt_iff v (KK x) x o hv ho
    constructor
    · intro h
      have := this.mp (by omega)
      omega
    · intro h
      have := this.mpr (by omega)
      omega

lemma rk_injective : Function.Injective rk := by
  intro x y hxy
  have hb : blk x = blk y := by
    rcases lt_trichotomy (blk x) (blk y) with h | h | h
    · exact absurd hxy (rk_lt_of_blk_lt h).ne
    · exact h
    · exact absurd hxy (rk_lt_of_blk_lt h).ne'
  by_contra hne
  obtain ⟨v, o, he, ho, hv⟩ := two_adic_split (sub_ne_zero.mpr (Ne.symm hne))
  have hy : y = x + 2 ^ v * o := by rw [← he]; ring
  have hb' : blk x = blk (x + 2 ^ v * o) := hy ▸ hb
  have hvK : v < KK x := v_lt (e := 2 ^ v * o) hb' (by rw [← he]; exact hv)
  have p1 := rk_pair ho hb' hvK
  -- the reverse comparison
  have ho' : (-o) % 2 = 1 := by omega
  have e2 : y + 2 ^ v * -o = x := by rw [hy]; ring
  have hb2 : blk y = blk (y + 2 ^ v * -o) := by rw [e2]; exact hb.symm
  have hvK2 : v < KK y := by
    have : KK y = KK x := by unfold KK; rw [hb]
    omega
  have p2 := rk_pair ho' hb2 hvK2
  rw [e2] at p2
  have hshift : y / 2 ^ v = x / 2 ^ v + o := by
    rw [hy]; exact Int.add_mul_ediv_left _ _ (by positivity)
  rw [hshift, ← hb] at p2
  rw [← hy] at p1
  omega

/-- **Pair parity.** -/
lemma kill (x y e : ℤ) (k : ℕ) (he : e ≠ 0) (hy : y = x + k * e)
    (h1 : blk x = blk (x + e)) (h2 : blk y = blk (y + e))
    (r1 : rk x < rk (x + e)) (r2 : rk y < rk (y + e)) :
    (blk x / 2 + blk y / 2 + k) % 2 = 0 := by
  obtain ⟨v, o, rfl, ho, hv⟩ := two_adic_split he
  have p1 := (rk_pair ho h1 (v_lt h1 hv)).mp r1
  have p2 := (rk_pair ho h2 (v_lt h2 hv)).mp r2
  have hshift : y / 2 ^ v = x / 2 ^ v + o * k := by
    rw [hy, show x + (k : ℤ) * (2 ^ v * o) = x + 2 ^ v * (o * k) by ring]
    exact Int.add_mul_ediv_left _ _ (by positivity)
  have hok : (o * k) % 2 = (k : ℤ) % 2 := by
    rw [Int.mul_emod, ho, one_mul, Int.emod_emod_of_dvd _ (by norm_num)]
  rw [hshift] at p2
  omega

lemma blk_pos {x : ℤ} (h : 0 < x) :
    blk x = 2 * lv x + 1 ∧ (8 : ℤ) ^ lv x ≤ x ∧ x < 8 * 8 ^ lv x := by
  rcases blk_facts x with h' | h' | h' <;> omega

lemma blk_neg {x : ℤ} (h : x < 0) :
    blk x = 2 * lv x + 2 ∧ (8 : ℤ) ^ lv x ≤ -x ∧ -x < 8 * 8 ^ lv x := by
  rcases blk_facts x with h' | h' | h' <;> omega

lemma blk_zero : blk 0 = 0 := by simp [blk]

lemma blk_ne_zero {x : ℤ} (h : x ≠ 0) : 1 ≤ blk x := by
  rcases lt_or_gt_of_ne h with h | h
  · have := blk_neg h; omega
  · have := blk_pos h; omega

lemma P_le {l m : ℕ} (h : l ≤ m) : (8 : ℤ) ^ l ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) h

lemma P_lt {l m : ℕ} (h : l < m) : 8 * (8 : ℤ) ^ l ≤ 8 ^ m := (pow_facts l m).2.1 h

lemma P_gap {l m : ℕ} (h : l + 2 ≤ m) : 64 * (8 : ℤ) ^ l ≤ 8 ^ m := (pow_facts l m).2.2.2 h

/-- No block holds three consecutive terms. -/
lemma no_three {x e : ℤ} (he : e ≠ 0) (r1 : rk x < rk (x + e)) (r2 : rk (x + e) < rk (x + e + e)) :
    blk x < blk (x + e + e) := by
  have b1 := blk_le_of_rk_lt r1
  have b2 := blk_le_of_rk_lt r2
  have k := fun e1 e2 => kill x (x + e) e 1 he (by push_cast; ring) e1 e2 r1 r2
  omega

/-- **Four terms in two consecutive levels.** Four consecutive same-sign terms whose last term is
at most one level above the first cannot appear in increasing order. -/
lemma tail (u d : ℤ) (hs : (0 < u ∧ 0 < d) ∨ (u < 0 ∧ d < 0))
    (hgap : -(64 * 8 ^ lv u) < u + 3 * d ∧ u + 3 * d < 64 * 8 ^ lv u)
    (r1 : rk u < rk (u + d)) (r2 : rk (u + d) < rk (u + d + d))
    (r3 : rk (u + d + d) < rk (u + d + d + d)) : False := by
  have hd : d ≠ 0 := by omega
  have b1 := blk_le_of_rk_lt r1
  have b3 := blk_le_of_rk_lt r3
  have n1 := no_three hd r1 r2
  have n2 := no_three hd r2 r3
  have k := fun e1 e2 => kill u (u + d + d) d 2 hd (by push_cast; ring) e1 e2 r1 r3
  have e4 : u + d + d + d = u + 3 * d := by ring
  rw [e4] at b3 n2 k
  rcases hs with ⟨hu, hd'⟩ | ⟨hu, hd'⟩
  · obtain ⟨B1, L1, U1⟩ := blk_pos hu
    obtain ⟨B2, -, -⟩ := blk_pos (show 0 < u + d by omega)
    obtain ⟨B3, -, -⟩ := blk_pos (show 0 < u + d + d by omega)
    obtain ⟨B4, L4, U4⟩ := blk_pos (show 0 < u + 3 * d by omega)
    have hl : lv (u + 3 * d) ≤ lv u + 1 := by
      by_contra hc; have := P_gap (show lv u + 2 ≤ lv (u + 3 * d) by omega); omega
    omega
  · obtain ⟨B1, L1, U1⟩ := blk_neg hu
    obtain ⟨B2, -, -⟩ := blk_neg (show u + d < 0 by omega)
    obtain ⟨B3, -, -⟩ := blk_neg (show u + d + d < 0 by omega)
    obtain ⟨B4, L4, U4⟩ := blk_neg (show u + 3 * d < 0 by omega)
    have hl : lv (u + 3 * d) ≤ lv u + 1 := by
      by_contra hc; have := P_gap (show lv u + 2 ≤ lv (u + 3 * d) by omega); omega
    omega

/-- **No monotone 5-term progression**, stated on the five terms. -/
theorem no_five_terms (t0 d : ℤ) (hd : d ≠ 0)
    (r0 : rk t0 < rk (t0 + d)) (r1 : rk (t0 + d) < rk (t0 + d + d))
    (r2 : rk (t0 + d + d) < rk (t0 + d + d + d))
    (r3 : rk (t0 + d + d + d) < rk (t0 + d + d + d + d)) : False := by
  have b0 := blk_le_of_rk_lt r0
  have b1 := blk_le_of_rk_lt r1
  have b2 := blk_le_of_rk_lt r2
  have n0 := no_three hd r0 r1
  -- the last four terms, `tail` form
  have tl := fun hs hgap => tail (t0 + d) d hs hgap r1 r2 r3
  rcases lt_trichotomy t0 0 with h0 | h0 | h0 <;>
    rcases lt_trichotomy (t0 + d) 0 with h1 | h1 | h1
  · -- both negative
    obtain ⟨B0, L0, U0⟩ := blk_neg h0
    obtain ⟨B1, L1, U1⟩ := blk_neg h1
    rcases lt_or_gt_of_ne hd with hd' | hd'
    · -- moving away from `0`
      exact tl (Or.inr ⟨h1, hd'⟩) (by omega)
    · -- moving towards `0`: `t0, t1` share a block, so `t2 > 0`
      have hl : lv t0 ≤ lv (t0 + d) := by omega
      have hl' : lv (t0 + d) ≤ lv t0 := by
        by_contra hc; have := P_lt (show lv t0 < lv (t0 + d) by omega); omega
      have hP : (8 : ℤ) ^ lv t0 = 8 ^ lv (t0 + d) := by rw [le_antisymm hl hl']
      rcases lt_trichotomy (t0 + d + d) 0 with h2 | h2 | h2
      · obtain ⟨B2, L2, -⟩ := blk_neg h2
        have : lv (t0 + d + d) ≤ lv (t0 + d) := by
          by_contra hc; have := P_lt (show lv (t0 + d) < lv (t0 + d + d) by omega); omega
        omega
      · rw [h2, blk_zero] at b1; omega
      · obtain ⟨B2, L2, -⟩ := blk_pos h2
        have := P_lt (show lv t0 < lv (t0 + d + d) by omega)
        omega
  · rw [h1, blk_zero] at b0; have := blk_ne_zero h0.ne; omega
  · -- `t0 < 0 < t1`
    obtain ⟨B0, L0, U0⟩ := blk_neg h0
    obtain ⟨B1, L1, U1⟩ := blk_pos h1
    have := P_le (show lv t0 ≤ lv (t0 + d) by omega)
    exact tl (Or.inl ⟨h1, by omega⟩) (by omega)
  · -- `t0 = 0`
    subst h0
    obtain ⟨B1, L1, U1⟩ := blk_neg h1
    exact tl (Or.inr ⟨h1, by omega⟩) (by omega)
  · exact absurd h1 (by simpa [h0] using hd)
  · subst h0
    obtain ⟨B1, L1, U1⟩ := blk_pos h1
    exact tl (Or.inl ⟨h1, by omega⟩) (by omega)
  · -- `t1 < 0 < t0`
    obtain ⟨B0, L0, U0⟩ := blk_pos h0
    obtain ⟨B1, L1, U1⟩ := blk_neg h1
    have := P_le (show lv t0 ≤ lv (t0 + d) by omega)
    exact tl (Or.inr ⟨h1, by omega⟩) (by omega)
  · rw [h1, blk_zero] at b0; have := blk_ne_zero h0.ne'; omega
  · -- both positive
    obtain ⟨B0, L0, U0⟩ := blk_pos h0
    obtain ⟨B1, L1, U1⟩ := blk_pos h1
    rcases lt_or_gt_of_ne hd with hd' | hd'
    · -- moving towards `0`: `t0, t1` share a block
      have hl : lv t0 ≤ lv (t0 + d) := by omega
      have hl' : lv (t0 + d) ≤ lv t0 := by
        by_contra hc; have := P_lt (show lv t0 < lv (t0 + d) by omega); omega
      have hP : (8 : ℤ) ^ lv t0 = 8 ^ lv (t0 + d) := by rw [le_antisymm hl hl']
      rcases lt_trichotomy (t0 + d + d) 0 with h2 | h2 | h2
      · -- `t2 < 0`: the last three terms sit in levels `l0`, `l0 + 1` of the negative side
        obtain ⟨B2, L2, U2⟩ := blk_neg h2
        have hl2 : lv (t0 + d + d) ≤ lv t0 := by
          by_contra hc; have := P_lt (show lv t0 < lv (t0 + d + d) by omega); omega
        have h3 : t0 + d + d + d < 0 := by omega
        have h4 : t0 + d + d + d + d < 0 := by omega
        obtain ⟨B3, -, -⟩ := blk_neg h3
        obtain ⟨B4, L4, U4⟩ := blk_neg h4
        have hP2 : (8 : ℤ) ^ lv t0 = 8 ^ lv (t0 + d + d) := by
          rw [le_antisymm hl2 (by omega)]
        have hl4 : lv (t0 + d + d + d + d) ≤ lv (t0 + d + d) + 1 := by
          by_contra hc
          have := P_gap (show lv (t0 + d + d) + 2 ≤ lv (t0 + d + d + d + d) by omega); omega
        have b3 := blk_le_of_rk_lt r3
        have n1 := no_three hd r1 r2
        have n2 := no_three hd r2 r3
        have k02 := fun e1 e2 =>
          kill t0 (t0 + d + d) d 2 hd (by push_cast; ring) e1 e2 r0 r2
        have k03 := fun e1 e2 =>
          kill t0 (t0 + d + d + d) d 3 hd (by push_cast; ring) e1 e2 r0 r3
        omega
      · rw [h2, blk_zero] at b1; omega
      · obtain ⟨B2, L2, -⟩ := blk_pos h2
        have : lv (t0 + d + d) ≤ lv (t0 + d) := by
          by_contra hc; have := P_lt (show lv (t0 + d) < lv (t0 + d + d) by omega); omega
        omega
    · -- moving away from `0`
      exact tl (Or.inl ⟨h1, hd'⟩) (by omega)

/-- **No monotone 5-term progression** in the arrangement given by `rk`. -/
theorem no_five (a d : ℤ) (h : ∀ j : ℕ, j < 4 → rk (a + j * d) < rk (a + (j + 1) * d)) :
    False := by
  have r0 := h 0 (by norm_num)
  have r1 := h 1 (by norm_num)
  have r2 := h 2 (by norm_num)
  have r3 := h 3 (by norm_num)
  have hd : d ≠ 0 := by rintro rfl; simp at r0
  rw [show a + ((0 : ℕ) : ℤ) * d = a by simp, show a + (((0 : ℕ) : ℤ) + 1) * d = a + d by simp]
    at r0
  rw [show a + ((1 : ℕ) : ℤ) * d = a + d by simp,
    show a + (((1 : ℕ) : ℤ) + 1) * d = a + d + d by push_cast; ring] at r1
  rw [show a + ((2 : ℕ) : ℤ) * d = a + d + d by push_cast; ring,
    show a + (((2 : ℕ) : ℤ) + 1) * d = a + d + d + d by push_cast; ring] at r2
  rw [show a + ((3 : ℕ) : ℤ) * d = a + d + d + d by push_cast; ring,
    show a + (((3 : ℕ) : ℤ) + 1) * d = a + d + d + d + d by push_cast; ring] at r3
  exact no_five_terms a d hd r0 r1 r2 r3

end Construction

open Construction

/-- The arrangement of `ℤ` along `ℕ` induced by `rk`. -/
noncomputable def perm : ℕ ≃ ℤ :=
  haveI : Infinite (Set.range rk) := (Set.infinite_range_of_injective rk_injective).to_subtype
  (Nat.Subtype.orderIsoOfNat (Set.range rk)).toEquiv.trans (Equiv.ofInjective rk rk_injective).symm

lemma rk_perm_strictMono : StrictMono (fun i => rk (perm i)) := by
  have : Infinite (Set.range rk) := (Set.infinite_range_of_injective rk_injective).to_subtype
  intro i j hij
  simp only [perm, Equiv.trans_apply, Equiv.apply_ofInjective_symm]
  exact (Nat.Subtype.orderIsoOfNat (Set.range rk)).strictMono hij

/-- `perm` has no monotone `k`-term arithmetic progression for any `k ≥ 5`. -/
theorem not_hasMonotoneAP (k : ℕ) (hk : 5 ≤ k) : ¬ HasMonotoneAP perm k := by
  rintro ⟨l, ⟨a, d, hAP⟩, hpw⟩
  have hlen : l.length = k := by
    rcases hAP with h | h <;> simpa using congrArg List.length h
  have hmono : ∀ j (hj : j + 1 < l.length),
      rk (perm (l[j]'(by omega))) < rk (perm l[j + 1]) := fun j hj =>
    rk_perm_strictMono (List.pairwise_iff_getElem.mp hpw j (j + 1) (by omega) hj (by omega))
  -- in both cases the values along `l` are `A + j * D`
  obtain ⟨A, D, hval⟩ : ∃ A D : ℤ, ∀ j (hj : j < l.length), perm (l[j]) = A + (j : ℤ) * D := by
    rcases hAP with h | h
    · refine ⟨a, d, fun j hj => ?_⟩
      have := congrArg (·[j]?) h
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_range
        (show j < k by omega), Option.map_some, Option.some.injEq] at this
      rw [this, nsmul_eq_mul]
    · refine ⟨a + ((k - 1 : ℕ) : ℤ) * d, -d, fun j hj => ?_⟩
      have := congrArg (·[j]?) h
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_reverse
        (show j < (List.range k).length by simp; omega), List.length_range,
        List.getElem?_range (show k - 1 - j < k by omega), Option.map_some,
        Option.some.injEq] at this
      rw [this, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
  refine no_five A D fun j hj => ?_
  have := hmono j (by omega)
  rw [hval j (by omega), hval (j + 1) (by omega)] at this
  push_cast at this
  exact this

/--
Geneson [Ge19] proved that k ≤ 5.
-/
theorem erdos_195.variants.leq_5_bound :
    5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  apply csSup_le'
  intro k hk
  by_contra h
  exact not_hasMonotoneAP k (by omega) (hk perm)

/--
Adenwalla [Ad22] proved that k ≤ 4.
-/
theorem erdos_195.variants.leq_4_bound :
    4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  apply csSup_le'
  intro k hk
  by_contra h
  exact not_hasMonotoneAP k (by omega) (hk perm)

end Erdos195
