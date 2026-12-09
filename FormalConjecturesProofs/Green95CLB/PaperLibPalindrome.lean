module

public import FormalConjecturesProofs.Green95CLB.PaperLibRadixCarry
public import Mathlib.Data.List.Palindrome

/-!
# Base-`b` Palindromes, Half-Word Enumeration, and Symmetric Digit Slices

This module develops positional base-`b` palindromes in `ℕ`, proves their digit-reflection
characterization and leading/trailing nonzero-digit invariants, constructs the explicit half-word
bijection counting palindromes of exact digit length `n` together with dyadic/radix prefix bounds,
and introduces arbitrary-offset radix-`b` digit slices, fixed-width digit reversal, and
palindrome-preserving symmetric block updates.

## Main declarations

* `Nat.IsBasePalindrome`: predicate asserting `2 ≤ b`, `0 < a`, and `(Nat.digits b a).Palindrome`.
* `Nat.palindrome_digits_iff_forall_div_pow_mod_eq`: positional digit-reflection characterization
  of `(Nat.digits b a).Palindrome` for `2 ≤ b`.
* `Nat.basePalindromesOfLength`, `Nat.basePalindromesBelow`: `Finset ℕ` of base-`b` palindromes of
  exact digit length `n`, and of base-`b` palindromes strictly below `X`.
* `Nat.halfWordDigit`, `Nat.basePalindromeHalfWordEquiv`: reflected half-word digit reconstruction
  and explicit half-word equivalence
  `{a // a ∈ basePalindromesOfLength b n} ≃ Fin (b - 1) × (Fin ((n - 1) / 2) → Fin b)` for
  `2 ≤ b` and `1 ≤ n`, with forward/inverse digit and positional-sum evaluation lemmas.
* `Nat.card_basePalindromesOfLength`, `Nat.card_basePalindromesBelow_pow_le`: exact fixed-length
  palindrome count `(b - 1) * b ^ ((n - 1) / 2)` and prefix bound `≤ 2 * b ^ ((k + 1) / 2)`.
* `Nat.digitSlice`, `Nat.digitRev`, `Nat.setDigitSlice`, `Nat.setSymmetricSlice`: arbitrary-offset
  width-`w` radix-`b` slice extraction, width-`w` digit reversal, single-block update, and
  mirrored block update preserving `basePalindromesOfLength b n`.
-/

public section

namespace Nat

open Finset

/-! ### Base-`b` Palindromes and Positional Digit Symmetry -/

/-- A natural number `a` is a base-`b` palindrome if `2 ≤ b`, `0 < a`, and its canonical base-`b`
digit list `Nat.digits b a` is a palindrome (no natural number is a base-`b` palindrome for
degenerate radices `b < 2`, and `0` is never a base-`b` palindrome). -/
def IsBasePalindrome (b a : ℕ) : Prop := 2 ≤ b ∧ 0 < a ∧ (Nat.digits b a).Palindrome

/-- Definitional expansion of `Nat.IsBasePalindrome`. -/
theorem isBasePalindrome_def (b a : ℕ) :
    IsBasePalindrome b a = (2 ≤ b ∧ 0 < a ∧ (Nat.digits b a).Palindrome) := by rfl

/-- Logical characterization of `Nat.IsBasePalindrome`. -/
@[grind =]
theorem isBasePalindrome_iff {b a : ℕ} :
    IsBasePalindrome b a ↔ 2 ≤ b ∧ 0 < a ∧ (Nat.digits b a).Palindrome := by rfl

/-- Decidability of `Nat.IsBasePalindrome b a`. -/
instance instDecidableIsBasePalindrome (b a : ℕ) : Decidable (IsBasePalindrome b a) :=
  inferInstanceAs (Decidable (2 ≤ b ∧ 0 < a ∧ (Nat.digits b a).Palindrome))

/-- No natural number is a base-`b` palindrome in degenerate radices `b < 2`. -/
@[simp, grind .]
theorem not_isBasePalindrome_of_lt_two {b : ℕ} (hb : b < 2) (a : ℕ) : ¬ IsBasePalindrome b a := by
  rw [isBasePalindrome_iff]
  omega

/-- Zero is excluded from base-`b` palindromes in every radix `b`. -/
@[simp, grind .]
theorem not_isBasePalindrome_zero (b : ℕ) : ¬ IsBasePalindrome b 0 := by
  simp [isBasePalindrome_iff]

/-- Every base-`b` palindrome has radix `2 ≤ b`. -/
theorem IsBasePalindrome.two_le {b a : ℕ} (ha : IsBasePalindrome b a) : 2 ≤ b := ha.1

/-- Every base-`b` palindrome is strictly positive. -/
theorem IsBasePalindrome.pos {b a : ℕ} (ha : IsBasePalindrome b a) : 0 < a := ha.2.1

/-- The base-`b` digit list of a base-`b` palindrome is a palindrome. -/
theorem IsBasePalindrome.palindrome_digits {b a : ℕ} (ha : IsBasePalindrome b a) :
    (Nat.digits b a).Palindrome := ha.2.2

/-- Every single-digit positive integer `0 < a < b` in radix `2 ≤ b` is a base-`b` palindrome. -/
theorem isBasePalindrome_of_lt {b a : ℕ} (hb : 2 ≤ b) (ha0 : 0 < a) (hab : a < b) :
    IsBasePalindrome b a := by
  rw [isBasePalindrome_iff, digits_of_two_le_of_pos hb ha0, div_eq_of_lt hab, digits_zero,
    mod_eq_of_lt hab]
  exact ⟨hb, ha0, List.Palindrome.singleton a⟩

/-- The least significant digit `a % b` of any base-`b` palindrome `a` is nonzero, matching its
nonzero most significant digit. -/
theorem IsBasePalindrome.mod_ne_zero {b a : ℕ} (ha : IsBasePalindrome b a) : a % b ≠ 0 := by
  have hne : a ≠ 0 := ha.pos.ne'
  have hnil : Nat.digits b a ≠ [] := digits_ne_nil_iff_ne_zero.mpr hne
  have hlast : (Nat.digits b a).getLast hnil ≠ 0 := getLast_digit_ne_zero b hne
  have hopt : (Nat.digits b a).head? = (Nat.digits b a).getLast? := by
    conv_lhs => rw [← ha.palindrome_digits.reverse_eq]
    exact List.head?_reverse
  have hh : (Nat.digits b a).head? = some (a % b) := by
    rw [digits_of_two_le_of_pos ha.two_le ha.pos, List.head?_cons]
  rw [hh, List.getLast?_eq_some_getLast hnil, Option.some.injEq] at hopt
  rwa [hopt]

/-- For `2 ≤ b` and `1 ≤ n`, `Nat.digits b a` has exact length `n` if and only if
`b ^ (n - 1) ≤ a < b ^ n`. -/
theorem length_digits_eq_iff {b n a : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    (Nat.digits b a).length = n ↔ b ^ (n - 1) ≤ a ∧ a < b ^ n := by
  rw [← lt_digits_length_iff hb a, ← digits_length_le_iff hb a]; omega

/-- For `2 ≤ b` and `i < (Nat.digits b a).length`, the `i`-th canonical base-`b` digit of `a` is
`a / b ^ i % b`. -/
theorem getElem_digits {b a i : ℕ} (hb : 2 ≤ b) (hi : i < (Nat.digits b a).length) :
    (Nat.digits b a)[i] = a / b ^ i % b := by
  rw [← getD_digits a i hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

/-- For `2 ≤ b` and `(Nat.digits b a).length = n`, `(Nat.digits b a).Palindrome` holds if and only
if complementary digit positions `i` and `n - 1 - i` agree for all `i < n`. -/
theorem palindrome_digits_iff_forall_div_pow_mod_eq {b n a : ℕ} (hb : 2 ≤ b)
    (hlen : (Nat.digits b a).length = n) :
    (Nat.digits b a).Palindrome ↔ ∀ i < n, a / b ^ i % b = a / b ^ (n - 1 - i) % b := by
  rw [List.Palindrome.iff_reverse_eq, List.ext_getElem_iff]
  simp only [List.length_reverse, List.getElem_reverse, hlen, true_and]
  refine ⟨fun h i hi ↦ ?_, fun h i _ hi₂ ↦ ?_⟩
  · have h1 := h i hi hi
    rw [getElem_digits hb (by omega), getElem_digits hb (by omega)] at h1
    exact h1.symm
  · rw [getElem_digits hb (by omega), getElem_digits hb (by omega)]
    exact (h i hi₂).symm

/-! ### Fixed-Length and Bounded Palindrome Finsets and Half-Word Bijection -/

/-- Finite set of base-`b` palindromes having exact digit length `n` (empty when `b < 2` or
`n = 0`). -/
def basePalindromesOfLength (b n : ℕ) : Finset ℕ :=
  if 2 ≤ b ∧ 1 ≤ n then
    (Ico (b ^ (n - 1)) (b ^ n)).filter (fun a ↦ (Nat.digits b a).Palindrome)
  else ∅

/-- Definitional expansion of `Nat.basePalindromesOfLength`. -/
theorem basePalindromesOfLength_def (b n : ℕ) :
    basePalindromesOfLength b n =
      if 2 ≤ b ∧ 1 ≤ n then
        (Ico (b ^ (n - 1)) (b ^ n)).filter (fun a ↦ (Nat.digits b a).Palindrome)
      else ∅ := by rfl

/-- `basePalindromesOfLength b n` is empty for degenerate bases `b < 2`. -/
@[simp, grind =]
theorem basePalindromesOfLength_of_lt_two {b : ℕ} (hb : b < 2) (n : ℕ) :
    basePalindromesOfLength b n = ∅ := by
  rw [basePalindromesOfLength_def, ite_eq_right_iff.mpr]
  omega

/-- `basePalindromesOfLength b 0` is empty in every radix `b`. -/
@[simp, grind =]
theorem basePalindromesOfLength_zero (b : ℕ) : basePalindromesOfLength b 0 = ∅ := by
  simp [basePalindromesOfLength_def]

/-- Membership in `basePalindromesOfLength b n` for `2 ≤ b` and `1 ≤ n` in terms of digit length
and list palindromicity. -/
theorem mem_basePalindromesOfLength {b n a : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    a ∈ basePalindromesOfLength b n ↔
      (Nat.digits b a).length = n ∧ (Nat.digits b a).Palindrome := by
  rw [basePalindromesOfLength_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hb, hn⟩ h, mem_filter,
    mem_Ico, ← length_digits_eq_iff hb hn]

/-- Membership in `basePalindromesOfLength b n` for `2 ≤ b` and `1 ≤ n` in terms of
`IsBasePalindrome b a` and digit length `n`. -/
theorem mem_basePalindromesOfLength_iff_isBasePalindrome {b n a : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    a ∈ basePalindromesOfLength b n ↔ IsBasePalindrome b a ∧ (Nat.digits b a).length = n := by
  rw [mem_basePalindromesOfLength hb hn, isBasePalindrome_iff]
  refine ⟨fun ⟨hl, hp⟩ ↦ ⟨⟨hb, ?_, hp⟩, hl⟩, fun ⟨⟨_, _, hp⟩, hl⟩ ↦ ⟨hl, hp⟩⟩
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [h0, digits_zero, List.length_nil] at hl
  omega

/-- Positional digit-symmetry characterization of `a ∈ basePalindromesOfLength b n` for `2 ≤ b`
and `1 ≤ n`. -/
theorem mem_basePalindromesOfLength_iff_digits_symm {b n a : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    a ∈ basePalindromesOfLength b n ↔
      b ^ (n - 1) ≤ a ∧ a < b ^ n ∧ ∀ i < n, a / b ^ i % b = a / b ^ (n - 1 - i) % b := by
  rw [mem_basePalindromesOfLength hb hn]
  refine ⟨fun ⟨hl, hp⟩ ↦ ?_, fun ⟨hlo, hhi, hsym⟩ ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := (length_digits_eq_iff hb hn).mp hl
    exact ⟨hlo, hhi, (palindrome_digits_iff_forall_div_pow_mod_eq hb hl).mp hp⟩
  · have hl : (Nat.digits b a).length = n := (length_digits_eq_iff hb hn).mpr ⟨hlo, hhi⟩
    exact ⟨hl, (palindrome_digits_iff_forall_div_pow_mod_eq hb hl).mpr hsym⟩

/-- Single-digit base-`b` palindromes (`n = 1`, `2 ≤ b`) are precisely `Ico 1 b`. -/
theorem basePalindromesOfLength_one {b : ℕ} (hb : 2 ≤ b) :
    basePalindromesOfLength b 1 = Ico 1 b := by
  ext a
  rw [mem_basePalindromesOfLength_iff_digits_symm hb le_rfl, mem_Ico]
  simp only [Nat.sub_self, pow_zero, pow_one, Nat.lt_one_iff]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun i hi ↦ by subst hi; rfl⟩⟩

/-- Digit at position `i` reconstructed from an outer digit `c : Fin (b - 1)` (representing
`c.val + 1`) and interior lower-half digits `f : Fin ((n - 1) / 2) → Fin b` via the reflected
index `min i (n - 1 - i)` (`0` out of range). -/
def halfWordDigit {b n : ℕ} (c : Fin (b - 1)) (f : Fin ((n - 1) / 2) → Fin b) (i : ℕ) : ℕ :=
  let r := min i (n - 1 - i)
  if r = 0 then c.val + 1
  else if hr : r - 1 < (n - 1) / 2 then (f ⟨r - 1, hr⟩).val
  else 0

/-- Definitional expansion of `Nat.halfWordDigit`. -/
theorem halfWordDigit_def {b n : ℕ} (c : Fin (b - 1))
    (f : Fin ((n - 1) / 2) → Fin b) (i : ℕ) :
    halfWordDigit c f i =
      let r := min i (n - 1 - i)
      if r = 0 then c.val + 1
      else if hr : r - 1 < (n - 1) / 2 then (f ⟨r - 1, hr⟩).val
      else 0 := by rfl

/-- Every reconstructed half-word digit lies strictly below `b` when `2 ≤ b`. -/
theorem halfWordDigit_lt {b n : ℕ} (hb : 2 ≤ b) (c : Fin (b - 1))
    (f : Fin ((n - 1) / 2) → Fin b) (i : ℕ) : halfWordDigit c f i < b := by
  rw [halfWordDigit_def]; dsimp only
  split_ifs with h0 hr
  · have hc := c.isLt; omega
  · exact (f ⟨_, hr⟩).isLt
  · omega

/-- Reflection symmetry of `Nat.halfWordDigit` across `n - 1` for `i < n`. -/
theorem halfWordDigit_symm {b n : ℕ} (c : Fin (b - 1))
    (f : Fin ((n - 1) / 2) → Fin b) {i : ℕ} (hi : i < n) :
    halfWordDigit c f (n - 1 - i) = halfWordDigit c f i := by
  have hmin : min (n - 1 - i) (n - 1 - (n - 1 - i)) = min i (n - 1 - i) := by omega
  simp only [halfWordDigit_def, hmin]

/-- Least significant digit of `Nat.halfWordDigit` at index `0` is `c.val + 1`. -/
@[simp]
theorem halfWordDigit_zero {b n : ℕ} (c : Fin (b - 1)) (f : Fin ((n - 1) / 2) → Fin b) :
    halfWordDigit c f 0 = c.val + 1 := by simp [halfWordDigit_def]

/-- Most significant digit of `Nat.halfWordDigit` at index `n - 1` is `c.val + 1`. -/
theorem halfWordDigit_last {b n : ℕ} (c : Fin (b - 1)) (f : Fin ((n - 1) / 2) → Fin b) :
    halfWordDigit c f (n - 1) = c.val + 1 := by simp [halfWordDigit_def]

/-- Interior lower-half digit of `Nat.halfWordDigit` at index `k.val + 1` is `(f k).val`. -/
@[simp]
theorem halfWordDigit_succ {b n : ℕ} (c : Fin (b - 1))
    (f : Fin ((n - 1) / 2) → Fin b) (k : Fin ((n - 1) / 2)) :
    halfWordDigit c f (k.val + 1) = (f k).val := by
  have hk := k.isLt
  have hmin : min (k.val + 1) (n - 1 - (k.val + 1)) = k.val + 1 := by omega
  simp [halfWordDigit_def, hmin, hk]

private def packHalfWord {b n : ℕ} (hb : 2 ≤ b)
    (cf : Fin (b - 1) × (Fin ((n - 1) / 2) → Fin b)) : Fin (b ^ (1 * n)) :=
  (radixFieldEquiv (by omega : 0 < b) 1 n).symm fun i ↦
    ⟨halfWordDigit cf.1 cf.2 i.val, by
      simpa only [pow_one] using halfWordDigit_lt hb cf.1 cf.2 i.val⟩

private lemma packHalfWord_digit {b n : ℕ} (hb : 2 ≤ b)
    (cf : Fin (b - 1) × (Fin ((n - 1) / 2) → Fin b)) {i : ℕ} (hi : i < n) :
    (packHalfWord hb cf).val / b ^ i % b = halfWordDigit cf.1 cf.2 i := by
  have hb0 : 0 < b := by omega
  have h := congrArg (fun g ↦ (g ⟨i, hi⟩).val)
    ((radixFieldEquiv hb0 1 n).apply_symm_apply fun j : Fin n ↦
      ⟨halfWordDigit cf.1 cf.2 j.val, by
        simpa only [pow_one] using halfWordDigit_lt hb cf.1 cf.2 j.val⟩)
  simpa only [packHalfWord, val_radixFieldEquiv_apply, radixField_def, one_mul, pow_one] using h

private lemma packHalfWord_mem {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (cf : Fin (b - 1) × (Fin ((n - 1) / 2) → Fin b)) :
    (packHalfWord hb cf).val ∈ basePalindromesOfLength b n := by
  rw [mem_basePalindromesOfLength_iff_digits_symm hb hn]
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · have hd := packHalfWord_digit hb cf (i := n - 1) (by omega)
    rw [halfWordDigit_last] at hd
    by_contra hlt
    rw [div_eq_of_lt (not_le.mp hlt), zero_mod] at hd
    omega
  · simpa only [one_mul] using (packHalfWord hb cf).isLt
  · rw [packHalfWord_digit hb cf hi, packHalfWord_digit hb cf (by omega),
      halfWordDigit_symm cf.1 cf.2 hi]

/-- Explicit half-word bijection identifying base-`b` palindromes of digit length `n` (`2 ≤ b`,
`1 ≤ n`) with their nonzero outer digit in `Fin (b - 1)` and their `(n - 1) / 2` interior
lower-half digits in `Fin b`. -/
def basePalindromeHalfWordEquiv {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    {a // a ∈ basePalindromesOfLength b n} ≃ Fin (b - 1) × (Fin ((n - 1) / 2) → Fin b) where
  toFun p :=
    (⟨p.val % b - 1, by
        have hp := ((mem_basePalindromesOfLength_iff_isBasePalindrome hb hn).mp p.2).1
        have hnz := hp.mod_ne_zero
        have hlt := mod_lt p.val (by omega : 0 < b)
        omega⟩,
     fun k ↦ ⟨p.val / b ^ (k.val + 1) % b, mod_lt _ (by omega : 0 < b)⟩)
  invFun cf := ⟨(packHalfWord hb cf).val, packHalfWord_mem hb hn cf⟩
  left_inv p := by
    apply Subtype.ext
    have hb0 : 0 < b := by omega
    obtain ⟨_, hp_hi, hp_sym⟩ := (mem_basePalindromesOfLength_iff_digits_symm hb hn).mp p.2
    have hp_pal := ((mem_basePalindromesOfLength_iff_isBasePalindrome hb hn).mp p.2).1
    have hnz : p.val % b ≠ 0 := hp_pal.mod_ne_zero
    set cf : Fin (b - 1) × (Fin ((n - 1) / 2) → Fin b) :=
      (⟨p.val % b - 1, by have := mod_lt p.val hb0; omega⟩,
       fun k ↦ ⟨p.val / b ^ (k.val + 1) % b, mod_lt _ hb0⟩)
    let P : Fin (b ^ (1 * n)) := ⟨p.val, by simpa only [one_mul] using hp_hi⟩
    suffices hEq : packHalfWord hb cf = P from congrArg Fin.val hEq
    apply (radixFieldEquiv hb0 1 n).injective
    ext i
    rw [val_radixFieldEquiv_apply, val_radixFieldEquiv_apply, radixField_def, radixField_def,
      one_mul i.val, pow_one, show P.val = p.val from rfl, packHalfWord_digit hb cf i.isLt]
    let m := min i.val (n - 1 - i.val)
    have hhw : halfWordDigit cf.1 cf.2 i.val = halfWordDigit cf.1 cf.2 m := by
      rcases le_total i.val (n - 1 - i.val) with hle | hle
      · rw [show m = i.val from Nat.min_eq_left hle]
      · rw [show m = n - 1 - i.val from Nat.min_eq_right hle, halfWordDigit_symm cf.1 cf.2 i.isLt]
    have hpm : p.val / b ^ i.val % b = p.val / b ^ m % b := by
      rcases le_total i.val (n - 1 - i.val) with hle | hle
      · rw [show m = i.val from Nat.min_eq_left hle]
      · rw [show m = n - 1 - i.val from Nat.min_eq_right hle, ← hp_sym i.val i.isLt]
    rw [hhw, hpm]
    rcases eq_zero_or_pos m with hm0 | hmp
    · rw [hm0, halfWordDigit_zero, pow_zero, Nat.div_one]
      change (p.val % b - 1) + 1 = p.val % b; omega
    · have hm_lt : m - 1 < (n - 1) / 2 := by have := i.isLt; omega
      have hms : m = (⟨m - 1, hm_lt⟩ : Fin ((n - 1) / 2)).val + 1 := (Nat.sub_add_cancel hmp).symm
      conv_lhs => rw [hms, halfWordDigit_succ]
      change p.val / b ^ (m - 1 + 1) % b = p.val / b ^ m % b
      rw [Nat.sub_add_cancel hmp]
  right_inv cf := by
    ext
    · have hd0 := packHalfWord_digit hb cf (i := 0) (by omega)
      rw [pow_zero, Nat.div_one, halfWordDigit_zero] at hd0
      dsimp only
      omega
    · rename_i k
      have hk := k.isLt
      simpa only [halfWordDigit_succ] using packHalfWord_digit hb cf (i := k.val + 1) (by omega)

/-- First coordinate of `basePalindromeHalfWordEquiv`: shifted leading/trailing digit
`p.val % b - 1`. -/
@[simp]
theorem fst_basePalindromeHalfWordEquiv_val {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (p : {a // a ∈ basePalindromesOfLength b n}) :
    (basePalindromeHalfWordEquiv hb hn p).1.val = p.val % b - 1 := by rfl

/-- Second coordinate of `basePalindromeHalfWordEquiv`: interior digit at position `k + 1`. -/
@[simp]
theorem snd_basePalindromeHalfWordEquiv_val {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (p : {a // a ∈ basePalindromesOfLength b n}) (k : Fin ((n - 1) / 2)) :
    ((basePalindromeHalfWordEquiv hb hn p).2 k).val = p.val / b ^ (k.val + 1) % b := by rfl

/-- Digit extraction at `i < n` on `(basePalindromeHalfWordEquiv hb hn).symm cf` recovers
`halfWordDigit cf.1 cf.2 i`. -/
@[simp]
theorem div_pow_mod_basePalindromeHalfWordEquiv_symm_val {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (cf : Fin (b - 1) × (Fin ((n - 1) / 2) → Fin b)) {i : ℕ} (hi : i < n) :
    ((basePalindromeHalfWordEquiv hb hn).symm cf).val / b ^ i % b =
      halfWordDigit cf.1 cf.2 i :=
  packHalfWord_digit hb cf hi

/-- Explicit positional sum formula for `(basePalindromeHalfWordEquiv hb hn).symm cf`. -/
theorem val_basePalindromeHalfWordEquiv_symm {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (cf : Fin (b - 1) × (Fin ((n - 1) / 2) → Fin b)) :
    ((basePalindromeHalfWordEquiv hb hn).symm cf).val =
      ∑ i ∈ range n, halfWordDigit cf.1 cf.2 i * b ^ i := by
  change (packHalfWord hb cf).val = _
  simp only [packHalfWord, val_radixFieldEquiv_symm_apply, one_mul]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ halfWordDigit cf.1 cf.2 i * b ^ i) n

/-- Exact number of base-`b` palindromes of digit length `n` (`2 ≤ b`, `1 ≤ n`):
`#(basePalindromesOfLength b n) = (b - 1) * b ^ ((n - 1) / 2)`. -/
@[simp]
theorem card_basePalindromesOfLength {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    #(basePalindromesOfLength b n) = (b - 1) * b ^ ((n - 1) / 2) := by
  simp [← Fintype.card_coe, Fintype.card_congr (basePalindromeHalfWordEquiv hb hn)]

/-- Even-length specialization of `card_basePalindromesOfLength`: for `2 ≤ b`, `1 ≤ n`, and
`Even n`, `#(basePalindromesOfLength b n) = b ^ (n / 2) - b ^ (n / 2 - 1)`. -/
theorem card_basePalindromesOfLength_of_even {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) (he : Even n) :
    #(basePalindromesOfLength b n) = b ^ (n / 2) - b ^ (n / 2 - 1) := by
  obtain ⟨k, rfl⟩ := he
  have hk : 1 ≤ k := by omega
  have h1 : (k + k - 1) / 2 = k - 1 := by omega
  have h2 : (k + k) / 2 = k := by omega
  have hbpow : b * b ^ (k - 1) = b ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_add, pow_one, Nat.mul_comm]
  rw [card_basePalindromesOfLength hb hn, h1, h2, Nat.sub_mul, one_mul, hbpow]

/-- Odd-length specialization of `card_basePalindromesOfLength`: for `2 ≤ b` and `Odd n`,
`#(basePalindromesOfLength b n) = b ^ ((n + 1) / 2) - b ^ ((n - 1) / 2)`. -/
theorem card_basePalindromesOfLength_of_odd {b n : ℕ} (hb : 2 ≤ b) (ho : Odd n) :
    #(basePalindromesOfLength b n) = b ^ ((n + 1) / 2) - b ^ ((n - 1) / 2) := by
  obtain ⟨k, rfl⟩ := ho
  have h1 : (2 * k + 1 - 1) / 2 = k := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [card_basePalindromesOfLength hb (by omega), h1, h2, Nat.sub_mul, one_mul, pow_succ']

/-- Upper bound `#(basePalindromesOfLength b n) ≤ b ^ ((n + 1) / 2)` valid for all `n : ℕ` when
`2 ≤ b`. -/
theorem card_basePalindromesOfLength_le {b n : ℕ} (hb : 2 ≤ b) :
    #(basePalindromesOfLength b n) ≤ b ^ ((n + 1) / 2) := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · rw [card_basePalindromesOfLength hb hn]
    have hexp : (n - 1) / 2 + 1 = (n + 1) / 2 := by omega
    calc
      (b - 1) * b ^ ((n - 1) / 2) ≤ b * b ^ ((n - 1) / 2) :=
        Nat.mul_le_mul_right _ (Nat.sub_le b 1)
      _ = b ^ ((n - 1) / 2 + 1) := pow_succ'.symm
      _ = b ^ ((n + 1) / 2) := by rw [hexp]

/-- Every positive length `1 ≤ n` admits at least one base-`b` palindrome when `2 ≤ b`. -/
theorem card_basePalindromesOfLength_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    0 < #(basePalindromesOfLength b n) := by
  rw [card_basePalindromesOfLength hb hn]
  exact Nat.mul_pos (by omega) (pow_pos (by omega) _)

/-- Finite set of base-`b` palindromes strictly below `X` (empty when `b < 2` or `X ≤ 1`). -/
def basePalindromesBelow (b X : ℕ) : Finset ℕ :=
  (range X).filter (IsBasePalindrome b)

/-- Definitional expansion of `Nat.basePalindromesBelow`. -/
theorem basePalindromesBelow_def (b X : ℕ) :
    basePalindromesBelow b X = (range X).filter (IsBasePalindrome b) := by rfl

/-- Membership characterization for `Nat.basePalindromesBelow b X`. -/
@[simp, grind =]
theorem mem_basePalindromesBelow {b X a : ℕ} :
    a ∈ basePalindromesBelow b X ↔ a < X ∧ IsBasePalindrome b a := by
  rw [basePalindromesBelow_def, mem_filter, mem_range]

/-- `basePalindromesBelow b X` is empty for degenerate bases `b < 2`. -/
@[simp, grind =]
theorem basePalindromesBelow_of_lt_two {b : ℕ} (hb : b < 2) (X : ℕ) :
    basePalindromesBelow b X = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro a ha
  exact not_isBasePalindrome_of_lt_two hb a (mem_basePalindromesBelow.mp ha).2

/-- Fixed-length base-`b` palindrome sets are pairwise disjoint across all lengths `n : ℕ`. -/
theorem pairwiseDisjoint_basePalindromesOfLength (b : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (basePalindromesOfLength b) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro a hai haj
  by_cases hb : 2 ≤ b
  · rcases eq_zero_or_pos i with rfl | hi
    · simp at hai
    · rcases eq_zero_or_pos j with rfl | hj
      · simp at haj
      · have hli := ((mem_basePalindromesOfLength hb hi).mp hai).1
        have hlj := ((mem_basePalindromesOfLength hb hj).mp haj).1
        exact hij (hli.symm.trans hlj)
  · rw [basePalindromesOfLength_of_lt_two (not_le.mp hb)] at hai
    exact absurd hai (notMem_empty a)

/-- For `2 ≤ b`, the base-`b` palindromes strictly below `b ^ k` decompose as the disjoint union of
`basePalindromesOfLength b n` for `1 ≤ n ≤ k`. -/
theorem basePalindromesBelow_pow_eq_biUnion {b k : ℕ} (hb : 2 ≤ b) :
    basePalindromesBelow b (b ^ k) = (Icc 1 k).biUnion (basePalindromesOfLength b) := by
  ext a
  rw [mem_basePalindromesBelow, mem_biUnion]
  constructor
  · rintro ⟨hlt, ha⟩
    have hpos : 0 < (Nat.digits b a).length :=
      List.length_pos_iff.mpr (digits_ne_nil_iff_ne_zero.mpr ha.pos.ne')
    refine ⟨(Nat.digits b a).length, mem_Icc.mpr ⟨hpos, (digits_length_le_iff hb a).mpr hlt⟩, ?_⟩
    exact (mem_basePalindromesOfLength hb hpos).mpr ⟨rfl, ha.palindrome_digits⟩
  · rintro ⟨n, hnIcc, ha_mem⟩
    obtain ⟨hn1, hnk⟩ := mem_Icc.mp hnIcc
    obtain ⟨ha_pal, hlen⟩ := (mem_basePalindromesOfLength_iff_isBasePalindrome hb hn1).mp ha_mem
    exact ⟨(digits_length_le_iff hb a).mp (hlen ▸ hnk), ha_pal⟩

private lemma sum_Icc_card_basePalindromesOfLength_eq {b : ℕ} (hb : 2 ≤ b) (M : ℕ) :
    ∑ n ∈ Icc 1 M, #(basePalindromesOfLength b n) =
      b ^ ((M + 1) / 2) + b ^ (M / 2) - 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), ih,
      card_basePalindromesOfLength hb (Nat.le_add_left 1 M)]
    have hdiv : (M + 1 - 1) / 2 = M / 2 := by omega
    have hpow : b ^ (M / 2) + (b - 1) * b ^ (M / 2) = b ^ ((M + 1 + 1) / 2) := by
      have hexp : M / 2 + 1 = (M + 1 + 1) / 2 := by omega
      calc
        b ^ (M / 2) + (b - 1) * b ^ (M / 2) = (1 + (b - 1)) * b ^ (M / 2) := by ring
        _ = b * b ^ (M / 2) := by rw [show 1 + (b - 1) = b by omega]
        _ = b ^ (M / 2 + 1) := pow_succ'.symm
        _ = b ^ ((M + 1 + 1) / 2) := by rw [hexp]
    have hge1 : 1 ≤ b ^ ((M + 1) / 2) := one_le_pow _ b (by omega)
    have hge2 : 1 ≤ b ^ (M / 2) := one_le_pow _ b (by omega)
    rw [hdiv]
    generalize b ^ ((M + 1) / 2) = A at hge1 ⊢
    generalize b ^ (M / 2) = B at hge2 hpow ⊢
    generalize b ^ ((M + 1 + 1) / 2) = C at hpow ⊢
    omega

/-- Summing fixed-length base-`b` palindrome counts over lengths `1 ≤ n ≤ M` (`2 ≤ b`) is bounded
above by `2 * b ^ ((M + 1) / 2)`. -/
theorem sum_Icc_card_basePalindromesOfLength_le {b M : ℕ} (hb : 2 ≤ b) :
    ∑ n ∈ Icc 1 M, #(basePalindromesOfLength b n) ≤ 2 * b ^ ((M + 1) / 2) := by
  rw [sum_Icc_card_basePalindromesOfLength_eq hb M]
  have hle : b ^ (M / 2) ≤ b ^ ((M + 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- For `2 ≤ b` and any exponent `k : ℕ`, at most `2 * b ^ ((k + 1) / 2)` base-`b` palindromes lie
strictly below `b ^ k`. -/
theorem card_basePalindromesBelow_pow_le {b k : ℕ} (hb : 2 ≤ b) :
    #(basePalindromesBelow b (b ^ k)) ≤ 2 * b ^ ((k + 1) / 2) := by
  rw [basePalindromesBelow_pow_eq_biUnion hb,
    card_biUnion ((pairwiseDisjoint_basePalindromesOfLength b).subset (Set.subset_univ _))]
  exact sum_Icc_card_basePalindromesOfLength_le hb

/-! ### Arbitrary-Offset Digit Slices, Fixed-Width Reversal, and Symmetric Block Updates -/

/-- Contiguous width-`w` radix-`b` digit slice of `M` starting at digit offset `s`. -/
def digitSlice (b s w M : ℕ) : ℕ := M / b ^ s % b ^ w

/-- Definitional expansion of `Nat.digitSlice`. -/
theorem digitSlice_def (b s w M : ℕ) : digitSlice b s w M = M / b ^ s % b ^ w := by rfl

/-- Every width-`0` digit slice vanishes. -/
@[simp, grind =]
theorem digitSlice_zero_width (b s M : ℕ) : digitSlice b s 0 M = 0 := by
  simp [digitSlice_def, Nat.mod_one]

/-- Whenever `0 < b`, every width-`w` radix-`b` slice lies strictly below `b ^ w`. -/
theorem digitSlice_lt {b : ℕ} (hb : 0 < b) (s w M : ℕ) : digitSlice b s w M < b ^ w :=
  mod_lt _ (pow_pos hb w)

/-- At aligned block offsets `s = w * j`, `digitSlice` coincides with `Nat.radixField`. -/
@[simp, grind =]
theorem digitSlice_mul_eq_radixField (b w j M : ℕ) :
    digitSlice b (w * j) w M = radixField b w M j := by rw [digitSlice_def, radixField_def]

/-- Unconditional three-slice radix decomposition of `M` around its width-`w` slice at offset
`s`. -/
theorem eq_mod_add_digitSlice_mul_add_div_mul (b s w M : ℕ) :
    M = M % b ^ s + digitSlice b s w M * b ^ s + M / b ^ (s + w) * b ^ (s + w) := by
  rw [digitSlice_def, pow_add, ← Nat.div_div_eq_div_mul]
  calc
    M = M % b ^ s + b ^ s * (M / b ^ s) := (mod_add_div M (b ^ s)).symm
    _ = M % b ^ s + b ^ s * (M / b ^ s % b ^ w + b ^ w * (M / b ^ s / b ^ w)) := by
          rw [mod_add_div (M / b ^ s) (b ^ w)]
    _ = M % b ^ s + M / b ^ s % b ^ w * b ^ s + M / b ^ s / b ^ w * (b ^ s * b ^ w) := by ring

/-- Individual radix-`b` digits of `digitSlice b s w M` for `0 < b`. -/
theorem div_pow_mod_digitSlice {b : ℕ} (hb : 0 < b) (s w M i : ℕ) :
    digitSlice b s w M / b ^ i % b = if i < w then M / b ^ (s + i) % b else 0 := by
  by_cases hi : i < w
  · simp only [hi, ↓reduceIte, digitSlice_def]
    have hdvd : b ^ (i + 1) ∣ b ^ w := pow_dvd_pow b hi
    calc
      (M / b ^ s % b ^ w) / b ^ i % b
          = ((M / b ^ s % b ^ w) % b ^ (i + 1)) / b ^ i := by
              rw [pow_succ, mod_mul_right_div_self]
      _ = (M / b ^ s % b ^ (i + 1)) / b ^ i := by rw [mod_mod_of_dvd _ hdvd]
      _ = (M / b ^ s) / b ^ i % b := by rw [pow_succ, mod_mul_right_div_self]
      _ = M / b ^ (s + i) % b := by rw [Nat.div_div_eq_div_mul, ← pow_add]
  · simp only [hi, ↓reduceIte]
    have hlt : digitSlice b s w M < b ^ i :=
      (digitSlice_lt hb s w M).trans_le (Nat.pow_le_pow_right hb (not_lt.mp hi))
    rw [div_eq_of_lt hlt, zero_mod]

private lemma eq_of_div_pow_eq_of_forall_digit_eq {b K x y : ℕ}
    (hdiv : x / b ^ K = y / b ^ K) (hdig : ∀ i < K, x / b ^ i % b = y / b ^ i % b) :
    x = y := by
  induction K with
  | zero => simpa using hdiv
  | succ K ih =>
    refine ih ?_ fun i hi ↦ hdig i (Nat.lt_succ_of_lt hi)
    rw [← mod_add_div (x / b ^ K) b, ← mod_add_div (y / b ^ K) b,
      hdig K (Nat.lt_succ_self K), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      ← pow_succ, hdiv]

private lemma eq_of_lt_pow_of_forall_digit_eq {b w x y : ℕ} (hx : x < b ^ w) (hy : y < b ^ w)
    (hdig : ∀ i < w, x / b ^ i % b = y / b ^ i % b) : x = y :=
  eq_of_div_pow_eq_of_forall_digit_eq (by rw [div_eq_of_lt hx, div_eq_of_lt hy]) hdig

/-- Pointwise digit characterization of `digitSlice b s w M = v` when `0 < b` and `v < b ^ w`. -/
theorem digitSlice_eq_iff_forall_digit_eq {b s w M v : ℕ} (hb : 0 < b) (hv : v < b ^ w) :
    digitSlice b s w M = v ↔ ∀ i < w, M / b ^ (s + i) % b = v / b ^ i % b := by
  constructor
  · intro h i hi
    have hd := div_pow_mod_digitSlice hb s w M i
    simpa only [hi, ↓reduceIte, h] using hd.symm
  · intro h
    refine eq_of_lt_pow_of_forall_digit_eq (digitSlice_lt hb s w M) hv fun i hi ↦ ?_
    rw [div_pow_mod_digitSlice hb, ite_eq_left hi, h i hi]

/-- When `2 ≤ b` and `s + w ≤ (Nat.digits b M).length`, `digitSlice b s w M` evaluates the
contiguous sublist `((Nat.digits b M).drop s).take w` via `Nat.ofDigits b`. -/
theorem digitSlice_eq_ofDigits_take_drop {b s w M : ℕ} (hb : 2 ≤ b)
    (hsw : s + w ≤ (Nat.digits b M).length) :
    digitSlice b s w M = Nat.ofDigits b (((Nat.digits b M).drop s).take w) := by
  set D := Nat.digits b M
  set A := D.take s
  set L := (D.drop s).take w
  set C := D.drop (s + w)
  have hA_len : A.length = s := List.length_take_of_le (by omega)
  have hL_len : L.length = w := by
    simp only [L, List.length_take, List.length_drop]
    omega
  have hsplit : D = A ++ (L ++ C) := by
    have h1 : A ++ D.drop s = D := List.take_append_drop s D
    have h2 : L ++ C = D.drop s := by
      simpa only [L, C, List.drop_drop, Nat.add_comm w s] using List.take_append_drop w (D.drop s)
    rw [h2, h1]
  have hA_lt : Nat.ofDigits b A < b ^ s := by
    rw [← hA_len]
    exact ofDigits_lt_base_pow_length hb fun x hx ↦ digits_lt_base hb (List.mem_of_mem_take hx)
  have hL_lt : Nat.ofDigits b L < b ^ w := by
    rw [← hL_len]
    exact ofDigits_lt_base_pow_length hb fun x hx ↦
      digits_lt_base hb (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have hM : M = Nat.ofDigits b A + b ^ s * (Nat.ofDigits b L + b ^ w * Nat.ofDigits b C) := by
    calc
      M = Nat.ofDigits b D := (ofDigits_digits b M).symm
      _ = Nat.ofDigits b (A ++ (L ++ C)) := by rw [hsplit]
      _ = Nat.ofDigits b A + b ^ s * (Nat.ofDigits b L + b ^ w * Nat.ofDigits b C) := by
            rw [ofDigits_append, ofDigits_append, hA_len, hL_len]
  have hPs : 0 < b ^ s := pow_pos (by omega) s
  rw [digitSlice_def, hM, add_mul_div_left _ _ hPs, div_eq_of_lt hA_lt, zero_add,
    Nat.mul_comm (b ^ w), add_mul_mod_self_right, mod_eq_of_lt hL_lt]

/-- Fixed-width radix-`b` digit reversal reversing the `w` least significant base-`b` digits of
`v`. -/
def digitRev (b w v : ℕ) : ℕ := ∑ i ∈ range w, (v / b ^ (w - 1 - i) % b) * b ^ i

/-- Definitional expansion of `Nat.digitRev`. -/
theorem digitRev_def (b w v : ℕ) :
    digitRev b w v = ∑ i ∈ range w, (v / b ^ (w - 1 - i) % b) * b ^ i := by rfl

/-- Width-`0` digit reversal vanishes. -/
@[simp, grind =]
theorem digitRev_zero_width (b v : ℕ) : digitRev b 0 v = 0 := by simp [digitRev_def]

/-- Reversing `0` at any width `w` yields `0`. -/
@[simp, grind =]
theorem digitRev_zero_val (b w : ℕ) : digitRev b w 0 = 0 := by simp [digitRev_def]

private lemma ofDigits_map_range (b w : ℕ) (f : ℕ → ℕ) :
    Nat.ofDigits b ((List.range w).map f) = ∑ i ∈ range w, f i * b ^ i := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ofDigits_append,
      List.length_map, List.length_range, ofDigits_singleton, ih, sum_range_succ,
      Nat.mul_comm (b ^ w)]

/-- `Nat.digitRev b w v` coincides with `Nat.ofDigits b` applied to the reversed width-`w` digit
list `(List.range w).map (fun i ↦ v / b ^ (w - 1 - i) % b)`. -/
theorem digitRev_eq_ofDigits (b w v : ℕ) :
    digitRev b w v = Nat.ofDigits b ((List.range w).map fun i ↦ v / b ^ (w - 1 - i) % b) :=
  (ofDigits_map_range b w _).symm

private lemma ofDigits_lt_pow_length {b : ℕ} {L : List ℕ}
    (hL : ∀ x ∈ L, x < b) : Nat.ofDigits b L < b ^ L.length := by
  induction L with
  | nil => simp
  | cons d tl ih =>
    rw [ofDigits_cons, List.length_cons, pow_succ']
    have hd : d < b := hL d List.mem_cons_self
    have htl : Nat.ofDigits b tl + 1 ≤ b ^ tl.length :=
      ih fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    calc
      d + b * Nat.ofDigits b tl < b + b * Nat.ofDigits b tl := Nat.add_lt_add_right hd _
      _ = b * (Nat.ofDigits b tl + 1) := by ring
      _ ≤ b * b ^ tl.length := Nat.mul_le_mul_left b htl

/-- Whenever `0 < b`, the width-`w` digit reversal `digitRev b w v` lies strictly below
`b ^ w`. -/
theorem digitRev_lt {b : ℕ} (hb : 0 < b) (w v : ℕ) : digitRev b w v < b ^ w := by
  rw [digitRev_eq_ofDigits]
  refine (ofDigits_lt_pow_length ?_).trans_eq (by simp)
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact mod_lt _ hb

/-- Individual radix-`b` digits of `digitRev b w v` for `0 < b`. -/
theorem div_pow_mod_digitRev {b : ℕ} (hb : 0 < b) (w v i : ℕ) :
    digitRev b w v / b ^ i % b = if i < w then v / b ^ (w - 1 - i) % b else 0 := by
  set L := (List.range w).map fun j ↦ v / b ^ (w - 1 - j) % b
  have hL_lt : ∀ x ∈ L, x < b := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact mod_lt _ hb
  have hdrop_lt : ∀ x ∈ L.drop i, x < b := fun x hx ↦ hL_lt x (List.mem_of_mem_drop hx)
  rw [digitRev_eq_ofDigits, ofDigits_div_pow_eq_ofDigits_drop i hb L hL_lt]
  conv_lhs => enter [2]; rw [← pow_one b]
  rw [ofDigits_mod_pow_eq_ofDigits_take 1 hb (L.drop i) hdrop_lt]
  by_cases hi : i < w
  · have hiL : i < L.length := by simpa [L] using hi
    have htd : (L.drop i).take 1 = [L[i]] := by
      rw [List.drop_eq_getElem_cons hiL, List.take_succ_cons, List.take_zero]
    simp [hi, htd, L]
  · have hiL : L.length ≤ i := by simpa [L] using not_lt.mp hi
    simp [hi, List.drop_of_length_le hiL]

/-- Fixed-width digit reversal is an involution on values `v < b ^ w` when `0 < b`. -/
@[simp]
theorem digitRev_digitRev {b w v : ℕ} (hb : 0 < b) (hv : v < b ^ w) :
    digitRev b w (digitRev b w v) = v := by
  refine eq_of_lt_pow_of_forall_digit_eq (digitRev_lt hb w _) hv fun i hi ↦ ?_
  rw [div_pow_mod_digitRev hb, ite_eq_left hi, div_pow_mod_digitRev hb, ite_eq_left (by omega),
    show w - 1 - (w - 1 - i) = i by omega]

/-- For a length-`n` base-`b` palindrome `p` and `s + w ≤ n`, the mirrored slice at offset
`n - s - w` equals the width-`w` reversal of the slice at offset `s`. -/
theorem digitSlice_mirror_eq_digitRev {b n s w p : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hp : p ∈ basePalindromesOfLength b n) (hsw : s + w ≤ n) :
    digitSlice b (n - s - w) w p = digitRev b w (digitSlice b s w p) := by
  have hb0 : 0 < b := by omega
  obtain ⟨_, _, hp_sym⟩ := (mem_basePalindromesOfLength_iff_digits_symm hb hn).mp hp
  rw [digitSlice_eq_iff_forall_digit_eq hb0 (digitRev_lt hb0 w _)]
  intro i hi
  rw [div_pow_mod_digitRev hb0, ite_eq_left hi, div_pow_mod_digitSlice hb0,
    ite_eq_left (by omega), hp_sym (n - s - w + i) (by omega),
    show n - 1 - (n - s - w + i) = s + (w - 1 - i) by omega]

/-- Single-slice update operator replacing the width-`w` radix-`b` slice of `M` at offset `s` by
`v` when `v < b ^ w`, and leaving `M` unchanged when `v ≥ b ^ w`. -/
def setDigitSlice (b s w M v : ℕ) : ℕ :=
  if v < b ^ w then M - digitSlice b s w M * b ^ s + v * b ^ s else M

/-- Definitional expansion of `Nat.setDigitSlice`. -/
theorem setDigitSlice_def (b s w M v : ℕ) :
    setDigitSlice b s w M v =
      if v < b ^ w then M - digitSlice b s w M * b ^ s + v * b ^ s else M := by rfl

private lemma setDigitSlice_of_not_lt {b s w M v : ℕ} (hv : ¬ v < b ^ w) :
    setDigitSlice b s w M v = M := by
  rw [setDigitSlice_def, ite_eq_right_iff.mpr fun h ↦ absurd h hv]

/-- Three-slice radix expansion of `setDigitSlice b s w M v` when `v < b ^ w`. -/
theorem setDigitSlice_eq_mod_add_mul_add_div_mul {b s w M v : ℕ} (hv : v < b ^ w) :
    setDigitSlice b s w M v =
      M % b ^ s + v * b ^ s + M / b ^ (s + w) * b ^ (s + w) := by
  rw [setDigitSlice_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
  have hsub :
      M - digitSlice b s w M * b ^ s = M % b ^ s + M / b ^ (s + w) * b ^ (s + w) := by
    conv_lhs => enter [1]; rw [eq_mod_add_digitSlice_mul_add_div_mul b s w M]
    rw [Nat.add_right_comm (M % b ^ s), Nat.add_sub_cancel]
  rw [hsub]
  ring

private lemma mod_add_mul_lt_pow_add {b s w M v : ℕ} (hb : 0 < b) (hv : v < b ^ w) :
    M % b ^ s + v * b ^ s < b ^ (s + w) := by
  have hmod : M % b ^ s < b ^ s := mod_lt M (pow_pos hb s)
  have hv1 : v + 1 ≤ b ^ w := hv
  calc
    M % b ^ s + v * b ^ s < b ^ s + v * b ^ s := Nat.add_lt_add_right hmod _
    _ = (v + 1) * b ^ s := by ring
    _ ≤ b ^ w * b ^ s := Nat.mul_le_mul_right _ hv1
    _ = b ^ (s + w) := by rw [← pow_add, Nat.add_comm]

private lemma setDigitSlice_div_pow_eq {b s w M v K : ℕ} (hb : 0 < b) (hK : s + w ≤ K) :
    setDigitSlice b s w M v / b ^ K = M / b ^ K := by
  by_cases hv : v < b ^ w
  · have hM' := setDigitSlice_eq_mod_add_mul_add_div_mul (M := M) (s := s) hv
    have hlt : M % b ^ s + v * b ^ s < b ^ (s + w) := mod_add_mul_lt_pow_add hb hv
    have hP_pos : 0 < b ^ (s + w) := pow_pos hb (s + w)
    have hdiv0 : setDigitSlice b s w M v / b ^ (s + w) = M / b ^ (s + w) := by
      rw [hM', Nat.mul_comm (M / b ^ (s + w)), add_mul_div_left _ _ hP_pos,
        div_eq_of_lt hlt, zero_add]
    have hpow : b ^ K = b ^ (s + w) * b ^ (K - (s + w)) := by
      rw [← pow_add, Nat.add_sub_of_le hK]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv0]
  · rw [setDigitSlice_of_not_lt hv]

/-- Reading back the updated width-`w` slice at offset `s` returns `v` whenever `0 < b` and
`v < b ^ w`. -/
theorem digitSlice_setDigitSlice_self {b s w M v : ℕ} (hb : 0 < b) (hv : v < b ^ w) :
    digitSlice b s w (setDigitSlice b s w M v) = v := by
  have hP : 0 < b ^ s := pow_pos hb s
  have hdiv : setDigitSlice b s w M v / b ^ s = v + M / (b ^ s * b ^ w) * b ^ w := by
    rw [setDigitSlice_eq_mod_add_mul_add_div_mul hv, pow_add,
      show M % b ^ s + v * b ^ s + M / (b ^ s * b ^ w) * (b ^ s * b ^ w) =
        M % b ^ s + b ^ s * (v + M / (b ^ s * b ^ w) * b ^ w) by ring,
      add_mul_div_left _ _ hP, div_eq_of_lt (mod_lt M hP), zero_add]
  rw [digitSlice_def, hdiv, add_mul_mod_self_right, mod_eq_of_lt hv]

/-- Pointwise base-`b` digit formula for `setDigitSlice b s w M v` when `0 < b` and `v < b ^ w`. -/
theorem div_pow_mod_setDigitSlice {b s w M v : ℕ} (hb : 0 < b) (hv : v < b ^ w) (k : ℕ) :
    setDigitSlice b s w M v / b ^ k % b =
      if s ≤ k ∧ k < s + w then v / b ^ (k - s) % b else M / b ^ k % b := by
  by_cases hwin : s ≤ k ∧ k < s + w
  · rw [ite_eq_left hwin]
    obtain ⟨hsk, hksw⟩ := hwin
    have hd := div_pow_mod_digitSlice hb s w (setDigitSlice b s w M v) (k - s)
    rw [digitSlice_setDigitSlice_self hb hv, ite_eq_left (by omega), Nat.add_sub_of_le hsk] at hd
    exact hd.symm
  · rw [ite_eq_right hwin]
    rcases lt_or_ge k s with hks | hsk
    · have hks1 : k + 1 ≤ s := hks
      have hd1 : b ^ (k + 1) ∣ v * b ^ s := dvd_mul_of_dvd_right (pow_dvd_pow b hks1) v
      have hd2 : b ^ (k + 1) ∣ M / b ^ (s + w) * b ^ (s + w) :=
        dvd_mul_of_dvd_right (pow_dvd_pow b (hks1.trans (Nat.le_add_right s w))) _
      have hmod_eq : setDigitSlice b s w M v % b ^ (k + 1) = M % b ^ (k + 1) := by
        rw [setDigitSlice_eq_mod_add_mul_add_div_mul hv, Nat.add_mod,
          Nat.mod_eq_zero_of_dvd hd2, add_zero, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd1,
          add_zero, Nat.mod_mod, mod_mod_of_dvd _ (pow_dvd_pow b hks1), Nat.mod_mod]
      rw [← mod_mul_right_div_self, ← mod_mul_right_div_self, ← pow_succ, hmod_eq]
    · have hge : s + w ≤ k := not_lt.mp fun hlt ↦ hwin ⟨hsk, hlt⟩
      rw [setDigitSlice_div_pow_eq hb hge]

/-- Updating `[s₁, s₁ + w₁)` leaves any interval-disjoint slice `[s₂, s₂ + w₂)` unchanged when
`0 < b` (including degenerate widths `w₁ = 0` or `w₂ = 0`). -/
theorem digitSlice_setDigitSlice_of_disjoint_Ico {b s₁ w₁ s₂ w₂ M v : ℕ} (hb : 0 < b)
    (hdisj : Disjoint (Ico s₂ (s₂ + w₂)) (Ico s₁ (s₁ + w₁))) :
    digitSlice b s₂ w₂ (setDigitSlice b s₁ w₁ M v) = digitSlice b s₂ w₂ M := by
  by_cases hv : v < b ^ w₁
  · rw [digitSlice_eq_iff_forall_digit_eq hb (digitSlice_lt hb s₂ w₂ M)]
    intro i hi
    have hnot : ¬ (s₁ ≤ s₂ + i ∧ s₂ + i < s₁ + w₁) := fun h ↦
      Finset.disjoint_left.mp hdisj
        (mem_Ico.mpr ⟨Nat.le_add_right s₂ i, Nat.add_lt_add_left hi s₂⟩) (mem_Ico.mpr h)
    rw [div_pow_mod_setDigitSlice hb hv, div_pow_mod_digitSlice hb, ite_eq_left hi,
      ite_eq_right hnot]
  · rw [setDigitSlice_of_not_lt hv]

/-- Updating `[s₁, s₁ + w₁)` leaves any ordered non-overlapping slice `[s₂, s₂ + w₂)` unchanged
when `0 < b`. -/
theorem digitSlice_setDigitSlice_of_disjoint {b s₁ w₁ s₂ w₂ M v : ℕ} (hb : 0 < b)
    (hdisj : s₁ + w₁ ≤ s₂ ∨ s₂ + w₂ ≤ s₁) :
    digitSlice b s₂ w₂ (setDigitSlice b s₁ w₁ M v) = digitSlice b s₂ w₂ M := by
  refine digitSlice_setDigitSlice_of_disjoint_Ico hb
    (Finset.disjoint_left.mpr fun x hx₂ hx₁ ↦ ?_)
  rw [mem_Ico] at hx₁ hx₂; omega

/-- Signed `ℤ`-cast increment formula for `setDigitSlice b s w M v` when `v < b ^ w`. -/
theorem natCast_setDigitSlice {b s w M v : ℕ} (hv : v < b ^ w) :
    ((setDigitSlice b s w M v : ℕ) : ℤ) =
      (M : ℤ) + (b : ℤ) ^ s * ((v : ℤ) - (digitSlice b s w M : ℤ)) := by
  have hle : digitSlice b s w M * b ^ s ≤ M := by
    conv_rhs => rw [eq_mod_add_digitSlice_mul_add_div_mul b s w M]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  rw [setDigitSlice_def, ite_eq_left hv, Nat.cast_add, Nat.cast_sub hle, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_pow]
  ring

private lemma setDigitSlice_comm_of_disjoint {b s₁ w₁ s₂ w₂ M v₁ v₂ : ℕ} (hb : 0 < b)
    (hdisj : s₁ + w₁ ≤ s₂ ∨ s₂ + w₂ ≤ s₁) :
    setDigitSlice b s₂ w₂ (setDigitSlice b s₁ w₁ M v₁) v₂ =
      setDigitSlice b s₁ w₁ (setDigitSlice b s₂ w₂ M v₂) v₁ := by
  by_cases hv₁ : v₁ < b ^ w₁
  · by_cases hv₂ : v₂ < b ^ w₂
    · set K := max (s₁ + w₁) (s₂ + w₂)
      have hK₁ : s₁ + w₁ ≤ K := le_max_left _ _
      have hK₂ : s₂ + w₂ ≤ K := le_max_right _ _
      refine eq_of_div_pow_eq_of_forall_digit_eq (b := b) (K := K) ?_ fun k _ ↦ ?_
      · rw [setDigitSlice_div_pow_eq hb hK₂, setDigitSlice_div_pow_eq hb hK₁,
          setDigitSlice_div_pow_eq hb hK₁, setDigitSlice_div_pow_eq hb hK₂]
      · rw [div_pow_mod_setDigitSlice hb hv₂, div_pow_mod_setDigitSlice hb hv₁,
          div_pow_mod_setDigitSlice hb hv₁, div_pow_mod_setDigitSlice hb hv₂]
        by_cases h1 : s₁ ≤ k ∧ k < s₁ + w₁
        · have h2 : ¬ (s₂ ≤ k ∧ k < s₂ + w₂) := by omega
          simp [h1, h2]
        · simp [h1]
    · simp [setDigitSlice_of_not_lt hv₂]
  · simp [setDigitSlice_of_not_lt hv₁]

/-- Symmetric block-update operator installing `v` at `[s, s + w)` and its width-`w` digit
reversal `digitRev b w v` at the mirrored slice `[n - s - w, n - s)`. -/
def setSymmetricSlice (b n s w M v : ℕ) : ℕ :=
  setDigitSlice b (n - s - w) w (setDigitSlice b s w M v) (digitRev b w v)

/-- Definitional expansion of `Nat.setSymmetricSlice`. -/
theorem setSymmetricSlice_def (b n s w M v : ℕ) :
    setSymmetricSlice b n s w M v =
      setDigitSlice b (n - s - w) w (setDigitSlice b s w M v) (digitRev b w v) := by rfl

/-- Symmetric interior slice updates preserve `basePalindromesOfLength b n`: for `2 ≤ b`,
`1 ≤ n`, `p ∈ basePalindromesOfLength b n`, `1 ≤ s`, `2 * (s + w) ≤ n`, and `v < b ^ w`,
`setSymmetricSlice b n s w p v ∈ basePalindromesOfLength b n`. -/
theorem setSymmetricSlice_mem_basePalindromesOfLength {b n s w p v : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hp : p ∈ basePalindromesOfLength b n) (hs : 1 ≤ s) (hsw : 2 * (s + w) ≤ n) (hv : v < b ^ w) :
    setSymmetricSlice b n s w p v ∈ basePalindromesOfLength b n := by
  have hb0 : 0 < b := by omega
  have hrev : digitRev b w v < b ^ w := digitRev_lt hb0 w v
  obtain ⟨hp_lo, hp_hi, hp_sym⟩ := (mem_basePalindromesOfLength_iff_digits_symm hb hn).mp hp
  rw [mem_basePalindromesOfLength_iff_digits_symm hb hn]
  have hdig : ∀ k, setSymmetricSlice b n s w p v / b ^ k % b =
      if n - s - w ≤ k ∧ k < n - s - w + w then digitRev b w v / b ^ (k - (n - s - w)) % b
      else if s ≤ k ∧ k < s + w then v / b ^ (k - s) % b
      else p / b ^ k % b := fun k ↦ by
    rw [setSymmetricSlice_def, div_pow_mod_setDigitSlice hb0 hrev, div_pow_mod_setDigitSlice hb0 hv]
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · have htop := hdig (n - 1)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at htop
    have hp_top_pos : 0 < p / b ^ (n - 1) := Nat.div_pos hp_lo (pow_pos hb0 (n - 1))
    have hp_top_lt : p / b ^ (n - 1) < b :=
      Nat.div_lt_of_lt_mul (by rwa [← pow_succ, Nat.sub_add_cancel hn])
    have hp_top_mod : p / b ^ (n - 1) % b ≠ 0 := by rw [mod_eq_of_lt hp_top_lt]; omega
    rw [← htop] at hp_top_mod
    by_contra hlt
    exact hp_top_mod (by rw [div_eq_of_lt (not_le.mp hlt), zero_mod])
  · have hdiv0 : setSymmetricSlice b n s w p v / b ^ n = 0 := by
      rw [setSymmetricSlice_def, setDigitSlice_div_pow_eq hb0 (by omega),
        setDigitSlice_div_pow_eq hb0 (by omega), div_eq_of_lt hp_hi]
    by_contra hge
    have hpos : 0 < setSymmetricSlice b n s w p v / b ^ n :=
      Nat.div_pos (not_lt.mp hge) (pow_pos hb0 n)
    omega
  · rw [hdig i, hdig (n - 1 - i)]
    by_cases h1 : n - s - w ≤ i ∧ i < n - s - w + w
    · have h1' : ¬ (n - s - w ≤ n - 1 - i ∧ n - 1 - i < n - s - w + w) := by omega
      have h2' : s ≤ n - 1 - i ∧ n - 1 - i < s + w := by omega
      have hexp : w - 1 - (i - (n - s - w)) = n - 1 - i - s := by omega
      rw [ite_eq_left h1, ite_eq_right h1', ite_eq_left h2', div_pow_mod_digitRev hb0,
        ite_eq_left (by omega), hexp]
    · rw [ite_eq_right h1]
      by_cases h2 : s ≤ i ∧ i < s + w
      · have h1' : n - s - w ≤ n - 1 - i ∧ n - 1 - i < n - s - w + w := by omega
        have hexp : w - 1 - (n - 1 - i - (n - s - w)) = i - s := by omega
        rw [ite_eq_left h2, ite_eq_left h1', div_pow_mod_digitRev hb0,
          ite_eq_left (by omega), hexp]
      · have h1' : ¬ (n - s - w ≤ n - 1 - i ∧ n - 1 - i < n - s - w + w) := by omega
        have h2' : ¬ (s ≤ n - 1 - i ∧ n - 1 - i < s + w) := by omega
        rw [ite_eq_right h2, ite_eq_right h1', ite_eq_right h2', hp_sym i hi]

/-- Reading `[s, s + w)` after `setSymmetricSlice b n s w M v` returns `v` whenever `0 < b`,
`2 * (s + w) ≤ n`, and `v < b ^ w`. -/
theorem digitSlice_setSymmetricSlice_self {b n s w M v : ℕ} (hb : 0 < b)
    (hsw : 2 * (s + w) ≤ n) (hv : v < b ^ w) :
    digitSlice b s w (setSymmetricSlice b n s w M v) = v := by
  rw [setSymmetricSlice_def, digitSlice_setDigitSlice_of_disjoint hb (Or.inr (by omega)),
    digitSlice_setDigitSlice_self hb hv]

/-- Reading the mirrored slice `[n - s - w, n - s - w + w)` after `setSymmetricSlice b n s w M v`
returns `digitRev b w v` whenever `0 < b`. -/
theorem digitSlice_setSymmetricSlice_mirror {b : ℕ} (hb : 0 < b) (n s w M v : ℕ) :
    digitSlice b (n - s - w) w (setSymmetricSlice b n s w M v) = digitRev b w v :=
  digitSlice_setDigitSlice_self hb (digitRev_lt hb w v)

/-- `setSymmetricSlice b n s w M v` leaves any slice `[t, t + u)` interval-disjoint from both
`[s, s + w)` and `[n - s - w, n - s - w + w)` unchanged when `0 < b` (including `w = 0` or
`u = 0`). -/
theorem digitSlice_setSymmetricSlice_of_disjoint_Ico {b n s w t u M v : ℕ} (hb : 0 < b)
    (h₁ : Disjoint (Ico t (t + u)) (Ico s (s + w)))
    (h₂ : Disjoint (Ico t (t + u)) (Ico (n - s - w) (n - s - w + w))) :
    digitSlice b t u (setSymmetricSlice b n s w M v) = digitSlice b t u M := by
  rw [setSymmetricSlice_def, digitSlice_setDigitSlice_of_disjoint_Ico hb h₂,
    digitSlice_setDigitSlice_of_disjoint_Ico hb h₁]

/-- `setSymmetricSlice b n s₁ w₁ M v` leaves any slice `[s₂, s₂ + w₂)` separated from both
`[s₁, s₁ + w₁)` and `[n - s₁ - w₁, n - s₁ - w₁ + w₁)` unchanged when `0 < b`. -/
theorem digitSlice_setSymmetricSlice_of_disjoint {b n s₁ w₁ s₂ w₂ M v : ℕ} (hb : 0 < b)
    (h₁ : s₁ + w₁ ≤ s₂ ∨ s₂ + w₂ ≤ s₁)
    (h₂ : n - s₁ - w₁ + w₁ ≤ s₂ ∨ s₂ + w₂ ≤ n - s₁ - w₁) :
    digitSlice b s₂ w₂ (setSymmetricSlice b n s₁ w₁ M v) = digitSlice b s₂ w₂ M := by
  rw [setSymmetricSlice_def, digitSlice_setDigitSlice_of_disjoint hb h₂,
    digitSlice_setDigitSlice_of_disjoint hb h₁]

/-- Disjoint lower-half symmetric slice updates (`s₁ + w₁ ≤ s₂` and `2 * (s₂ + w₂) ≤ n`) commute
for all `0 < b`. -/
theorem setSymmetricSlice_comm {b n s₁ w₁ s₂ w₂ M v₁ v₂ : ℕ} (hb : 0 < b)
    (hs₁ : s₁ + w₁ ≤ s₂) (h₂ : 2 * (s₂ + w₂) ≤ n) :
    setSymmetricSlice b n s₂ w₂ (setSymmetricSlice b n s₁ w₁ M v₁) v₂ =
      setSymmetricSlice b n s₁ w₁ (setSymmetricSlice b n s₂ w₂ M v₂) v₁ := by
  simp only [setSymmetricSlice_def]
  rw [setDigitSlice_comm_of_disjoint hb (v₁ := digitRev b w₁ v₁) (v₂ := v₂) (Or.inr (by omega)),
    setDigitSlice_comm_of_disjoint hb (v₁ := digitRev b w₁ v₁) (v₂ := digitRev b w₂ v₂)
      (Or.inr (by omega)),
    setDigitSlice_comm_of_disjoint hb (v₁ := v₁) (v₂ := v₂) (Or.inl hs₁),
    setDigitSlice_comm_of_disjoint hb (v₁ := v₁) (v₂ := digitRev b w₂ v₂) (Or.inl (by omega))]

/-- Signed `ℤ`-cast increment formula for `setSymmetricSlice b n s w p v` on a length-`n` base-`b`
palindrome `p` when `2 ≤ b`, `1 ≤ n`, `2 * (s + w) ≤ n`, and `v < b ^ w`. -/
theorem natCast_setSymmetricSlice {b n s w p v : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hp : p ∈ basePalindromesOfLength b n) (hsw : 2 * (s + w) ≤ n) (hv : v < b ^ w) :
    ((setSymmetricSlice b n s w p v : ℕ) : ℤ) =
      (p : ℤ) + (b : ℤ) ^ s * ((v : ℤ) - (digitSlice b s w p : ℤ)) +
        (b : ℤ) ^ (n - s - w) *
          ((digitRev b w v : ℤ) - (digitRev b w (digitSlice b s w p) : ℤ)) := by
  have hb0 : 0 < b := by omega
  rw [setSymmetricSlice_def, natCast_setDigitSlice (digitRev_lt hb0 w v),
    digitSlice_setDigitSlice_of_disjoint hb0 (Or.inl (by omega)),
    digitSlice_mirror_eq_digitRev hb hn hp (by omega), natCast_setDigitSlice hv]

/-! ### Concrete Enumeration Benchmarks and Boundary Sharpness -/

/-- There are exactly `90` four-digit base-`10` palindromes (`1001` through `9999`). -/
theorem card_basePalindromesOfLength_ten_four : #(basePalindromesOfLength 10 4) = 90 := by
  rw [card_basePalindromesOfLength (by decide) (by decide)]
  decide

/-- There are exactly `16` nine-bit binary palindromes (`2 ^ 8 + 1` through `2 ^ 9 - 1`). -/
theorem card_basePalindromesOfLength_two_nine : #(basePalindromesOfLength 2 9) = 16 := by
  rw [card_basePalindromesOfLength (by decide) (by decide)]
  decide

/-- Boundary-sharpness witness for `1 ≤ s` in `setSymmetricSlice_mem_basePalindromesOfLength`:
`1221` is a `4`-digit decimal palindrome, whereas zeroing its outer slice at offset `s = 0` yields
`220 ∉ basePalindromesOfLength 10 4`. -/
theorem setSymmetricSlice_zero_offset_not_mem_witness :
    1221 ∈ basePalindromesOfLength 10 4 ∧
      setSymmetricSlice 10 4 0 1 1221 0 ∉ basePalindromesOfLength 10 4 := by
  rw [mem_basePalindromesOfLength_iff_digits_symm (by decide) (by decide),
    mem_basePalindromesOfLength_iff_digits_symm (by decide) (by decide)]
  decide

end Nat
