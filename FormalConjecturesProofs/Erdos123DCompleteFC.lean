module

public import Mathlib

/-!
# Erdős Problem 123: `{3^a 5^b 7^c}` is d-complete (Erdős–Lewin)

Formal Conjectures `FormalConjectures/ErdosProblems/123.lean` @ `5df6107b116f`,
theorem `Erdos123.erdos_123.variants.erdos_lewin_3_5_7`. The definition `IsDComplete` and the
statement are copied verbatim (the `@[category ...]` attribute and the `FormalConjecturesUtil`
import are dropped, as everywhere in this repository).

Every `n ≥ 1728` is a sum of distinct numbers `3^a 5^b 7^c`, none dividing another.

Route (our own write-up; [ErLe96] was not consulted).
* Tripling. If `s` represents `m`, then `3 • s` represents `3m`.
* Adding a top layer. Let `U` be an antichain of numbers `5^b 7^c` (prime to `3`), each larger
  than `m`. If `s` represents `m`, then `U ∪ 3 • s` represents `ΣU + 3m`: no `3x` divides a
  `u ∈ U` (since `3 ∤ u`), and `u ∣ 3x` would give `u ∣ x ≤ m < u`.
* Large `n` (`n ≥ 48400`). If `3 ∣ n`, triple a representation of `n/3`. Otherwise one top
  term suffices: the numbers `25·7^k, 49·7^k` (all `≡ 1 mod 3`) form a chain with consecutive
  ratios `49/25` and `25/7 < 4`, and five times the chain is `≡ 2 mod 3`. So some `t ≡ n mod 3`
  lies in `(n/4, 25n/28]`, and `m = (n - t)/3` satisfies `t > m ≥ n/28 > 1727`.
* Small `n` (`n < 48400`). A kernel `decide` (in chunks) checks that every `n` outside an
  explicit 85-element exception list (all `≤ 1727`) reduces, by one of the three steps above with
  one or two top terms, to a smaller `m` outside the list.

Related work: the general `erdos_123` (every pairwise coprime `a, b, c > 1`) has a Lean proof by
Alexeev in `plby/lean-proofs` (`ErdosProblems/Erdos123.lean`); that repository carries no
license, so no code from it is used here.

Reference: [ErLe96] Erdős, P. and Lewin, Mordechai, *d-complete sequences of integers*.
Math. Comp. (1996), 837-840.
-/

@[expose] public section

open Filter
open Submonoid
open scoped Pointwise

namespace Erdos123

/--
A sequence is said to be $d$-complete if every large integer is the sum of distinct integers from the
sequence, none of which divide any other. This particular case of $d$-completeness was conjectured by
Erdős and Lewin [ErLe96], who (among other related results) prove this when $a=3$, $b=5$, and $c=7$.
-/
def IsDComplete (A : Set ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ s : Finset ℕ,
    -- The summands come from A
    (s : Set ℕ) ⊆ A ∧
    -- No summand divides another
    IsAntichain (· ∣ ·) (s : Set ℕ) ∧
    -- They sum to n
    s.sum id = n

end Erdos123

namespace Erdos123DCompleteFC

open Erdos123

/-- `n` is a sum of distinct numbers `3^a 5^b 7^c`, none dividing another. -/
def Rep (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (s : Set ℕ) ⊆ ↑(powers 3) * ↑(powers 5) * ↑(powers 7) ∧
    IsAntichain (· ∣ ·) (s : Set ℕ) ∧ s.sum id = n

lemma mem_A_iff {x : ℕ} :
    x ∈ (↑(powers 3) * ↑(powers 5) * ↑(powers 7) : Set ℕ) ↔
      ∃ a b c : ℕ, 3 ^ a * 5 ^ b * 7 ^ c = x := by
  simp only [Set.mem_mul, SetLike.mem_coe, Submonoid.mem_powers_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
    exact ⟨a, b, c, rfl⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩, _, ⟨c, rfl⟩, rfl⟩

lemma pos_of_mem_A {x : ℕ} (hx : x ∈ (↑(powers 3) * ↑(powers 5) * ↑(powers 7) : Set ℕ)) :
    0 < x := by
  obtain ⟨a, b, c, rfl⟩ := mem_A_iff.1 hx
  positivity

lemma rep_zero : Rep 0 := ⟨∅, by simp, by simp, by simp⟩

/-- A top term: a number `5^b 7^c`. -/
def IsTop (u : ℕ) : Prop := ∃ b c : ℕ, u = 5 ^ b * 7 ^ c

lemma IsTop.coprime_three {u : ℕ} (hu : IsTop u) : Nat.Coprime u 3 := by
  obtain ⟨b, c, rfl⟩ := hu
  exact Nat.coprime_mul_iff_left.2 ⟨Nat.Coprime.pow_left b (by norm_num),
    Nat.Coprime.pow_left c (by norm_num)⟩

lemma IsTop.not_three_dvd {u : ℕ} (hu : IsTop u) : ¬ 3 ∣ u := by
  intro h
  have h1 := Nat.Coprime.coprime_dvd_right h hu.coprime_three.symm
  norm_num at h1

lemma IsTop.mem_A {u : ℕ} (hu : IsTop u) :
    u ∈ (↑(powers 3) * ↑(powers 5) * ↑(powers 7) : Set ℕ) := by
  obtain ⟨b, c, rfl⟩ := hu
  exact mem_A_iff.2 ⟨0, b, c, by ring⟩

/-- Tripling a representation and adding a top layer `U`. -/
lemma rep_add (U : Finset ℕ) (hU : ∀ u ∈ U, IsTop u)
    (hUa : IsAntichain (· ∣ ·) (U : Set ℕ)) {m : ℕ} (hm : ∀ u ∈ U, m < u) (hr : Rep m) :
    Rep (U.sum id + 3 * m) := by
  obtain ⟨s, hsA, hsa, hsum⟩ := hr
  have hinj : Function.Injective (fun x : ℕ => 3 * x) := fun x y h => by
    simpa using h
  have hle : ∀ x ∈ s, x ≤ m := fun x hx => by
    rw [← hsum]; exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
  have hpos : ∀ x ∈ s, 0 < x := fun x hx => pos_of_mem_A (hsA hx)
  have hdisj : Disjoint U (s.image (fun x => 3 * x)) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hu'
    exact (hU _ hu).not_three_dvd (dvd_mul_right 3 x)
  refine ⟨U ∪ s.image (fun x => 3 * x), ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
    · exact (hU y hy).mem_A
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨a, b, c, rfl⟩ := mem_A_iff.1 (hsA hx)
      exact mem_A_iff.2 ⟨a + 1, b, c, by ring⟩
  · intro y hy z hz hyz
    show ¬ y ∣ z
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy <;>
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hz) with hz | hz
    · exact hUa hy hz hyz
    · -- `u ∣ 3x` is impossible
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      intro hd
      have hd' : y ∣ x := (hU y hy).coprime_three.dvd_of_dvd_mul_left hd
      have := Nat.le_of_dvd (hpos x hx) hd'
      have := hle x hx
      have := hm y hy
      omega
    · -- `3x ∣ u` is impossible
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      intro hd
      exact (hU z hz).not_three_dvd (dvd_trans (dvd_mul_right 3 x) hd)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hz
      have hxx : x ≠ x' := fun h => hyz (by rw [h])
      intro hd
      exact hsa hx hx' hxx (Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd)
  · rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => hinj h)]
    congr 1
    rw [← hsum, Finset.mul_sum]
    rfl

lemma rep_triple {m : ℕ} (hr : Rep m) : Rep (3 * m) := by
  simpa using rep_add ∅ (by simp) (by simp) (by simp) hr

lemma rep_add_one {t m : ℕ} (ht : IsTop t) (hm : m < t) (hr : Rep m) : Rep (t + 3 * m) := by
  have := rep_add {t} (by simpa using ht) (by simp) (by simpa using hm) hr
  simpa using this

lemma rep_add_two {t₁ t₂ m : ℕ} (h₁ : IsTop t₁) (h₂ : IsTop t₂) (h12 : ¬ t₁ ∣ t₂)
    (h21 : ¬ t₂ ∣ t₁) (hm₁ : m < t₁) (hm₂ : m < t₂) (hr : Rep m) :
    Rep (t₁ + t₂ + 3 * m) := by
  have hne : t₁ ≠ t₂ := fun h => h12 (h ▸ dvd_refl _)
  have hU : IsAntichain (· ∣ ·) (({t₁, t₂} : Finset ℕ) : Set ℕ) := by
    rw [Finset.coe_pair]
    exact IsAntichain.insert (by simp) (fun b hb _ => by simp at hb; subst hb; exact h21)
      (fun a ha _ => by simp at ha; subst ha; exact h12)
  have := rep_add {t₁, t₂} (by simp [h₁, h₂]) hU (by simp [hm₁, hm₂]) hr
  rwa [Finset.sum_pair hne] at this

/-! ### The finite table -/

/-- The numbers that the table does not claim (all `≤ 1727`). -/
def fails : List ℕ :=
  [2, 4, 6, 11, 13, 17, 18, 19, 20, 23, 26, 29, 31, 33, 37, 39, 43, 51, 53, 68, 78, 82, 86, 92,
    100, 103, 106, 109, 113, 117, 118, 127, 136, 142, 143, 148, 153, 158, 164, 166, 176, 179, 182,
    185, 194, 203, 212, 214, 218, 229, 234, 236, 242, 253, 268, 274, 278, 284, 286, 292, 304, 328,
    334, 339, 354, 421, 479, 503, 572, 596, 671, 724, 871, 925, 952, 979, 1051, 1069, 1226, 1349,
    1412, 1429, 1459, 1501, 1727]

/-- The numbers claimed to be representable. -/
def good (m : ℕ) : Bool := decide (1727 < m) || !(fails.contains m)

/-- Candidate top terms `5^b 7^c`, `b ≤ 6`, `c ≤ 5`. -/
def tops : List ℕ := (List.range 7).flatMap fun b => (List.range 6).map fun c => 5 ^ b * 7 ^ c

lemma isTop_of_mem_tops {t : ℕ} (ht : t ∈ tops) : IsTop t := by
  simp only [tops, List.mem_flatMap, List.mem_map, List.mem_range] at ht
  obtain ⟨b, -, c, -, rfl⟩ := ht
  exact ⟨b, c, rfl⟩

/-- One step of the reduction, checked by computation. -/
def ok (n : ℕ) : Bool :=
  !(good n) || n == 0 || (n % 3 == 0 && good (n / 3)) ||
  tops.any (fun t => decide (t ≤ n) && (n - t) % 3 == 0 && decide (n - t < 3 * t) &&
    good ((n - t) / 3)) ||
  tops.any (fun t₁ => tops.any (fun t₂ => t₁ % t₂ != 0 && t₂ % t₁ != 0 &&
    decide (t₁ + t₂ ≤ n) && (n - t₁ - t₂) % 3 == 0 && decide (n - t₁ - t₂ < 3 * t₁) &&
    decide (n - t₁ - t₂ < 3 * t₂) && good ((n - t₁ - t₂) / 3)))

lemma ok_sound {n : ℕ} (h : ok n = true) (hg : good n = true)
    (ih : ∀ m < n, good m = true → Rep m) : Rep n := by
  simp only [ok, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq, List.any_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ((((h | h) | ⟨h3, hg3⟩) | ⟨t, ht, ⟨⟨htn, hmod⟩, hlt⟩, hgm⟩) |
      ⟨t₁, ht₁, t₂, ht₂, ⟨⟨⟨⟨⟨⟨hd1, hd2⟩, hle⟩, hmod⟩, hlt1⟩, hlt2⟩, hgm⟩⟩)
  · simp [hg] at h
  · subst h; exact rep_zero
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact rep_zero
    have := rep_triple (ih (n / 3) (by omega) hg3)
    rwa [show 3 * (n / 3) = n by omega] at this
  · have hn : 0 < t := by obtain ⟨b, c, rfl⟩ := isTop_of_mem_tops ht; positivity
    have := rep_add_one (isTop_of_mem_tops ht) (m := (n - t) / 3) (by omega)
      (ih _ (by omega) hgm)
    rwa [show t + 3 * ((n - t) / 3) = n by omega] at this
  · have hn : 0 < t₁ := by obtain ⟨b, c, rfl⟩ := isTop_of_mem_tops ht₁; positivity
    have h12 : ¬ t₁ ∣ t₂ := fun h => hd2 (Nat.mod_eq_zero_of_dvd h)
    have h21 : ¬ t₂ ∣ t₁ := fun h => hd1 (Nat.mod_eq_zero_of_dvd h)
    have := rep_add_two (isTop_of_mem_tops ht₁) (isTop_of_mem_tops ht₂) h12 h21
      (m := (n - t₁ - t₂) / 3) (by omega) (by omega) (ih _ (by omega) hgm)
    rwa [show t₁ + t₂ + 3 * ((n - t₁ - t₂) / 3) = n by omega] at this

/-- The table, in chunks of `4840`. -/
def chunk (k : ℕ) : Bool := (List.range' (4840 * k) 4840).all ok

theorem chunk0 : chunk 0 = true := by decide +kernel
theorem chunk1 : chunk 1 = true := by decide +kernel
theorem chunk2 : chunk 2 = true := by decide +kernel
theorem chunk3 : chunk 3 = true := by decide +kernel
theorem chunk4 : chunk 4 = true := by decide +kernel
theorem chunk5 : chunk 5 = true := by decide +kernel
theorem chunk6 : chunk 6 = true := by decide +kernel
theorem chunk7 : chunk 7 = true := by decide +kernel
theorem chunk8 : chunk 8 = true := by decide +kernel
theorem chunk9 : chunk 9 = true := by decide +kernel

lemma ok_of_chunk {k n : ℕ} (hk : chunk k = true) (h1 : 4840 * k ≤ n)
    (h2 : n < 4840 * k + 4840) : ok n = true := by
  simp only [chunk, List.all_eq_true, List.mem_range'_1] at hk
  exact hk n ⟨h1, by omega⟩

lemma ok_of_lt {n : ℕ} (hn : n < 48400) : ok n = true := by
  have hk : n / 4840 < 10 := by omega
  have h1 : 4840 * (n / 4840) ≤ n := Nat.mul_div_le n 4840
  have h2 : n < 4840 * (n / 4840) + 4840 := by omega
  generalize n / 4840 = k at hk h1 h2
  interval_cases k
  · exact ok_of_chunk chunk0 h1 h2
  · exact ok_of_chunk chunk1 h1 h2
  · exact ok_of_chunk chunk2 h1 h2
  · exact ok_of_chunk chunk3 h1 h2
  · exact ok_of_chunk chunk4 h1 h2
  · exact ok_of_chunk chunk5 h1 h2
  · exact ok_of_chunk chunk6 h1 h2
  · exact ok_of_chunk chunk7 h1 h2
  · exact ok_of_chunk chunk8 h1 h2
  · exact ok_of_chunk chunk9 h1 h2

/-! ### Large `n` -/

/-- The chain `25·7^k, 49·7^k, 25·7^{k+1}, …` has consecutive ratios `49/25` and `25/7`. -/
lemma chain {x : ℕ} (hx : 25 ≤ x) :
    ∃ t : ℕ, x < t ∧ 7 * t ≤ 25 * x ∧ t % 3 = 1 ∧ ∃ k : ℕ, t = 7 ^ (k + 2) ∨ t = 25 * 7 ^ (k + 1) := by
  set k := Nat.log 7 (x / 25) with hkdef
  have hx0 : x / 25 ≠ 0 := by omega
  have hlo : 7 ^ k ≤ x / 25 := Nat.pow_log_le_self 7 hx0
  have hhi : x / 25 < 7 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h7 : 7 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have hlo' : 25 * 7 ^ k ≤ x := by omega
  have hhi' : x < 175 * 7 ^ k := by rw [pow_succ] at hhi; omega
  by_cases hc : x < 49 * 7 ^ k
  · refine ⟨49 * 7 ^ k, hc, by omega, by omega, k, Or.inl (by ring)⟩
  · refine ⟨175 * 7 ^ k, hhi', by omega, by omega, k, Or.inr (by ring)⟩

/-- For `n ≥ 48400` prime to `3`, one top term reduces `n` to some `m > 1727`. -/
lemma large_step {n : ℕ} (hn : 48400 ≤ n) (h3 : n % 3 ≠ 0) :
    ∃ t : ℕ, IsTop t ∧ t ≤ n ∧ (n - t) % 3 = 0 ∧ n - t < 3 * t ∧ 1727 < (n - t) / 3 := by
  -- `c = 1` if `n ≡ 1`, `c = 5` if `n ≡ 2 (mod 3)`
  obtain ⟨c, hc, hcmod, hctop⟩ : ∃ c : ℕ, (c = 1 ∨ c = 5) ∧ c % 3 = n % 3 ∧
      ∀ k : ℕ, IsTop (c * 7 ^ (k + 2)) ∧ IsTop (c * (25 * 7 ^ (k + 1))) := by
    rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with h | h
    · exact ⟨1, Or.inl rfl, by omega, fun k =>
        ⟨⟨0, k + 2, by ring⟩, ⟨2, k + 1, by ring⟩⟩⟩
    · exact ⟨5, Or.inr rfl, by omega, fun k =>
        ⟨⟨1, k + 2, by ring⟩, ⟨3, k + 1, by ring⟩⟩⟩
  have hc0 : 0 < c := by omega
  obtain ⟨t₀, hxt, h7t, ht3, k, hk⟩ := chain (x := n / (4 * c)) (by
    rcases hc with rfl | rfl <;> omega)
  refine ⟨c * t₀, ?_, ?_⟩
  · rcases hk with rfl | rfl
    · exact (hctop k).1
    · exact (hctop k).2
  · have hA : n < 4 * c * (n / (4 * c) + 1) := by
      have := Nat.lt_mul_div_succ n (show 0 < 4 * c by omega)
      linarith
    have hB : 4 * c * (n / (4 * c)) ≤ n := Nat.mul_div_le n (4 * c)
    have hmod : (c * t₀) % 3 = n % 3 := by
      rw [Nat.mul_mod, ht3, hcmod]; omega
    have h4 : n < 4 * (c * t₀) := by
      have : 4 * c * (n / (4 * c) + 1) ≤ 4 * c * t₀ := Nat.mul_le_mul_left _ hxt
      nlinarith
    have h28 : 28 * (c * t₀) ≤ 25 * n := by
      have : 4 * c * (7 * t₀) ≤ 4 * c * (25 * (n / (4 * c))) := Nat.mul_le_mul_left _ h7t
      nlinarith
    refine ⟨by omega, by omega, by omega, by omega⟩

/-! ### Assembly -/

theorem rep_of_good : ∀ n : ℕ, good n = true → Rep n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hg
    by_cases hn : n < 48400
    · exact ok_sound (ok_of_lt hn) hg ih
    · have hgood : ∀ m, 1727 < m → good m = true := fun m hm => by simp [good, hm]
      by_cases h3 : n % 3 = 0
      · have := rep_triple (ih (n / 3) (by omega) (hgood _ (by omega)))
        rwa [show 3 * (n / 3) = n by omega] at this
      · obtain ⟨t, ht, htn, hmod, hlt, hbig⟩ := large_step (by omega) h3
        have := rep_add_one ht (m := (n - t) / 3) (by omega)
          (ih _ (by omega) (hgood _ hbig))
        rwa [show t + 3 * ((n - t) / 3) = n by omega] at this

/-- Every `n ≥ 1728` is a sum of distinct numbers `3^a 5^b 7^c`, none dividing another. -/
theorem rep_of_ge {n : ℕ} (hn : 1728 ≤ n) : Rep n :=
  rep_of_good n (by simp [good, show 1727 < n by omega])

end Erdos123DCompleteFC

namespace Erdos123

/--
Erdős and Lewin [ErLe96] proved this conjecture when $a = 3$, $b = 5$, and $c = 7$.
-/
theorem erdos_123.variants.erdos_lewin_3_5_7 :
    IsDComplete (↑(powers 3) * ↑(powers 5) * ↑(powers 7)) :=
  Filter.eventually_atTop.2 ⟨1728, fun _ hn => Erdos123DCompleteFC.rep_of_ge hn⟩

end Erdos123
