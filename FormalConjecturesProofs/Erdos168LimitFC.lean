module

public import Mathlib

/-!
# Erdős Problem 168: the limit of `F(N)/N` exists

Reference: [erdosproblems.com/168](https://www.erdosproblems.com/168), and
R. L. Graham, J. Spencer, H. S. Witsenhausen, *On extremal density theorems for linear forms*,
in Number Theory and Algebra (1977), 103–109.

The definitions `NonTernary`, `IntervalNonTernarySets`, `F`, the lemma
`mem_IntervalNonTernarySets_iff` and the statement of `erdos_168.variants.limit_exists` are copied
verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/168.lean` (the `@[category …]` attributes, which live in
`FormalConjecturesUtil`, are dropped).

## Proof outline

Every `n ≥ 1` is uniquely `m * 2^a * 3^b` with `gcd(6, m) = 1`, and a triple `n, 2n, 3n` stays
inside one class `m`. In the coordinates `(a, b)` the triple is the "L-shape"
`(a, b), (a+1, b), (a, b+1)`, so
`F N = ∑_{m ≤ N, (m,6)=1} G (N / m)`, where `G k` is the largest L-free subset of
`T k = {(a, b) : 2^a 3^b ≤ k}` (`F_eq_sum`).
Writing `G k = ∑_{1 ≤ j ≤ k} δ j` and swapping sums gives
`F N = ∑_{1 ≤ j ≤ N} δ j * c (N / j)` with `c y = #{m ≤ y : (m,6)=1} = y/3 + O(1)`.
Since `0 ≤ δ j ≤ #(T j \ T (j-1))` and `∑_j #(T j \ T (j-1)) / j = ∑_{a,b} 2^{-a} 3^{-b} < ∞`,
dominated convergence (Tannery) gives `F N / N → ∑_j δ j / (3 j)`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Topology

namespace Erdos168

/-- Say a finite set of natural numbers is *non ternary* if it contains no
3-term arithmetic progression of the form `n, 2n, 3n`. -/
def NonTernary (S : Finset ℕ) : Prop := ∀ n : ℕ, n ∉ S ∨ 2*n ∉ S ∨ 3*n ∉ S

/--`IntervalNonTernarySets N` is the (fin)set of non ternary subsets of `{1,...,N}`.
The advantage of defining it as below is that some proofs (e.g. that of `F 3 = 2`) become `rfl`. -/
def IntervalNonTernarySets (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powerset.filter
    fun S => ∀ n ∈ Finset.Icc 1 (N / 3 : ℕ), n ∉ S ∨ 2*n ∉ S ∨ 3*n ∉ S

/--`F N` is the size of the largest non ternary subset of `{1,...,N}`. -/
abbrev F (N : ℕ) : ℕ := (IntervalNonTernarySets N).sup Finset.card

/--
Sanity check: elements of `IntervalNonTernarySets N` are precisely non ternary subsets of
`{1,...,N}`
-/
lemma mem_IntervalNonTernarySets_iff (N : ℕ) (S : Finset ℕ) :
    S ∈ IntervalNonTernarySets N ↔ NonTernary S ∧ S ⊆ Finset.Icc 1 N := by
  refine ⟨fun h => ?_, fun h => by simpa [h, IntervalNonTernarySets] using fun _ _ _ => h.1 _⟩
  simp_all [NonTernary, IntervalNonTernarySets, S.subset_iff, Nat.le_div_iff_mul_le, mul_comm,
      or_iff_not_imp_left]
  exact fun n hn₁ hn₂ hn₃ => h.2 n (h.1 hn₁).1 (h.1 hn₃).2 hn₁ hn₂ hn₃

namespace LimitProof

open Finset

/-! ### The exponent grid -/

/-- Exponent pairs `(a, b)` with `2^a * 3^b ≤ k`. -/
def T (k : ℕ) : Finset (ℕ × ℕ) :=
  (range (k + 1) ×ˢ range (k + 1)).filter (fun p => 2 ^ p.1 * 3 ^ p.2 ≤ k)

lemma mem_T {k : ℕ} {p : ℕ × ℕ} : p ∈ T k ↔ 2 ^ p.1 * 3 ^ p.2 ≤ k := by
  constructor
  · intro h
    exact (mem_filter.1 h).2
  · intro h
    have h2 : 2 ^ p.1 ≤ k :=
      le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h
    have h3 : 3 ^ p.2 ≤ k :=
      le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h
    have l2 : p.1 < 2 ^ p.1 := Nat.lt_two_pow_self
    have l3 : p.2 < 3 ^ p.2 := Nat.lt_pow_self (by norm_num)
    refine mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, h⟩ <;> simp only [mem_range] <;> omega

lemma T_mono {k k' : ℕ} (h : k ≤ k') : T k ⊆ T k' := fun _ hp =>
  mem_T.2 (le_trans (mem_T.1 hp) h)

lemma T_zero : T 0 = ∅ := by
  ext p
  simp only [mem_T, Finset.notMem_empty, iff_false, not_le]
  positivity

/-- No L-shape `(a,b), (a+1,b), (a,b+1)`. -/
def LFree (X : Finset (ℕ × ℕ)) : Prop :=
  ∀ a b : ℕ, (a, b) ∉ X ∨ (a + 1, b) ∉ X ∨ (a, b + 1) ∉ X

lemma LFree.mono {X Y : Finset (ℕ × ℕ)} (hXY : Y ⊆ X) (hX : LFree X) : LFree Y := by
  intro a b
  rcases hX a b with h | h | h
  · exact Or.inl fun hy => h (hXY hy)
  · exact Or.inr (Or.inl fun hy => h (hXY hy))
  · exact Or.inr (Or.inr fun hy => h (hXY hy))

/-- Admissible sets for `G k`. -/
noncomputable def feas (k : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical exact (T k).powerset.filter LFree

lemma mem_feas {k : ℕ} {X : Finset (ℕ × ℕ)} : X ∈ feas k ↔ X ⊆ T k ∧ LFree X := by
  classical
  unfold feas
  rw [mem_filter, mem_powerset]

/-- Largest L-free subset of `T k`. -/
noncomputable def G (k : ℕ) : ℕ := (feas k).sup card

lemma le_G {k : ℕ} {X : Finset (ℕ × ℕ)} (h1 : X ⊆ T k) (h2 : LFree X) : X.card ≤ G k :=
  le_sup (f := card) (mem_feas.2 ⟨h1, h2⟩)

lemma exists_G (k : ℕ) : ∃ X : Finset (ℕ × ℕ), X ⊆ T k ∧ LFree X ∧ X.card = G k := by
  have hne : (feas k).Nonempty :=
    ⟨∅, mem_feas.2 ⟨empty_subset _, fun a b => Or.inl (Finset.notMem_empty _)⟩⟩
  obtain ⟨X, hX, h⟩ := Finset.exists_mem_eq_sup (feas k) hne card
  exact ⟨X, (mem_feas.1 hX).1, (mem_feas.1 hX).2, h.symm⟩

lemma G_mono {k k' : ℕ} (h : k ≤ k') : G k ≤ G k' := by
  obtain ⟨X, h1, h2, h3⟩ := exists_G k
  rw [← h3]
  exact le_G (h1.trans (T_mono h)) h2

lemma G_zero : G 0 = 0 := by
  obtain ⟨X, h1, _, h3⟩ := exists_G 0
  rw [T_zero, subset_empty] at h1
  rw [← h3, h1, card_empty]

lemma G_le_pred (k : ℕ) : G k ≤ G (k - 1) + (T k \ T (k - 1)).card := by
  classical
  obtain ⟨X, h1, h2, h3⟩ := exists_G k
  rw [← h3]
  have hsub : X ⊆ X.filter (· ∈ T (k - 1)) ∪ (T k \ T (k - 1)) := by
    intro p hp
    by_cases hq : p ∈ T (k - 1)
    · exact mem_union_left _ (mem_filter.2 ⟨hp, hq⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨h1 hp, hq⟩)
  have hY : (X.filter (· ∈ T (k - 1))).card ≤ G (k - 1) :=
    le_G (fun p hp => (mem_filter.1 hp).2) (h2.mono (filter_subset _ _))
  calc X.card ≤ (X.filter (· ∈ T (k - 1)) ∪ (T k \ T (k - 1))).card := card_le_card hsub
    _ ≤ (X.filter (· ∈ T (k - 1))).card + (T k \ T (k - 1)).card := card_union_le _ _
    _ ≤ _ := by omega

/-! ### Unique factorisation `n = m * 2^a * 3^b` -/

lemma coprime_six_ne_zero {m : ℕ} (hm : Nat.Coprime 6 m) : m ≠ 0 := by
  rintro rfl
  simp at hm

lemma not_two_dvd {m : ℕ} (hm : Nat.Coprime 6 m) : ¬ 2 ∣ m := by
  intro h
  have : 2 ∣ Nat.gcd 6 m := Nat.dvd_gcd (by norm_num) h
  rw [hm] at this
  norm_num at this

lemma not_three_dvd {m : ℕ} (hm : Nat.Coprime 6 m) : ¬ 3 ∣ m := by
  intro h
  have : 3 ∣ Nat.gcd 6 m := Nat.dvd_gcd (by norm_num) h
  rw [hm] at this
  norm_num at this

lemma fact_two {m a b : ℕ} (hm : Nat.Coprime 6 m) : (m * 2 ^ a * 3 ^ b).factorization 2 = a := by
  have hm0 := coprime_six_ne_zero hm
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul hm0 (by positivity)]
  simp [Nat.factorization_eq_zero_of_not_dvd (not_two_dvd hm), Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]

lemma fact_three {m a b : ℕ} (hm : Nat.Coprime 6 m) :
    (m * 2 ^ a * 3 ^ b).factorization 3 = b := by
  have hm0 := coprime_six_ne_zero hm
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul hm0 (by positivity)]
  simp [Nat.factorization_eq_zero_of_not_dvd (not_three_dvd hm), Nat.prime_three, Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by norm_num)]

lemma phi_inj {m m' a a' b b' : ℕ} (hm : Nat.Coprime 6 m) (hm' : Nat.Coprime 6 m')
    (h : m * 2 ^ a * 3 ^ b = m' * 2 ^ a' * 3 ^ b') : m = m' ∧ a = a' ∧ b = b' := by
  have ha : a = a' := by
    have := congrArg (fun n => n.factorization 2) h
    simpa only [fact_two hm, fact_two hm'] using this
  have hb : b = b' := by
    have := congrArg (fun n => n.factorization 3) h
    simpa only [fact_three hm, fact_three hm'] using this
  subst ha hb
  refine ⟨?_, rfl, rfl⟩
  have h1 : 0 < 2 ^ a * 3 ^ b := by positivity
  have : m * (2 ^ a * 3 ^ b) = m' * (2 ^ a * 3 ^ b) := by rw [← mul_assoc, ← mul_assoc]; exact h
  exact Nat.eq_of_mul_eq_mul_right h1 this

lemma decomp {n : ℕ} (hn : n ≠ 0) : ∃ m a b : ℕ, Nat.Coprime 6 m ∧ n = m * 2 ^ a * 3 ^ b := by
  obtain ⟨a, n1, h2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by norm_num)
  have hn1 : n1 ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨b, m, h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn1 3 (by norm_num)
  have h2' : ¬ 2 ∣ m := fun h => h2 (Dvd.dvd.mul_left h _)
  have c2 : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2'
  have c3 : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  exact ⟨m, a, b, by simpa using (Nat.coprime_mul_iff_left (m := 2) (n := 3)).2 ⟨c2, c3⟩, by ring⟩

/-! ### `F N = ∑_{m ≤ N, (m,6)=1} G (N / m)` -/

/-- Integers in `[0, N]` coprime to `6`. -/
def M (N : ℕ) : Finset ℕ := (range (N + 1)).filter (Nat.Coprime 6)

lemma mem_M {N m : ℕ} : m ∈ M N ↔ m ≤ N ∧ Nat.Coprime 6 m := by
  simp [M]

/-- The map `(m, a, b) ↦ m * 2^a * 3^b`. -/
def phi (x : Σ _ : ℕ, ℕ × ℕ) : ℕ := x.1 * 2 ^ x.2.1 * 3 ^ x.2.2

lemma mul_two_phi (m a b : ℕ) : 2 * (m * 2 ^ a * 3 ^ b) = m * 2 ^ (a + 1) * 3 ^ b := by ring

lemma mul_three_phi (m a b : ℕ) : 3 * (m * 2 ^ a * 3 ^ b) = m * 2 ^ a * 3 ^ (b + 1) := by ring

lemma F_le_sum (N : ℕ) : F N ≤ ∑ m ∈ M N, G (N / m) := by
  classical
  refine Finset.sup_le fun S hS => ?_
  rw [mem_IntervalNonTernarySets_iff] at hS
  obtain ⟨hNT, hSub⟩ := hS
  set X : ℕ → Finset (ℕ × ℕ) :=
    fun m => (T (N / m)).filter (fun p => m * 2 ^ p.1 * 3 ^ p.2 ∈ S) with hXdef
  have hcard : ((M N).sigma X).card = S.card := by
    refine Finset.card_bij (fun x _ => phi x) ?_ ?_ ?_
    · rintro ⟨m, a, b⟩ hx
      rw [mem_sigma] at hx
      exact (mem_filter.1 hx.2).2
    · rintro ⟨m, a, b⟩ hx ⟨m', a', b'⟩ hx' h
      rw [mem_sigma, mem_M] at hx hx'
      obtain ⟨rfl, rfl, rfl⟩ := phi_inj hx.1.2 hx'.1.2 h
      rfl
    · intro n hn
      have hn1 := mem_Icc.1 (hSub hn)
      obtain ⟨m, a, b, hm, rfl⟩ := decomp (show n ≠ 0 by omega)
      have hm0 := coprime_six_ne_zero hm
      have hmle : m ≤ N := by
        refine le_trans ?_ hn1.2
        calc m = m * 1 * 1 := by ring
          _ ≤ m * 2 ^ a * 3 ^ b := by gcongr <;> exact Nat.one_le_pow _ _ (by norm_num)
      refine ⟨⟨m, a, b⟩, ?_, rfl⟩
      rw [mem_sigma, mem_M]
      refine ⟨⟨hmle, hm⟩, mem_filter.2 ⟨mem_T.2 ?_, hn⟩⟩
      rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm0)]
      calc 2 ^ a * 3 ^ b * m = m * 2 ^ a * 3 ^ b := by ring
        _ ≤ N := hn1.2
  rw [← hcard, card_sigma]
  refine sum_le_sum fun m hm => le_G (filter_subset _ _) ?_
  intro a b
  by_contra hcon
  simp only [not_or, not_not, hXdef, mem_filter] at hcon
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ := hcon
  rcases hNT (m * 2 ^ a * 3 ^ b) with h | h | h
  · exact h h1
  · exact h (by rw [mul_two_phi]; exact h2)
  · exact h (by rw [mul_three_phi]; exact h3)

lemma sum_le_F (N : ℕ) : ∑ m ∈ M N, G (N / m) ≤ F N := by
  classical
  choose X hXT hXL hXc using fun m => exists_G (N / m)
  set sig := (M N).sigma X with hsig
  have hinj : Set.InjOn phi (sig : Set (Σ _ : ℕ, ℕ × ℕ)) := by
    rintro ⟨m, a, b⟩ hx ⟨m', a', b'⟩ hx' h
    simp only [hsig, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_M] at hx hx'
    obtain ⟨rfl, rfl, rfl⟩ := phi_inj hx.1.2 hx'.1.2 h
    rfl
  have hcard : (sig.image phi).card = ∑ m ∈ M N, G (N / m) := by
    rw [card_image_of_injOn hinj, hsig, card_sigma]
    exact sum_congr rfl fun m _ => hXc m
  rw [← hcard]
  refine le_sup (f := card) ?_
  rw [mem_IntervalNonTernarySets_iff]
  constructor
  · intro n
    by_contra hcon
    simp only [not_or, not_not, mem_image] at hcon
    obtain ⟨⟨⟨m, a, b⟩, hx, hn⟩, ⟨⟨m₂, a₂, b₂⟩, hx₂, hn₂⟩, ⟨⟨m₃, a₃, b₃⟩, hx₃, hn₃⟩⟩ := hcon
    simp only [hsig, mem_sigma, mem_M, phi] at hx hx₂ hx₃ hn hn₂ hn₃
    subst hn
    rw [mul_two_phi] at hn₂
    rw [mul_three_phi] at hn₃
    obtain ⟨e1, e2, e3⟩ := phi_inj hx.1.2 hx₂.1.2 hn₂.symm
    obtain ⟨e4, e5, e6⟩ := phi_inj hx.1.2 hx₃.1.2 hn₃.symm
    subst e1 e2 e3 e4 e5 e6
    rcases hXL m a b with h | h | h
    · exact h hx.2
    · exact h hx₂.2
    · exact h hx₃.2
  · intro n hn
    simp only [mem_image, hsig, mem_sigma, mem_M] at hn
    obtain ⟨⟨m, a, b⟩, ⟨⟨_, hm⟩, hab⟩, rfl⟩ := hn
    have hm0 := coprime_six_ne_zero hm
    have hT := mem_T.1 (hXT m hab)
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm0)] at hT
    rw [mem_Icc]
    simp only [phi]
    constructor
    · have : 0 < m * 2 ^ a * 3 ^ b := by positivity
      omega
    · calc m * 2 ^ a * 3 ^ b = 2 ^ a * 3 ^ b * m := by ring
        _ ≤ N := hT

lemma F_eq_sum (N : ℕ) : F N = ∑ m ∈ M N, G (N / m) :=
  le_antisymm (F_le_sum N) (sum_le_F N)

/-! ### Telescoping and swapping the sums -/

/-- Increment of `G`. -/
noncomputable def δ (j : ℕ) : ℝ := (G j : ℝ) - G (j - 1)

lemma δ_zero : δ 0 = 0 := by simp [δ]

lemma δ_nonneg (j : ℕ) : 0 ≤ δ j := by
  have := G_mono (Nat.sub_le j 1)
  unfold δ
  have : ((G (j - 1) : ℕ) : ℝ) ≤ G j := by exact_mod_cast this
  linarith

lemma δ_le (j : ℕ) : δ j ≤ (T j \ T (j - 1)).card := by
  have := G_le_pred j
  unfold δ
  have : ((G j : ℕ) : ℝ) ≤ (G (j - 1) : ℕ) + ((T j \ T (j - 1)).card : ℕ) := by exact_mod_cast this
  linarith

lemma G_eq_sum (k : ℕ) : (G k : ℝ) = ∑ j ∈ Icc 1 k, δ j := by
  induction k with
  | zero => simp [G_zero]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ← ih]
    simp [δ]

/-- `c k = #{m ≤ k : (m, 6) = 1}`. -/
def c (k : ℕ) : ℕ := (M k).card

lemma c_zero : c 0 = 0 := by decide

lemma c_le (k : ℕ) : c k ≤ k := by
  have : M k ⊆ (range (k + 1)).erase 0 := by
    intro m hm
    rw [mem_M] at hm
    exact mem_erase.2 ⟨coprime_six_ne_zero hm.2, mem_range.2 (by omega)⟩
  have := card_le_card this
  rw [card_erase_of_mem (mem_range.2 (by omega)), card_range] at this
  exact this

lemma c_mono {k k' : ℕ} (h : k ≤ k') : c k ≤ c k' := by
  apply card_le_card
  intro m hm
  rw [mem_M] at hm ⊢
  exact ⟨hm.1.trans h, hm.2⟩

lemma c_add_six (k : ℕ) : c (k + 6) = c k + 2 := by
  have hsplit : M (k + 6) = M k ∪ (Ico (k + 1) (k + 1 + 6)).filter (Nat.Coprime 6) := by
    ext m
    simp only [mem_M, mem_union, mem_filter, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : m ≤ k
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h1'⟩, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h2⟩
  have hdisj : Disjoint (M k) ((Ico (k + 1) (k + 1 + 6)).filter (Nat.Coprime 6)) := by
    rw [disjoint_left]
    intro m hm hm'
    rw [mem_M] at hm
    rw [mem_filter, mem_Ico] at hm'
    omega
  have htot : ((Ico (k + 1) (k + 1 + 6)).filter (Nat.Coprime 6)).card = 2 := by
    rw [Nat.filter_coprime_Ico_eq_totient]
    decide
  unfold c
  rw [hsplit, card_union_of_disjoint hdisj, htot]

lemma c_bounds (k : ℕ) : 3 * c k ≤ k + 6 ∧ k ≤ 3 * c k + 6 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 6
    · have h5 : c k ≤ 2 := le_trans (c_mono (show k ≤ 5 by omega)) (by decide)
      omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 6 := ⟨k - 6, by omega⟩
      have := ih k' (by omega)
      rw [c_add_six]
      omega

lemma swap (N : ℕ) :
    ∑ m ∈ M N, ∑ j ∈ Icc 1 (N / m), δ j = ∑ j ∈ Icc 1 N, δ j * c (N / j) := by
  rw [Finset.sum_comm' (t' := Icc 1 N) (s' := fun j => (M N).filter (· ≤ N / j))]
  · refine sum_congr rfl fun j hj => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    unfold c
    congr 1
    ext m
    rw [mem_filter, mem_M, mem_M]
    have : N / j ≤ N := Nat.div_le_self N j
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans this, h2⟩, h1⟩
  · intro m j
    rw [mem_M, mem_filter, mem_M, mem_Icc, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hm0 := coprime_six_ne_zero h2
      have hj : j ≤ N := h4.trans (Nat.div_le_self N m)
      refine ⟨⟨⟨h1, h2⟩, ?_⟩, h3, hj⟩
      rw [Nat.le_div_iff_mul_le (by omega)] at h4 ⊢
      rw [mul_comm]; exact h4
    · rintro ⟨⟨⟨h1, h2⟩, h5⟩, h3, h4⟩
      have hm0 := coprime_six_ne_zero h2
      refine ⟨⟨h1, h2⟩, h3, ?_⟩
      rw [Nat.le_div_iff_mul_le (by omega)] at h5 ⊢
      rw [mul_comm]; exact h5

lemma F_eq_sum_delta (N : ℕ) : (F N : ℝ) = ∑ j ∈ Icc 1 N, δ j * c (N / j) := by
  rw [F_eq_sum, Nat.cast_sum, ← swap]
  exact sum_congr rfl fun m _ => G_eq_sum _

/-! ### Summable majorant -/

/-- Weight of a grid point. -/
noncomputable def w (p : ℕ × ℕ) : ℝ := 1 / ((2 : ℝ) ^ p.1 * 3 ^ p.2)

/-- The dominating sequence. -/
noncomputable def bound (j : ℕ) : ℝ := ((T j \ T (j - 1)).card : ℝ) / j

lemma bound_eq (j : ℕ) : bound j = ∑ p ∈ T j \ T (j - 1), w p := by
  unfold bound
  rw [div_eq_mul_one_div, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_sdiff, mem_T, mem_T, not_le] at hp
  have : 2 ^ p.1 * 3 ^ p.2 = j := by omega
  unfold w
  rw [← this]
  push_cast
  rfl

lemma w_nonneg (p : ℕ × ℕ) : 0 ≤ w p := by unfold w; positivity

lemma bound_nonneg (j : ℕ) : 0 ≤ bound j := by unfold bound; positivity

lemma sum_bound (n : ℕ) : ∑ j ∈ range (n + 1), bound j = ∑ p ∈ T n, w p := by
  induction n with
  | zero => simp [bound_eq, T_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, bound_eq, Nat.add_sub_cancel, ← sum_union disjoint_sdiff,
      union_sdiff_of_subset (T_mono (Nat.le_succ n))]

lemma sum_w_le (n : ℕ) : ∑ p ∈ T n, w p ≤ 4 := by
  have hsub : T n ⊆ range (n + 1) ×ˢ range (n + 1) := filter_subset _ _
  calc ∑ p ∈ T n, w p ≤ ∑ p ∈ range (n + 1) ×ˢ range (n + 1), w p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => w_nonneg p
    _ ≤ ∑ p ∈ range (n + 1) ×ˢ range (n + 1), ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) := by
        refine sum_le_sum fun p _ => ?_
        unfold w
        rw [one_div, mul_inv, ← inv_pow, ← inv_pow, one_div]
        gcongr
        norm_num
    _ = (∑ a ∈ range (n + 1), (1 / 2 : ℝ) ^ a) * ∑ b ∈ range (n + 1), (1 / 2 : ℝ) ^ b := by
        rw [sum_mul_sum, sum_product]
    _ ≤ 2 * 2 := mul_le_mul (sum_geometric_two_le _) (sum_geometric_two_le _)
        (sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ = 4 := by norm_num

lemma summable_bound : Summable bound := by
  refine summable_of_sum_range_le bound_nonneg (c := 4) fun n => ?_
  cases n with
  | zero => simp
  | succ n => rw [sum_bound]; exact sum_w_le n

/-! ### Pointwise limit -/

lemma tendsto_c_div (j : ℕ) :
    Filter.Tendsto (fun N : ℕ => (c (N / j) : ℝ) / N) Filter.atTop (𝓝 (1 / (3 * j))) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [c_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat 3)
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  set K := N / j
  set r := N % j
  have hNr : (N : ℝ) = j * K + r := by exact_mod_cast (Nat.div_add_mod N j).symm
  have hr : (r : ℝ) < j := by exact_mod_cast Nat.mod_lt N hj
  have hr0 : (0 : ℝ) ≤ r := by positivity
  obtain ⟨hb1, hb2⟩ := c_bounds K
  have hb1' : (3 : ℝ) * c K ≤ K + 6 := by exact_mod_cast hb1
  have hb2' : (K : ℝ) ≤ 3 * c K + 6 := by exact_mod_cast hb2
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hkey : |(c K : ℝ) * (3 * j) - N| ≤ 9 * j := by
    rw [abs_le]
    constructor <;> nlinarith
  have heq : (c K : ℝ) / N - 1 / (3 * j) = ((c K : ℝ) * (3 * j) - N) / (3 * j * N) := by
    field_simp
  have hpos : (0 : ℝ) < 3 * j * N := by positivity
  rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hkey (show (0 : ℝ) ≤ N by positivity)]

/-! ### Main theorem -/

lemma F_div_eq_tsum (N : ℕ) :
    (F N / N : ℝ) = ∑' j, δ j * ((c (N / j) : ℝ) / N) := by
  rw [tsum_eq_sum (s := Icc 1 N)]
  · rw [F_eq_sum_delta, sum_div]
    exact sum_congr rfl fun j _ => by ring
  · intro j hj
    rw [mem_Icc, not_and_or] at hj
    rcases hj with hj | hj
    · rw [show j = 0 by omega, δ_zero, zero_mul]
    · rw [Nat.div_eq_of_lt (by omega), c_zero]
      simp

end LimitProof

open LimitProof in
/-- The limit $F(N)/N$ as $N \to \infty$ exists. (proved by Graham, Spencer, and Witsenhausen) -/
theorem erdos_168.variants.limit_exists :
    ∃ x, Filter.Tendsto (fun N => (F N / N : ℝ)) Filter.atTop (𝓝 x) := by
  refine ⟨∑' j, δ j * (1 / (3 * j)), ?_⟩
  simp_rw [F_div_eq_tsum]
  refine tendsto_tsum_of_dominated_convergence summable_bound
    (fun j => (tendsto_c_div j).const_mul (δ j)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN j
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (δ_nonneg j) (by positivity))]
  unfold bound
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [δ_zero]
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hc : (c (N / j) : ℝ) / N ≤ 1 / j := by
    rw [div_le_div_iff₀ hNR hjR]
    have h1 : ((N / j : ℕ) : ℝ) ≤ (N : ℝ) / j := Nat.cast_div_le
    have h2 : (c (N / j) : ℝ) ≤ ((N / j : ℕ) : ℝ) := by exact_mod_cast c_le _
    rw [le_div_iff₀ hjR] at h1
    nlinarith
  calc δ j * ((c (N / j) : ℝ) / N) ≤ ((T j \ T (j - 1)).card : ℝ) * (1 / j) :=
        mul_le_mul (δ_le j) hc (by positivity) (by positivity)
    _ = _ := by ring

end Erdos168
