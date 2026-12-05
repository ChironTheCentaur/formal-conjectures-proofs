module

public import Mathlib

/-!
# Erdős Problem 351: `n + 1/n` and `n² + 1/n` have strongly complete images

We prove `Erdos351.erdos_351.variants.X` and `Erdos351.erdos_351.variants.X_sq` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/351.lean` @ `5df6107b116f`):
for `P = X` and `P = X²`, every finite set `B` and every sufficiently large integer `m`, `m` is a
sum of distinct elements of `{P(n) + 1/n} \ B`. The definitions `imageSet`, `IsStronglyComplete`,
`HasCompleteImage` and both statements are copied verbatim from upstream @ `5df6107b116f`.

The general `erdos_351` has a Lean proof (plby/lean-proofs, via Shashi456/erdos-formalizations
P283, ~11k lines, no license we could find); it was not used. The argument here is our own and
elementary, and it works uniformly for `P(n) = n^d` (`complete_of`); only the base covering and a
few numeric side conditions are checked separately for `d = 1, 2`.

It suffices to find, for each large `m`, a finite set `S` of naturals `> N` with
`∑_{n∈S} 1/n = 1` and `∑_{n∈S} n^d = m - 1` (then `∑ (n^d + 1/n) = m`).

* **Seeds.** `U` = the 50 integers in `[13, 169)` prime to `6` and to `29`; level `k` is `13^k U`,
  and `Y K` is the union of levels `< K`. A kernel-checked bitset (`bs`, `decide +kernel`, numbers
  below Lean's numeral cap) shows that the subset sums of `{u^d : u ∈ U}` contain `[a, σ_d - a]`
  (`a = 52` for `d = 1`, `a = 123222` for `d = 2`); a Brown-type chain argument (`cover_list`)
  extends this to `[a, S_K - a]` for every `K ≥ 1` (`cover_all`).
* **Families.** For a gadget `C` with `∑_{c∈C} 1/c = 1`, the family `Fam s C K E` takes `s·y` for
  `y ∈ Y K \ E`, `s·c·y` for `c ∈ C, y ∈ E`, and a top layer `12 s y` for `y` in level `K - 1`.
  Its reciprocal sum is `(13/12) μ / s` for every `K, E` (`Fam_recip`), and its `d`-th power sum is
  `s^d (A_K + δ_C ∑_{y∈E} y^d)` (`Fam_pow`). Distinct pairs give distinct products because
  the multipliers `1, 12, C` lie in pairwise disjoint classes `c·(ℤ/72)^×` (`sep`).
* **Two families + a fixed part.** `C1 = {2,3,6}` at scale `s1`, `C2 = {2,3,9,20,180}` at scale
  `29 s2`, and a fixed Egyptian-fraction block (`egyptian`) of multiples of `29²` that brings the
  reciprocal sum to `1`; the three parts are separated by their `29`-adic valuation. Since
  `s1^d δ1` and `(29 s2)^d δ2` are coprime, a Frobenius step (`frob`) reaches every integer in a
  window of length about `(29 s2)^d δ2 S_K`, and `δ2 > (1 + 12^d)(13^d - 1)` makes consecutive
  windows overlap (`core`).
-/

@[expose] public section

open Polynomial

namespace Erdos351

/-- The set of rational numbers of the form `P(n) + 1 / n` where `n` is a natural number
and `P` is a polynomial with rational coefficients.

Note: We include `P 0` in there (since `1 / 0 = 0`), but this doesn't change the validity of the
conjecture -/
def imageSet {α : Type*} [Semifield α] (P : α[X]) : Set α :=
  Set.range (fun (n : ℕ) ↦ P.eval ↑n + 1 / n)

/-- The predicate that a set `A` is strongly complete, i.e. that for every finite set `B`, every sufficiently
large integer is a sum of elements of the set `A \ B`. -/
def IsStronglyComplete {α : Type*} [Semiring α] (A : Set α) : Prop :=
  ∀ B : Finset α,
    ∀ᶠ (m : ℕ) in Filter.atTop,
      ↑m ∈ { ∑ n ∈ X, n | (X : Finset α) (_ : ↑X ⊆ A \ B) }

/-- The predicate that the rational polynomial `P` has a complete image. -/
def HasCompleteImage (P : ℚ[X]) : Prop := IsStronglyComplete (imageSet P)

end Erdos351

namespace Erdos351GrahamCompleteFC

open Erdos351


/-- Greedy step: a rational `p/q < 1/M` is a sum of distinct unit fractions with denominators `> M`. -/
lemma greedy (p : ℕ) : ∀ q M : ℕ, 0 < q → 1 ≤ M → (p : ℚ) / q < 1 / M →
    ∃ D : Finset ℕ, (∀ d ∈ D, M < d) ∧ ∑ d ∈ D, (1 : ℚ) / d = p / q := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro q M hq hM hlt
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨∅, by simp, by simp⟩
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hMQ : (1 : ℚ) ≤ M := by exact_mod_cast hM
  -- p * M < q
  have hpM : p * M < q := by
    have : (p : ℚ) * M < q := by
      rw [div_lt_div_iff₀ hqQ (by linarith)] at hlt; linarith
    exact_mod_cast this
  set x := (q + p - 1) / p with hx
  have hx1 : q ≤ p * x := by
    have := Nat.lt_mul_div_succ (q + p - 1) hp
    rw [← hx] at this
    have : q + p - 1 < p * (x + 1) := by simpa [mul_comm] using this
    rw [mul_add, mul_one] at this
    omega
  have hx2 : p * x < q + p := by
    have := Nat.div_mul_le_self (q + p - 1) p
    rw [← hx] at this
    have h3 : x * p ≤ q + p - 1 := this
    have : p * x ≤ q + p - 1 := by linarith [mul_comm x p]
    omega
  have hMx : M < x := by
    by_contra h
    push Not at h
    have : p * x ≤ p * M := Nat.mul_le_mul_left p h
    omega
  have hxpos : 0 < x := by omega
  -- remainder
  have hpq : p < q := by nlinarith
  obtain ⟨D', hD'1, hD'2⟩ := ih (p * x - q) (by omega) (q * x) x (by positivity) (by omega) (by
    have hxQ : (0 : ℚ) < x := by exact_mod_cast hxpos
    rw [div_lt_div_iff₀ (by positivity) hxQ]
    have : ((p * x - q : ℕ) : ℚ) = p * x - q := by rw [Nat.cast_sub hx1]; push_cast; ring
    rw [this]; push_cast
    have : (p : ℚ) * x < 2 * q := by
      have : p * x < 2 * q := by omega
      exact_mod_cast this
    nlinarith)
  refine ⟨insert x D', ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact hMx
    · exact lt_trans hMx (hD'1 d hd)
  · have hxD : x ∉ D' := fun h => lt_irrefl _ (hD'1 x h)
    rw [Finset.sum_insert hxD, hD'2]
    have hxQ : (0 : ℚ) < x := by exact_mod_cast hxpos
    have : ((p * x - q : ℕ) : ℚ) = p * x - q := by rw [Nat.cast_sub hx1]; push_cast; ring
    rw [this]; push_cast
    field_simp
    ring

/-- Every nonnegative rational is a sum of distinct unit fractions. -/
lemma egyptian (R : ℚ) (hR : 0 ≤ R) :
    ∃ D : Finset ℕ, (∀ d ∈ D, 0 < d) ∧ ∑ d ∈ D, (1 : ℚ) / d = R := by
  have hex : ∃ n, R ≤ harmonic n := by
    obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp R)
    refine ⟨n, ?_⟩
    have h1 := log_add_one_le_harmonic n
    have h2 : (R : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
      rw [Real.le_log_iff_exp_le (by positivity)]; linarith
    have : (R : ℝ) ≤ (harmonic n : ℝ) := by
      push_cast at h1 ⊢; linarith
    exact_mod_cast this
  classical
  have hM : R ≤ harmonic (Nat.find hex) := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hM0 | hMpos
  · rw [hM0, harmonic_zero] at hM
    exact ⟨∅, by simp, by simp; linarith⟩
  obtain ⟨M', hM'⟩ : ∃ M', Nat.find hex = M' + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hlt : harmonic M' < R := by
    have := Nat.find_min hex (show M' < Nat.find hex by omega)
    exact lt_of_not_ge this
  rw [hM'] at hM
  rw [harmonic_succ] at hM
  push_cast at hM
  have hr0 : 0 < R - harmonic M' := by linarith
  have hr1 : R - harmonic M' ≤ 1 / ((M' + 1 : ℕ) : ℚ) := by
    rw [one_div]; push_cast; linarith
  have himg : ∀ n : ℕ, Set.InjOn (fun i : ℕ => i + 1) ↑(Finset.range n) := by
    intro n a _ b _ h; simpa using h
  have hH : ∀ n, harmonic n = ∑ d ∈ (Finset.range n).image (fun i : ℕ => i + 1), (1 : ℚ) / d := by
    intro n
    rw [harmonic, Finset.sum_image (himg n)]
    simp
  rcases eq_or_lt_of_le hr1 with heq | hlt1
  · refine ⟨(Finset.range (M' + 1)).image (fun i : ℕ => i + 1), by simp, ?_⟩
    rw [← hH, harmonic_succ]
    push_cast at heq ⊢; rw [one_div] at heq; linarith
  · set r := R - harmonic M' with hr
    have hn : 0 ≤ r.num := Rat.num_nonneg.2 hr0.le
    have hrr : ((r.num.toNat : ℕ) : ℚ) / r.den = r := by
      rw [show ((r.num.toNat : ℕ) : ℚ) = (r.num : ℚ) by exact_mod_cast Int.toNat_of_nonneg hn]
      exact Rat.num_div_den r
    obtain ⟨D', hD'1, hD'2⟩ := greedy r.num.toNat r.den (M' + 1) r.den_pos (by omega)
      (by rw [hrr]; exact hlt1)
    refine ⟨(Finset.range M').image (fun i : ℕ => i + 1) ∪ D', ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.1 hd with h | h
      · simp at h; omega
      · have := hD'1 d h; omega
    · rw [Finset.sum_union, ← hH, hD'2, hrr, hr]
      · ring
      · rw [Finset.disjoint_left]
        intro d hd hd'
        simp at hd
        have := hD'1 d hd'; omega

def FS (d : ℕ) (Y : Finset ℕ) (x : ℕ) : Prop := ∃ E ⊆ Y, ∑ y ∈ E, y ^ d = x

def Cover (d : ℕ) (Y : Finset ℕ) (a b : ℕ) : Prop := ∀ x, a ≤ x → x ≤ b → FS d Y x

lemma cover_insert {d a b w : ℕ} {Y : Finset ℕ} (h : Cover d Y a b) (hw : w ∉ Y)
    (hle : w ^ d + a ≤ b + 1) : Cover d (insert w Y) a (b + w ^ d) := by
  intro x hax hxb
  by_cases hx : x ≤ b
  · obtain ⟨E, hE, hs⟩ := h x hax hx
    exact ⟨E, hE.trans (Finset.subset_insert _ _), hs⟩
  · obtain ⟨E, hE, hs⟩ := h (x - w ^ d) (by omega) (by omega)
    refine ⟨insert w E, Finset.insert_subset_insert _ hE, ?_⟩
    rw [Finset.sum_insert (fun h' => hw (hE h')), hs]; omega

def Chain (d : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | w0, w :: L => w ^ d ≤ w0 ∧ Chain d (w0 + w ^ d) L

lemma cover_list (d a : ℕ) : ∀ (L : List ℕ) (Y : Finset ℕ) (b w0 : ℕ), Cover d Y a b →
    L.Nodup → (∀ w ∈ L, w ∉ Y) → Chain d w0 L → w0 + a ≤ b + 1 →
    Cover d (Y ∪ L.toFinset) a (b + (L.map (· ^ d)).sum) := by
  intro L
  induction L with
  | nil => intro Y b w0 h _ _ _ _; simpa using h
  | cons w L ih =>
    intro Y b w0 h hnd hdis hch hw0
    simp only [Chain] at hch
    have hwY : w ∉ Y := hdis w (by simp)
    have h1 := cover_insert h hwY (by omega)
    have := ih (insert w Y) (b + w ^ d) (w0 + w ^ d) h1 (List.nodup_cons.1 hnd).2
      (by
        intro v hv hv'
        rcases Finset.mem_insert.1 hv' with rfl | hv'
        · exact (List.nodup_cons.1 hnd).1 hv
        · exact hdis v (by simp [hv]) hv')
      hch.2 (by omega)
    have e : insert w Y ∪ L.toFinset = Y ∪ (w :: L).toFinset := by
      ext v; simp
    rw [e] at this
    simpa [add_assoc] using this

lemma chain_mul (d t : ℕ) : ∀ (L : List ℕ) (c : ℕ), Chain d c L → Chain d (c * t ^ d) (L.map (· * t)) := by
  intro L
  induction L with
  | nil => intros; trivial
  | cons w L ih =>
    intro c h
    simp only [Chain, List.map_cons] at h ⊢
    refine ⟨?_, ?_⟩
    · rw [mul_pow]; exact Nat.mul_le_mul_right _ h.1
    · have := ih _ h.2
      rwa [mul_pow, ← add_mul]

/-! ### Levels -/

def Ul : List ℕ := [13, 17, 19, 23, 25, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61, 65, 67, 71, 73, 77, 79, 83, 85, 89, 91, 95, 97, 101, 103, 107, 109, 113, 115, 119, 121, 125, 127, 131, 133, 137, 139, 143, 149, 151, 155, 157, 161, 163, 167]

def U : Finset ℕ := Ul.toFinset

lemma Ul_nodup : Ul.Nodup := by decide

lemma mem_U {u : ℕ} (hu : u ∈ U) : 13 ≤ u ∧ u < 169 ∧ Nat.Coprime u 6 ∧ ¬ 29 ∣ u := by
  have key : ∀ v ∈ Ul, 13 ≤ v ∧ v < 169 ∧ Nat.Coprime v 6 ∧ ¬ 29 ∣ v := by decide
  exact key u (List.mem_toFinset.1 hu)

def Lv (k : ℕ) : Finset ℕ := U.image (· * 13 ^ k)

def Y : ℕ → Finset ℕ
  | 0 => ∅
  | K + 1 => Y K ∪ Lv K

lemma mem_Lv {k y : ℕ} (hy : y ∈ Lv k) :
    13 ^ (k + 1) ≤ y ∧ y < 13 ^ (k + 2) ∧ Nat.Coprime y 6 ∧ ¬ 29 ∣ y := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨h1, h2, h3, h4⟩ := mem_U hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ h1
  · rw [pow_add, show (13:ℕ)^2 = 169 by norm_num, mul_comm (13^k)]
    exact Nat.mul_lt_mul_of_pos_right h2 (by positivity)
  · exact Nat.Coprime.mul_left h3 (Nat.Coprime.pow_left _ (by decide))
  · intro h
    rcases (Nat.Prime.dvd_mul (by norm_num)).1 h with h | h
    · exact h4 h
    · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) (by norm_num)).1
        ((Nat.Prime.dvd_of_dvd_pow (by norm_num) h))
      omega

lemma mem_Y {K y : ℕ} (hy : y ∈ Y K) : ∃ k < K, y ∈ Lv k := by
  induction K with
  | zero => simp [Y] at hy
  | succ K ih =>
    simp only [Y, Finset.mem_union] at hy
    rcases hy with hy | hy
    · obtain ⟨k, hk, h⟩ := ih hy; exact ⟨k, by omega, h⟩
    · exact ⟨K, by omega, hy⟩

lemma Y_lt {K y : ℕ} (hy : y ∈ Y K) : y < 13 ^ (K + 1) := by
  obtain ⟨k, hk, h⟩ := mem_Y hy
  exact lt_of_lt_of_le (mem_Lv h).2.1 (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma Y_prop {K y : ℕ} (hy : y ∈ Y K) : 0 < y ∧ Nat.Coprime y 6 ∧ ¬ 29 ∣ y := by
  obtain ⟨k, -, h⟩ := mem_Y hy
  obtain ⟨h1, -, h3, h4⟩ := mem_Lv h
  exact ⟨lt_of_lt_of_le (by positivity) h1, h3, h4⟩

lemma Lv_prop {k y : ℕ} (hy : y ∈ Lv k) : 0 < y ∧ Nat.Coprime y 6 ∧ ¬ 29 ∣ y := by
  obtain ⟨h1, -, h3, h4⟩ := mem_Lv hy
  exact ⟨lt_of_lt_of_le (by positivity) h1, h3, h4⟩

lemma disj_Y_Lv (K : ℕ) : Disjoint (Y K) (Lv K) := by
  rw [Finset.disjoint_left]
  intro y h1 h2
  have := Y_lt h1; have := (mem_Lv h2).1; omega

lemma Lv_inj (k : ℕ) : Set.InjOn (· * 13 ^ k) (U : Set ℕ) :=
  fun a _ b _ h => Nat.eq_of_mul_eq_mul_right (by positivity) h

lemma Lv_eq (k : ℕ) : Lv k = (Ul.map (· * 13 ^ k)).toFinset := by
  rw [Lv, U]; ext y; simp

lemma sum_Lv {M : Type*} [AddCommMonoid M] (k : ℕ) (g : ℕ → M) :
    ∑ y ∈ Lv k, g y = ∑ u ∈ U, g (u * 13 ^ k) := by
  rw [Lv, Finset.sum_image (Lv_inj k)]

lemma sum_Y {M : Type*} [AddCommMonoid M] (K : ℕ) (g : ℕ → M) :
    ∑ y ∈ Y (K + 1), g y = ∑ y ∈ Y K, g y + ∑ y ∈ Lv K, g y := by
  rw [Y, Finset.sum_union (disj_Y_Lv K)]

def σ (d : ℕ) : ℕ := ∑ u ∈ U, u ^ d

def S (d K : ℕ) : ℕ := ∑ y ∈ Y K, y ^ d

lemma S_succ (d K : ℕ) : S d (K + 1) = S d K + σ d * (13 ^ K) ^ d := by
  rw [S, sum_Y, sum_Lv, σ, Finset.sum_mul, ← S]
  simp [mul_pow]

lemma S_one (d : ℕ) : S d 1 = σ d := by
  rw [S_succ]; simp [S, Y]

/-! ### Base covering by a kernel-checked bitset -/

/-- Bitset of subset sums of `d`-th powers. -/
def bs (d : ℕ) : List ℕ → ℕ
  | [] => 1
  | y :: L => bs d L ||| (bs d L <<< (y ^ d))

lemma bs_spec (d : ℕ) : ∀ L : List ℕ, L.Nodup → ∀ x, (bs d L).testBit x = true →
    ∃ E ⊆ L.toFinset, ∑ y ∈ E, y ^ d = x := by
  intro L
  induction L with
  | nil =>
    intro _ x hx
    simp only [bs] at hx
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hx
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons y L ih =>
    intro hnd x hx
    have hyL : y ∉ L := (List.nodup_cons.1 hnd).1
    simp only [bs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hx
    rcases hx with hx | ⟨hle, hx⟩
    · obtain ⟨E, hE, hs⟩ := ih (List.nodup_cons.1 hnd).2 x hx
      exact ⟨E, hE.trans (by intro z hz; simp at hz ⊢; exact Or.inr hz), hs⟩
    · obtain ⟨E, hE, hs⟩ := ih (List.nodup_cons.1 hnd).2 (x - y ^ d) hx
      have hyE : y ∉ E := fun h => hyL (List.mem_toFinset.1 (hE h))
      refine ⟨insert y E, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · simp
        · have := hE hz; simp at this ⊢; exact Or.inr this
      · rw [Finset.sum_insert hyE, hs]; omega

lemma window {N a n : ℕ} (h : (N >>> a) &&& (2 ^ n - 1) = 2 ^ n - 1) :
    ∀ i < n, N.testBit (a + i) = true := by
  intro i hi
  have := congrArg (fun z => Nat.testBit z i) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at this
  simpa [hi] using this

lemma cover_of_bs (d a b : ℕ) (L : List ℕ) (hnd : L.Nodup)
    (h : (bs d L >>> a) &&& (2 ^ (b + 1 - a) - 1) = 2 ^ (b + 1 - a) - 1) :
    Cover d L.toFinset a b := by
  intro x hax hxb
  have := window h (x - a) (by omega)
  rw [show a + (x - a) = x by omega] at this
  exact bs_spec d L hnd x this

/-- Boolean form of `Chain`, for `decide`. -/
def chainB (d : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | w0, w :: L => decide (w ^ d ≤ w0) && chainB d (w0 + w ^ d) L

lemma chain_of_B (d : ℕ) : ∀ (L : List ℕ) (w0 : ℕ), chainB d w0 L = true → Chain d w0 L := by
  intro L
  induction L with
  | nil => intros; trivial
  | cons w L ih =>
    intro w0 h
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, ih _ h.2⟩

lemma Y_one : Y 1 = Ul.toFinset := by
  ext y; simp [Y, Lv, U]

/-- From a base cover of `Y 1` and a chain condition, every `Y K` covers `[a, S K - a]`. -/
lemma cover_all (d a c : ℕ) (hbase : Cover d (Y 1) a (σ d - a)) (hch : Chain d c Ul)
    (hc : c * (13 ^ d - 1) ≤ σ d) (h1 : c * 13 ^ d + 2 * a ≤ σ d + 1) :
    ∀ K, 1 ≤ K → Cover d (Y K) a (S d K - a) ∧ c * (13 ^ K) ^ d + 2 * a ≤ S d K + 1 := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rw [S_one]; exact ⟨hbase, by simpa using h1⟩
  | succ K hK ih =>
    obtain ⟨hcov, hP⟩ := ih
    have hpos : 1 ≤ (13 ^ K) ^ d := Nat.one_le_pow _ _ (by positivity)
    have hS := S_succ d K
    have hd1 : 1 ≤ 13 ^ d := Nat.one_le_pow _ _ (by norm_num)
    refine ⟨?_, ?_⟩
    · have hch' : Chain d (c * (13 ^ K) ^ d) (Ul.map (· * 13 ^ K)) := chain_mul d (13 ^ K) Ul c hch
      have := cover_list d a (Ul.map (· * 13 ^ K)) (Y K) (S d K - a) (c * (13 ^ K) ^ d) hcov
        (Ul_nodup.map (fun a b h => Nat.eq_of_mul_eq_mul_right (by positivity) h))
        (by
          intro w hw hwY
          have : w ∈ Lv K := by rw [Lv_eq]; exact List.mem_toFinset.2 hw
          exact Finset.disjoint_left.1 (disj_Y_Lv K) hwY this)
        hch' (by
          have : c * (13 ^ K) ^ d ≤ c * (13 ^ K) ^ d := le_rfl
          omega)
      rw [← Lv_eq, ← show Y (K + 1) = Y K ∪ Lv K from rfl] at this
      have hsum : ((Ul.map (· * 13 ^ K)).map (· ^ d)).sum = σ d * (13 ^ K) ^ d := by
        rw [List.map_map]
        have := List.sum_toFinset (fun u => u ^ d * (13 ^ K) ^ d) Ul_nodup
        simp only [Function.comp_def, mul_pow]
        rw [← this, σ, Finset.sum_mul]; rfl
      rw [hsum] at this
      convert this using 1
      have : c * (13 ^ K) ^ d ≤ c * (13 ^ K) ^ d := le_rfl
      omega
    · rw [hS, pow_succ, mul_pow]
      have : c * ((13 ^ K) ^ d * 13 ^ d) = c * (13 ^ K) ^ d + c * (13 ^ K) ^ d * (13 ^ d - 1) := by
        rw [Nat.mul_sub, mul_one]
        have : (13 ^ K) ^ d ≤ (13 ^ K) ^ d * 13 ^ d := Nat.le_mul_of_pos_right _ (by positivity)
        have h2 : c * (13 ^ K) ^ d ≤ c * ((13 ^ K) ^ d * 13 ^ d) := Nat.mul_le_mul_left _ this
        rw [mul_assoc]; omega
      rw [this]
      have : c * (13 ^ K) ^ d * (13 ^ d - 1) ≤ σ d * (13 ^ K) ^ d := by
        rw [mul_comm c, mul_assoc]; rw [mul_comm (σ d)]; exact Nat.mul_le_mul_left _ hc
      omega

lemma σ1 : σ 1 = 4506 := by decide
lemma σ2 : σ 2 = 504842 := by decide

lemma cover_d1 : ∀ K, 1 ≤ K → Cover 1 (Y K) 52 (S 1 K - 52) := by
  have hb : Cover 1 (Y 1) 52 (σ 1 - 52) := by
    rw [Y_one, σ1]
    exact cover_of_bs 1 52 4454 Ul Ul_nodup (by decide +kernel)
  exact fun K hK => (cover_all 1 52 13 hb (chain_of_B 1 Ul 13 (by decide)) (by rw [σ1]; norm_num)
    (by rw [σ1]; norm_num) K hK).1

lemma cover_d2 : ∀ K, 1 ≤ K → Cover 2 (Y K) 123222 (S 2 K - 123222) := by
  have hb : Cover 2 (Y 1) 123222 (σ 2 - 123222) := by
    rw [Y_one, σ2]
    exact cover_of_bs 2 123222 381620 Ul Ul_nodup (by decide +kernel)
  exact fun K hK => (cover_all 2 123222 169 hb (chain_of_B 2 Ul 169 (by decide)) (by rw [σ2]; norm_num)
    (by rw [σ2]; norm_num) K hK).1

/-! ### Residue classes mod 72 -/

def units72 : Finset ℕ := (Finset.range 72).filter (fun a => Nat.Coprime a 6)

def cls (c : ℕ) : Finset ℕ := units72.image (fun a => c * a % 72)

lemma mod72_mem {b : ℕ} (h : Nat.Coprime b 6) : b % 72 ∈ units72 := by
  simp only [units72, Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
  have e : (b % 72) % 6 = b % 6 := Nat.mod_mod_of_dvd b (by norm_num)
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, e, ← Nat.gcd_rec, Nat.gcd_comm]
  exact h

lemma cls_mem (c : ℕ) {b : ℕ} (h : Nat.Coprime b 6) : c * b % 72 ∈ cls c := by
  refine Finset.mem_image.2 ⟨b % 72, mod72_mem h, ?_⟩
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Two products `c * b`, `c' * b'` with `b, b'` prime to `6` and `c, c'` in separated classes
cannot coincide unless `c = c'`. -/
lemma sep {c c' b b' : ℕ} (hb : Nat.Coprime b 6) (hb' : Nat.Coprime b' 6)
    (hd : c ≠ c' → Disjoint (cls c) (cls c')) (he : c * b = c' * b') : c = c' := by
  by_contra hne
  have h1 := cls_mem c hb
  have h2 := cls_mem c' hb'
  rw [he] at h1
  exact Finset.disjoint_left.1 (hd hne) h1 h2

def C1 : Finset ℕ := {2, 3, 6}
def C2 : Finset ℕ := {2, 3, 9, 20, 180}

/-- Separation data for a gadget `C` (top multiplier `12`). -/
structure Gadget (C : Finset ℕ) : Prop where
  pos : ∀ c ∈ C, 0 < c
  recip : ∑ c ∈ C, (1 : ℚ) / c = 1
  one_nmem : 1 ∉ C
  top_nmem : 12 ∉ C
  sep : ∀ c ∈ insert 1 (insert 12 C), ∀ c' ∈ insert 1 (insert 12 C), c ≠ c' →
    Disjoint (cls c) (cls c')
  not29 : ∀ c ∈ insert 1 (insert 12 C), ¬ 29 ∣ c

lemma gadget_C1 : Gadget C1 where
  pos := by decide
  recip := by simp [C1]; norm_num
  one_nmem := by decide
  top_nmem := by decide
  sep := by decide
  not29 := by decide

lemma gadget_C2 : Gadget C2 where
  pos := by decide
  recip := by simp [C2]; norm_num
  one_nmem := by decide
  top_nmem := by decide
  sep := by decide
  not29 := by decide

/-! ### Families -/

def pairs (C : Finset ℕ) (K : ℕ) (E : Finset ℕ) : Finset (ℕ × ℕ) :=
  ({1} ×ˢ (Y K \ E)) ∪ (C ×ˢ E) ∪ ({12} ×ˢ Lv (K - 1))

def Fam (s : ℕ) (C : Finset ℕ) (K : ℕ) (E : Finset ℕ) : Finset ℕ :=
  (pairs C K E).image (fun p => s * p.1 * p.2)

lemma Lv_sub_Y' {K : ℕ} (hK : 1 ≤ K) : Lv (K - 1) ⊆ Y K := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  intro y hy; simp only [Y, Finset.mem_union]; right; simpa using hy

lemma mem_pairs {C : Finset ℕ} {K : ℕ} {E : Finset ℕ} (hK : 1 ≤ K) (hE : E ⊆ Y K) {p : ℕ × ℕ}
    (hp : p ∈ pairs C K E) :
    p.1 ∈ insert 1 (insert 12 C) ∧ 0 < p.2 ∧ Nat.Coprime p.2 6 ∧ ¬ 29 ∣ p.2 := by
  simp only [pairs, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_sdiff] at hp
  rcases hp with (⟨h1, h2, -⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact ⟨by simp [h1], Y_prop h2⟩
  · exact ⟨by simp [h1], Y_prop (hE h2)⟩
  · exact ⟨by simp [h1], Y_prop (Lv_sub_Y' hK h2)⟩

lemma pairs_inj {C : Finset ℕ} (g : Gadget C) {K : ℕ} {E : Finset ℕ} (hK : 1 ≤ K)
    (hE : E ⊆ Y K) {s : ℕ} (hs : 0 < s) :
    Set.InjOn (fun p : ℕ × ℕ => s * p.1 * p.2) (pairs C K E : Set (ℕ × ℕ)) := by
  intro p hp q hq h
  obtain ⟨hp1, -, hp3, -⟩ := mem_pairs hK hE hp
  obtain ⟨hq1, -, hq3, -⟩ := mem_pairs hK hE hq
  simp only at h
  have h' : p.1 * p.2 = q.1 * q.2 := by
    rw [mul_assoc, mul_assoc] at h; exact Nat.eq_of_mul_eq_mul_left hs h
  have hc : p.1 = q.1 := sep hp3 hq3 (g.sep _ hp1 _ hq1) h'
  have hc0 : 0 < p.1 := by
    rcases Finset.mem_insert.1 hp1 with h1 | h1
    · omega
    · rcases Finset.mem_insert.1 h1 with h1 | h1
      · omega
      · exact g.pos _ h1
  rw [hc] at h' hc0
  exact Prod.ext hc (Nat.eq_of_mul_eq_mul_left hc0 h')

lemma sum_pairs {M : Type*} [AddCommMonoid M] {C : Finset ℕ} (g : Gadget C) {K : ℕ}
    {E : Finset ℕ} (f : ℕ × ℕ → M) :
    ∑ p ∈ pairs C K E, f p = ∑ y ∈ Y K \ E, f (1, y) + ∑ c ∈ C, ∑ y ∈ E, f (c, y) +
      ∑ y ∈ Lv (K - 1), f (12, y) := by
  rw [pairs, Finset.sum_union, Finset.sum_union, Finset.sum_product, Finset.sum_product,
    Finset.sum_product, Finset.sum_singleton, Finset.sum_singleton]
  · rw [Finset.disjoint_left]
    rintro ⟨c, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact g.one_nmem (h1.1 ▸ h2.1)
  · rw [Finset.disjoint_left]
    rintro ⟨c, y⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1
    · omega
    · exact g.top_nmem (h2.1 ▸ h1.1)

lemma Fam_pow {C : Finset ℕ} (g : Gadget C) {K : ℕ} (hK : 1 ≤ K) {E : Finset ℕ}
    (hE : E ⊆ Y K) {s : ℕ} (hs : 0 < s) (d : ℕ) :
    ∑ n ∈ Fam s C K E, n ^ d = s ^ d * ((S d K - ∑ y ∈ E, y ^ d) +
      (∑ c ∈ C, c ^ d) * ∑ y ∈ E, y ^ d + 12 ^ d * (σ d * (13 ^ (K - 1)) ^ d)) := by
  rw [Fam, Finset.sum_image (pairs_inj g hK hE hs), sum_pairs g]
  simp only [mul_pow, mul_one]
  have h1 : ∑ y ∈ Y K \ E, s ^ d * y ^ d = s ^ d * (S d K - ∑ y ∈ E, y ^ d) := by
    rw [← Finset.mul_sum, S]
    congr 1
    have := Finset.sum_sdiff hE (f := fun y => y ^ d)
    omega
  have h2 : ∑ c ∈ C, ∑ y ∈ E, s ^ d * c ^ d * y ^ d =
      s ^ d * ((∑ c ∈ C, c ^ d) * ∑ y ∈ E, y ^ d) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  have h3 : ∑ y ∈ Lv (K - 1), s ^ d * 12 ^ d * y ^ d =
      s ^ d * (12 ^ d * (σ d * (13 ^ (K - 1)) ^ d)) := by
    have e : ∑ y ∈ Lv (K - 1), y ^ d = σ d * (13 ^ (K - 1)) ^ d := by
      rw [sum_Lv, σ, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun u _ => by ring)
    rw [← Finset.mul_sum, e]; ring
  rw [h1, h2, h3]; ring

def μ : ℚ := ∑ u ∈ U, (1 : ℚ) / u

lemma recip_Lv (k : ℕ) : ∑ y ∈ Lv k, (1 : ℚ) / y = μ / 13 ^ k := by
  rw [sum_Lv, μ, Finset.sum_div]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  push_cast; rw [div_div]

lemma recip_Y : ∀ K, 1 ≤ K →
    ∑ y ∈ Y K, (1 : ℚ) / y + (1 / 12) * ∑ y ∈ Lv (K - 1), (1 : ℚ) / y = μ * 13 / 12 := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    rw [show Y 1 = Y 0 ∪ Lv 0 from rfl, Finset.sum_union (disj_Y_Lv 0)]
    simp only [Y, Finset.sum_empty, zero_add, show 1 - 1 = 0 from rfl, recip_Lv, pow_zero,
      div_one]
    ring
  | succ K hK ih =>
    rw [sum_Y, recip_Lv, show K + 1 - 1 = K by omega, recip_Lv]
    rw [recip_Lv] at ih
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    simp only [show k + 1 - 1 = k by omega] at ih
    rw [← ih, pow_succ]
    field_simp
    ring

lemma Fam_recip {C : Finset ℕ} (g : Gadget C) {K : ℕ} (hK : 1 ≤ K) {E : Finset ℕ}
    (hE : E ⊆ Y K) {s : ℕ} (hs : 0 < s) :
    ∑ n ∈ Fam s C K E, (1 : ℚ) / n = (μ * 13 / 12) / s := by
  rw [Fam, Finset.sum_image (pairs_inj g hK hE hs), sum_pairs g, ← recip_Y K hK]
  have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  have h2 : ∑ c ∈ C, ∑ y ∈ E, (1 : ℚ) / ((s * c * y : ℕ) : ℚ) = ∑ y ∈ E, (1 : ℚ) / (s * y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have : ∑ c ∈ C, (1 : ℚ) / ((s * c * y : ℕ) : ℚ) = (∑ c ∈ C, (1 : ℚ) / c) * (1 / (s * y)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      push_cast; field_simp
    rw [this, g.recip, one_mul]
  rw [h2]
  have hsplit := Finset.sum_sdiff hE (f := fun y : ℕ => (1 : ℚ) / y)
  rw [← hsplit]
  have e1 : ∑ y ∈ Y K \ E, (1 : ℚ) / ((s * 1 * y : ℕ) : ℚ) = (∑ y ∈ Y K \ E, (1 : ℚ) / y) / s := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun y _ => by push_cast; rw [mul_one, div_div, mul_comm])
  have e2 : ∑ y ∈ E, (1 : ℚ) / ((s : ℚ) * y) = (∑ y ∈ E, (1 : ℚ) / y) / s := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun y _ => by rw [div_div, mul_comm])
  have e3 : ∑ y ∈ Lv (K - 1), (1 : ℚ) / ((s * 12 * y : ℕ) : ℚ) =
      (1 / 12 * ∑ y ∈ Lv (K - 1), (1 : ℚ) / y) / s := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun y _ => by push_cast; field_simp)
  rw [e1, e2, e3]; ring

lemma Fam_ge {s : ℕ} {C : Finset ℕ} {K : ℕ} (hK : 1 ≤ K) {E : Finset ℕ}
    (hE : E ⊆ Y K) {n : ℕ} (hn : n ∈ Fam s C K E) :
    ∃ c y, c ∈ insert 1 (insert 12 C) ∧ 0 < y ∧ ¬ 29 ∣ y ∧ n = s * c * y := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨h1, h2, -, h4⟩ := mem_pairs hK hE hp
  exact ⟨p.1, p.2, h1, h2, h4, rfl⟩

lemma ins_pos {C : Finset ℕ} (g : Gadget C) {c : ℕ} (h : c ∈ insert 1 (insert 12 C)) : 0 < c := by
  rcases Finset.mem_insert.1 h with h1 | h1
  · omega
  · rcases Finset.mem_insert.1 h1 with h1 | h1
    · omega
    · exact g.pos _ h1

/-! ### Arithmetic helpers -/

lemma frob (g1 g2 a b t : ℕ) (hg2 : 0 < g2) (hcop : Nat.Coprime g1 g2) (hab : a + g2 - 1 ≤ b)
    (hlo : g1 * (a + g2 - 1) + g2 * a ≤ t) (hhi : t ≤ g1 * a + g2 * b) :
    ∃ X1 X2, a ≤ X1 ∧ X1 ≤ b ∧ a ≤ X2 ∧ X2 ≤ b ∧ g1 * X1 + g2 * X2 = t := by
  have : NeZero g2 := ⟨hg2.ne'⟩
  set r := (((g1 : ZMod g2)⁻¹ * t - a : ZMod g2)).val with hr
  have hrlt : r < g2 := ZMod.val_lt _
  have hu : (g1 : ZMod g2) * (g1 : ZMod g2)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one g1 hcop
  have hmod : ((g1 * (a + r) : ℕ) : ZMod g2) = (t : ZMod g2) := by
    push_cast
    rw [hr, ZMod.natCast_zmod_val]
    calc (g1 : ZMod g2) * (a + ((g1 : ZMod g2)⁻¹ * t - a))
        = (g1 : ZMod g2) * (g1 : ZMod g2)⁻¹ * t := by ring
      _ = t := by rw [hu, one_mul]
  have hle1 : g1 * (a + r) ≤ g1 * (a + g2 - 1) := Nat.mul_le_mul_left _ (by omega)
  have hle : g1 * (a + r) ≤ t := by omega
  have hdvd : g2 ∣ t - g1 * (a + r) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hle, hmod, sub_self]
  obtain ⟨X2, hX2⟩ := hdvd
  refine ⟨a + r, X2, by omega, by omega, ?_, ?_, by omega⟩
  · have : g2 * a ≤ g2 * X2 := by omega
    exact Nat.le_of_mul_le_mul_left this hg2
  · have h1 : g1 * a ≤ g1 * (a + r) := Nat.mul_le_mul_left _ (by omega)
    have : g2 * X2 ≤ g2 * b := by omega
    exact Nat.le_of_mul_le_mul_left this hg2

lemma cop_succ (x k : ℕ) : Nat.Coprime (x * k + 1) x := by simp

def δ (C : Finset ℕ) (d : ℕ) : ℕ := ∑ c ∈ C, c ^ d - 1

lemma D_eq {C : Finset ℕ} (g : Gadget C) (d : ℕ) : ∑ c ∈ C, c ^ d = δ C d + 1 := by
  have hne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; have := g.recip; simp [h] at this
  obtain ⟨c, hc⟩ := hne
  have h1 : c ^ d ≤ ∑ c ∈ C, c ^ d :=
    Finset.single_le_sum (f := fun c => c ^ d) (fun _ _ => Nat.zero_le _) hc
  have h2 : 1 ≤ c ^ d := Nat.one_le_pow _ _ (g.pos c hc)
  rw [δ]; omega

lemma S_closed (d K : ℕ) : S d K * (13 ^ d - 1) + σ d = σ d * (13 ^ K) ^ d := by
  obtain ⟨e, he⟩ : ∃ e, 13 ^ d = e + 1 := ⟨13 ^ d - 1, by have := Nat.one_le_pow d 13 (by norm_num); omega⟩
  rw [he, Nat.add_sub_cancel]
  induction K with
  | zero => simp [S, Y]
  | succ K ih =>
    rw [S_succ, pow_succ, mul_pow, he]
    calc (S d K + σ d * (13 ^ K) ^ d) * e + σ d
        = (S d K * e + σ d) + σ d * (13 ^ K) ^ d * e := by ring
      _ = σ d * (13 ^ K) ^ d + σ d * (13 ^ K) ^ d * e := by rw [ih]
      _ = σ d * ((13 ^ K) ^ d * (e + 1)) := by ring

lemma σ_pos (d : ℕ) : 1 ≤ σ d := by
  have : (13 : ℕ) ∈ U := List.mem_toFinset.2 (by decide)
  have h1 : 13 ^ d ≤ σ d := by
    rw [σ]; exact Finset.single_le_sum (f := fun u => u ^ d) (fun _ _ => Nat.zero_le _) this
  have h2 : 1 ≤ 13 ^ d := Nat.one_le_pow _ _ (by norm_num)
  omega

lemma S_ge (d : ℕ) (hd : 1 ≤ d) {K : ℕ} (hK : 1 ≤ K) : K ≤ S d K := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [S_succ]
  have h1 : k < 13 ^ k := Nat.lt_pow_self (by norm_num)
  have h2 : 13 ^ k ≤ (13 ^ k) ^ d := Nat.le_self_pow (by omega) _
  have h3 : (13 ^ k) ^ d ≤ σ d * (13 ^ k) ^ d := Nat.le_mul_of_pos_left _ (σ_pos d)
  omega

lemma mu_le : μ ≤ 4 := by
  have hcard : U.card = 50 := by rw [U, List.toFinset_card_of_nodup Ul_nodup]; rfl
  have : μ ≤ U.card • ((1 : ℚ) / 13) := by
    apply Finset.sum_le_card_nsmul
    intro u hu
    have := (mem_U hu).1
    have : (13 : ℚ) ≤ u := by exact_mod_cast this
    exact one_div_le_one_div_of_le (by norm_num) this
  rw [hcard] at this; norm_num at this; linarith

lemma mu_nonneg : 0 ≤ μ := Finset.sum_nonneg (fun _ _ => by positivity)

lemma val_lt (d : ℕ) (hd : 1 ≤ d) {n n' : ℕ} (hn : 1 ≤ n) (h : n < n') :
    (n : ℚ) ^ d + 1 / n < (n' : ℚ) ^ d + 1 / n' := by
  have h1 : (n : ℚ) ^ d + 1 ≤ (n' : ℚ) ^ d := by
    have : n ^ d < n' ^ d := Nat.pow_lt_pow_left h (by omega)
    exact_mod_cast this
  have h2 : (1 : ℚ) / n ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hn
  have h3 : (0 : ℚ) < 1 / n' := by
    have : (0 : ℚ) < n' := by exact_mod_cast (show 0 < n' by omega)
    positivity
  linarith

lemma val_inj (d : ℕ) (hd : 1 ≤ d) :
    Set.InjOn (fun n : ℕ => (n : ℚ) ^ d + 1 / n) {n | 1 ≤ n} := by
  intro n hn n' hn' h
  change 1 ≤ n at hn
  change 1 ≤ n' at hn'
  simp only at h
  rcases lt_trichotomy n n' with h' | h' | h'
  · exact absurd h (ne_of_lt (val_lt d hd hn h'))
  · exact h'
  · exact absurd h (ne_of_gt (val_lt d hd hn' h'))

lemma not29_mul {x y : ℕ} (hx : ¬ 29 ∣ x) (hy : ¬ 29 ∣ y) : ¬ 29 ∣ x * y := by
  intro h
  rcases (Nat.Prime.dvd_mul (by norm_num)).1 h with h | h
  · exact hx h
  · exact hy h

/-! ### Assembly -/

/-- The level-`K` additive constant of one family. -/
def A (d K : ℕ) : ℕ := S d K + 12 ^ d * (σ d * (13 ^ (K - 1)) ^ d)

lemma A_succ_le (d K : ℕ) :
    A d (K + 1) ≤ A d K + (1 + 12 ^ d) * (σ d * (13 ^ K) ^ d) := by
  rw [A, A, S_succ, show K + 1 - 1 = K from rfl]
  ring_nf; omega

/-- Combinatorial core: given the parameters, every `m` in the level-`K` window is
`1 + ∑ n ^ d` over a set of naturals with reciprocal sum `1`, all elements `> N`. -/
theorem core (d : ℕ) (hd : 1 ≤ d) (a : ℕ) (hcov : ∀ K, 1 ≤ K → Cover d (Y K) a (S d K - a))
    (hδ : Nat.Coprime (δ C1 d) (δ C2 d)) (h29 : Nat.Coprime (δ C1 d) 29)
    (hbig : (1 + 12 ^ d) * (13 ^ d - 1) < δ C2 d) (N : ℕ) :
    ∃ M0 : ℕ, ∀ m, M0 ≤ m → ∃ Sset : Finset ℕ, (∀ n ∈ Sset, N < n) ∧
      ∑ n ∈ Sset, n ^ d + 1 = m ∧ ∑ n ∈ Sset, (1 : ℚ) / n = 1 := by
  classical
  set δ1 := δ C1 d with hδ1
  set δ2 := δ C2 d with hδ2
  set e := 13 ^ d - 1 with he
  have he1 : 1 ≤ e := by
    have : 13 ≤ 13 ^ d := Nat.le_self_pow (by omega) _
    omega
  set c0 := (1 + 12 ^ d) * e with hc0
  have hc01 : 1 ≤ c0 := Nat.mul_pos (by positivity) he1
  set s1 := 29 * δ2 * (N + 1) + 1 with hs1
  set s2 := 29 * s1 * δ1 * c0 * (N + 1) + 1 with hs2
  have hs1N : N < s1 := by
    have : 1 ≤ δ2 := by omega
    have : N + 1 ≤ 29 * δ2 * (N + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hδ1pos : 1 ≤ δ1 := by
    rcases Nat.eq_zero_or_pos δ1 with h | h
    · rw [h] at hδ; simp at hδ; omega
    · exact h
  have hs2N : N < s2 := by
    have : N + 1 ≤ 29 * s1 * δ1 * c0 * (N + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hs1pos : 0 < s1 := by omega
  have hs2pos : 0 < s2 := by omega
  have h29s1 : ¬ 29 ∣ s1 := by
    rw [hs1, mul_assoc]; omega
  have h29s2 : ¬ 29 ∣ s2 := by
    rw [hs2]; simp only [mul_assoc]; omega
  set g1 := s1 ^ d * δ1 with hg1
  set g2 := (29 * s2) ^ d * δ2 with hg2
  set G := s1 ^ d + (29 * s2) ^ d with hG
  have hg2pos : 0 < g2 := Nat.mul_pos (by positivity) (by omega)
  -- coprimality
  have hcop : Nat.Coprime g1 g2 := by
    have c1 : Nat.Coprime s1 29 := by
      have := cop_succ 29 (δ2 * (N + 1)); rwa [← mul_assoc] at this
    have c2 : Nat.Coprime s1 δ2 := by
      have := cop_succ δ2 (29 * (N + 1))
      rw [show δ2 * (29 * (N + 1)) = 29 * δ2 * (N + 1) by ring] at this; exact this
    have c3 : Nat.Coprime s2 s1 := by
      have := cop_succ s1 (29 * δ1 * c0 * (N + 1))
      rw [show s1 * (29 * δ1 * c0 * (N + 1)) = 29 * s1 * δ1 * c0 * (N + 1) by ring] at this
      exact this
    have c4 : Nat.Coprime s2 δ1 := by
      have := cop_succ δ1 (29 * s1 * c0 * (N + 1))
      rw [show δ1 * (29 * s1 * c0 * (N + 1)) = 29 * s1 * δ1 * c0 * (N + 1) by ring] at this
      exact this
    exact Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
        (Nat.Coprime.pow_right _ (Nat.Coprime.mul_right c1 c3.symm)) c2))
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (Nat.Coprime.mul_right h29 c4.symm)) hδ)
  -- the margin g2 > G * c0
  have hmargin : G * c0 + 1 ≤ g2 := by
    have hpow : 29 * s1 ^ d * c0 ≤ (29 * s2) ^ d := by
      have h1 : 29 * s1 * c0 ≤ 29 * s2 := by
        have : s1 * c0 ≤ s2 := by
          have : s1 * c0 ≤ 29 * s1 * δ1 * c0 * (N + 1) := by
            rw [show 29 * s1 * δ1 * c0 * (N + 1) = s1 * c0 * (29 * δ1 * (N + 1)) by ring]
            exact Nat.le_mul_of_pos_right _ (by positivity)
          omega
        nlinarith
      calc 29 * s1 ^ d * c0 ≤ 29 ^ d * s1 ^ d * c0 ^ d := by
            have a1 : 29 ≤ 29 ^ d := Nat.le_self_pow (by omega) _
            have a2 : c0 ≤ c0 ^ d := Nat.le_self_pow (by omega) _
            have := Nat.mul_le_mul (Nat.mul_le_mul_right (s1 ^ d) a1) a2
            exact this
        _ = (29 * s1 * c0) ^ d := by simp only [mul_pow]
        _ ≤ (29 * s2) ^ d := Nat.pow_le_pow_left h1 d
    have hs1d : 1 ≤ s1 ^ d * c0 := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hδ2' : c0 + 1 ≤ δ2 := hbig
    have : (29 * s2) ^ d * (c0 + 1) ≤ g2 := Nat.mul_le_mul_left _ hδ2'
    rw [hG, add_mul]
    nlinarith
  -- reciprocal budget
  set R : ℚ := μ * 13 / 12 with hR
  set Q : ℚ := 1 - R / s1 - R / (29 * s2) with hQ
  have hQ0 : 0 ≤ Q := by
    have hs1Q : (30 : ℚ) ≤ s1 := by
      have : 30 ≤ s1 := by
        have : 1 ≤ δ2 := by omega
        have : 29 ≤ 29 * δ2 * (N + 1) := by nlinarith
        omega
      exact_mod_cast this
    have hs2Q : (30 : ℚ) ≤ 29 * s2 := by
      have : 2 ≤ s2 := by
        have : 1 ≤ 29 * s1 * δ1 * c0 * (N + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        omega
      have : (2 : ℚ) ≤ s2 := by exact_mod_cast this
      linarith
    have hR0 : 0 ≤ R := by rw [hR]; have := mu_nonneg; positivity
    have hR15 : R ≤ 15 := by rw [hR]; have := mu_le; linarith
    have e1 : R / s1 ≤ R / 30 := div_le_div_of_nonneg_left hR0 (by norm_num) hs1Q
    have e2 : R / (29 * s2) ≤ R / 30 := div_le_div_of_nonneg_left hR0 (by norm_num) hs2Q
    rw [hQ]; linarith
  set L := N + 1 with hL
  obtain ⟨D, hDpos, hDsum⟩ := egyptian (29 ^ 2 * L * Q) (by positivity)
  set Fx := D.image (fun x => 29 ^ 2 * L * x) with hFx
  have hFx_inj : Set.InjOn (fun x => 29 ^ 2 * L * x) (D : Set ℕ) :=
    fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h
  set F0 := ∑ n ∈ Fx, n ^ d with hF0
  set Lo : ℕ → ℕ := fun K => 1 + F0 + G * A d K + g1 * (a + g2 - 1) + g2 * a with hLo
  set Hi : ℕ → ℕ := fun K => 1 + F0 + G * A d K + g1 * a + g2 * (S d K - a) with hHi
  set Rhs := g2 * σ d + e * (g1 * g2 + 2 * (g2 * a)) with hRhs
  set K1 := Rhs + 2 * a + g2 + 2 with hK1
  have key : ∀ K, K1 ≤ K → a + g2 - 1 ≤ S d K - a ∧ Lo (K + 1) ≤ Hi K + 1 := by
    intro K hK
    have hSK : K ≤ S d K := S_ge d hd (by omega)
    refine ⟨by omega, ?_⟩
    set W := σ d * (13 ^ K) ^ d with hW
    have hQK : K < W := by
      have h1 : K < 13 ^ K := Nat.lt_pow_self (by norm_num)
      have h2 : 13 ^ K ≤ (13 ^ K) ^ d := Nat.le_self_pow (by omega) _
      have h3 : (13 ^ K) ^ d ≤ W := Nat.le_mul_of_pos_left _ (σ_pos d)
      omega
    have hcl : S d K * e + σ d = W := S_closed d K
    have hA : G * A d (K + 1) ≤ G * A d K + G * (1 + 12 ^ d) * W := by
      have := Nat.mul_le_mul_left G (A_succ_le d K)
      rw [mul_add, ← mul_assoc] at this; exact this
    have hg : g1 * (a + g2 - 1) ≤ g1 * a + g1 * g2 := by
      rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have hkey : e * (G * (1 + 12 ^ d) * W + g1 * g2 + 2 * (g2 * a)) + g2 * σ d ≤ g2 * W := by
      have h1 : e * (G * (1 + 12 ^ d) * W + g1 * g2 + 2 * (g2 * a)) + g2 * σ d =
          G * c0 * W + Rhs := by rw [hc0, hRhs]; ring
      have h2 : G * c0 * W + W ≤ g2 * W := by
        have := Nat.mul_le_mul_right W hmargin
        rw [add_mul, one_mul] at this; exact this
      omega
    have hZ : G * (1 + 12 ^ d) * W + g1 * g2 + 2 * (g2 * a) ≤ g2 * S d K := by
      have h3 : g2 * W = e * (g2 * S d K) + g2 * σ d := by rw [← hcl]; ring
      have : e * (G * (1 + 12 ^ d) * W + g1 * g2 + 2 * (g2 * a)) ≤ e * (g2 * S d K) := by omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hsub : g2 * (S d K - a) + g2 * a = g2 * S d K := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    simp only [hLo, hHi]
    omega
  -- choose the level
  refine ⟨Lo K1, fun m hm => ?_⟩
  have hHiK : ∀ K, K1 ≤ K → K - a ≤ Hi K := by
    intro K hK
    have hSK : K ≤ S d K := S_ge d hd (by omega)
    have : S d K - a ≤ g2 * (S d K - a) := Nat.le_mul_of_pos_left _ hg2pos
    simp only [hHi]; omega
  have hex : ∃ j, m ≤ Hi (K1 + j) := ⟨m + a, by have := hHiK (K1 + (m + a)) (by omega); omega⟩
  obtain ⟨K, hK1, hLoK, hHiK'⟩ : ∃ K, K1 ≤ K ∧ Lo K ≤ m ∧ m ≤ Hi K := by
    refine ⟨K1 + Nat.find hex, by omega, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, add_zero]; exact hm
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      have := (key (K1 + (Nat.find hex - 1)) (by omega)).2
      rw [show K1 + (Nat.find hex - 1) + 1 = K1 + Nat.find hex by omega] at this
      omega
  obtain ⟨hab, -⟩ := key K hK1
  have hKpos : 1 ≤ K := by omega
  set t := m - (1 + F0 + G * A d K) with ht
  obtain ⟨X1, X2, hX1a, hX1b, hX2a, hX2b, hX⟩ :=
    frob g1 g2 a (S d K - a) t hg2pos hcop hab (by simp only [hLo] at hLoK; omega)
      (by simp only [hHi] at hHiK'; omega)
  obtain ⟨E1, hE1, hsum1⟩ := hcov K hKpos X1 hX1a hX1b
  obtain ⟨E2, hE2, hsum2⟩ := hcov K hKpos X2 hX2a hX2b
  set F1 := Fam s1 C1 K E1 with hF1
  set F2 := Fam (29 * s2) C2 K E2 with hF2
  have hS1 : ∀ n ∈ F1, N < n ∧ ¬ 29 ∣ n := by
    intro n hn
    obtain ⟨c, y, hc, hy, hy29, rfl⟩ := Fam_ge hKpos hE1 hn
    have hcpos := ins_pos gadget_C1 hc
    refine ⟨?_, not29_mul (not29_mul h29s1 (gadget_C1.not29 c hc)) hy29⟩
    have : s1 ≤ s1 * c * y := by
      calc s1 = s1 * 1 * 1 := by ring
        _ ≤ s1 * c * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ hcpos) hy
    omega
  have hS2 : ∀ n ∈ F2, N < n ∧ 29 ∣ n ∧ ¬ 29 ^ 2 ∣ n := by
    intro n hn
    obtain ⟨c, y, hc, hy, hy29, rfl⟩ := Fam_ge hKpos hE2 hn
    have hcpos := ins_pos gadget_C2 hc
    have hnd : ¬ 29 ∣ s2 * c * y := not29_mul (not29_mul h29s2 (gadget_C2.not29 c hc)) hy29
    refine ⟨?_, ⟨s2 * c * y, by ring⟩, ?_⟩
    · have : s2 ≤ 29 * s2 * c * y := by
        calc s2 = 1 * s2 * 1 * 1 := by ring
          _ ≤ 29 * s2 * c * y :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hcpos) hy
      omega
    · rintro ⟨k, hk⟩
      apply hnd
      refine ⟨k, ?_⟩
      have : 29 * (s2 * c * y) = 29 * (29 * k) := by rw [← mul_assoc, ← mul_assoc, ← mul_assoc]; rw [hk]; ring
      omega
  have hSx : ∀ n ∈ Fx, N < n ∧ 29 ^ 2 ∣ n := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hn
    have hx1 := hDpos x hx
    refine ⟨?_, ⟨L * x, by ring⟩⟩
    have : L ≤ 29 ^ 2 * L * x := by
      calc L = 1 * L * 1 := by ring
        _ ≤ 29 ^ 2 * L * x := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hx1
    omega
  have hd12 : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]; intro n h1 h2; exact (hS1 n h1).2 (hS2 n h2).2.1
  have hd3 : Disjoint (F1 ∪ F2) Fx := by
    rw [Finset.disjoint_left]; intro n h hx
    rcases Finset.mem_union.1 h with h | h
    · exact (hS1 n h).2 (dvd_trans ⟨29, by norm_num⟩ (hSx n hx).2)
    · exact (hS2 n h).2.2 (hSx n hx).2
  refine ⟨F1 ∪ F2 ∪ Fx, ?_, ?_, ?_⟩
  · intro n hn
    rcases Finset.mem_union.1 hn with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact (hS1 n h).1
      · exact (hS2 n h).1
    · exact (hSx n h).1
  · rw [Finset.sum_union hd3, Finset.sum_union hd12]
    rw [Fam_pow gadget_C1 hKpos hE1 hs1pos, Fam_pow gadget_C2 hKpos hE2 (by positivity),
      D_eq gadget_C1, D_eq gadget_C2, hsum1, hsum2]
    have hX1S : X1 ≤ S d K := by omega
    have hX2S : X2 ≤ S d K := by omega
    have e1 : S d K - X1 + (δ1 + 1) * X1 + 12 ^ d * (σ d * (13 ^ (K - 1)) ^ d) =
        A d K + δ1 * X1 := by rw [A, add_mul, one_mul]; omega
    have e2 : S d K - X2 + (δ2 + 1) * X2 + 12 ^ d * (σ d * (13 ^ (K - 1)) ^ d) =
        A d K + δ2 * X2 := by rw [A, add_mul, one_mul]; omega
    rw [← hδ1, ← hδ2, e1, e2]
    have : s1 ^ d * (A d K + δ1 * X1) + (29 * s2) ^ d * (A d K + δ2 * X2) =
        G * A d K + (g1 * X1 + g2 * X2) := by rw [hG, hg1, hg2]; ring
    rw [this, hX]
    simp only [hLo] at hLoK
    rw [← hF0]
    omega
  · rw [Finset.sum_union hd3, Finset.sum_union hd12, Fam_recip gadget_C1 hKpos hE1 hs1pos,
      Fam_recip gadget_C2 hKpos hE2 (by positivity), hFx, Finset.sum_image hFx_inj]
    have hfix : ∑ x ∈ D, (1 : ℚ) / ((29 ^ 2 * L * x : ℕ) : ℚ) = Q := by
      have hLQ : ((29 : ℚ) ^ 2 * L) ≠ 0 := by positivity
      calc ∑ x ∈ D, (1 : ℚ) / ((29 ^ 2 * L * x : ℕ) : ℚ)
          = (∑ x ∈ D, (1 : ℚ) / x) / (29 ^ 2 * L) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            push_cast; ring
        _ = Q := by
            have hL0 : (L : ℚ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
            rw [hDsum]; field_simp
    rw [hfix, hQ]
    push_cast
    ring

theorem complete_of (d : ℕ) (hd : 1 ≤ d) (a : ℕ)
    (hcov : ∀ K, 1 ≤ K → Cover d (Y K) a (S d K - a))
    (hδ : Nat.Coprime (δ C1 d) (δ C2 d)) (h29 : Nat.Coprime (δ C1 d) 29)
    (hbig : (1 + 12 ^ d) * (13 ^ d - 1) < δ C2 d)
    (P : ℚ[X]) (hP : ∀ n : ℕ, P.eval (n : ℚ) = (n : ℚ) ^ d) : HasCompleteImage P := by
  intro Bs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ b ∈ Bs, b < N := by
    refine ⟨⌈∑ b ∈ Bs, |b|⌉₊ + 1, fun b hb => ?_⟩
    have h1 : b ≤ |b| := le_abs_self b
    have h2 : |b| ≤ ∑ b ∈ Bs, |b| := Finset.single_le_sum (fun i _ => abs_nonneg i) hb
    have h3 := Nat.le_ceil (∑ b ∈ Bs, |b|)
    push_cast; linarith
  obtain ⟨M0, hM0⟩ := core d hd a hcov hδ h29 hbig N
  refine Filter.eventually_atTop.2 ⟨M0, fun m hm => ?_⟩
  obtain ⟨Sset, hgt, hpow, hrec⟩ := hM0 m hm
  have hpos : ∀ n ∈ Sset, 1 ≤ n := fun n hn => by have := hgt n hn; omega
  refine ⟨Sset.image (fun n : ℕ => (n : ℚ) ^ d + 1 / n), ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    refine ⟨⟨n, by simp [hP]⟩, fun hB => ?_⟩
    have h0 := hN _ (Finset.mem_coe.1 hB)
    have h1 : (N : ℚ) < n := by exact_mod_cast hgt n hn
    have h2 : (n : ℚ) ≤ (n : ℚ) ^ d := by
      have : n ≤ n ^ d := Nat.le_self_pow (by omega) n
      exact_mod_cast this
    have h3 : (0 : ℚ) ≤ 1 / n := by positivity
    linarith
  · rw [Finset.sum_image (fun x hx y hy h => val_inj d hd (hpos x hx) (hpos y hy) h),
      Finset.sum_add_distrib, hrec]
    have : ((∑ n ∈ Sset, n ^ d : ℕ) : ℚ) = ∑ n ∈ Sset, (n : ℚ) ^ d := by push_cast; rfl
    rw [← this, ← hpow]; push_cast; ring

end Erdos351GrahamCompleteFC

namespace Erdos351

open Erdos351GrahamCompleteFC

/--
Let $p(x) = x \in \mathbb{Q}[x]$. It has been shown that
$$A=\{ p(n)+1/n : n \in \mathbb{N}\}$$
is strongly complete, in the sense that, for any finite set $B$,
$$\left\{\sum_{a \in X} a : X \subseteq A \setminus B, X \textrm{ is finite}\right\}$$
contains all sufficiently large integers.
-/
protected theorem erdos_351.variants.X : HasCompleteImage X :=
  complete_of 1 le_rfl 52 cover_d1 (by decide) (by decide) (by decide) X (by simp)

/-- Let $p(x) = x ^ 2 \in \mathbb{Q}[x]$. It has been shown that
$$A=\{ p(n)+1/n : n \in \mathbb{N}\}$$
is strongly complete, in the sense that, for any finite set $B$,
$$\left\{\sum_{a \in X} a : X \subseteq A \setminus B, X \textrm{ is finite}\right\}$$
contains all sufficiently large integers. -/
theorem erdos_351.variants.X_sq : HasCompleteImage (X ^ 2) :=
  complete_of 2 (by norm_num) 123222 cover_d2 (by decide) (by decide) (by decide) (X ^ 2)
    (by simp)

end Erdos351
