module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Order.Filter.IsBounded
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős Problem 418: non-cototients and untouchable numbers

Statements copied verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/418.lean`:

* `Erdos418.erdos_418.variants.soln` (Browkin and Schinzel [BrSc95]),
* `Erdos418.erdos_418.variants.sigma` (Erdős [Er73b]).

`Nat.IsUntouchable` is copied from `FormalConjecturesForMathlib/NumberTheory/Untouchable.lean` and
`Set.partialDensity` / `Set.lowerDensity` from `FormalConjecturesForMathlib/Data/Set/Density.lean`
at the same commit.

*References:*
- [erdosproblems.com/418](https://www.erdosproblems.com/418)
- [BrSc95] Browkin, J. and Schinzel, A., On integers not of the form {$n-\phi(n)$}. Colloq. Math.
  (1995), 55-58.
- [Er73b] Erdős, P., \"Über die Zahlen der Form $\sigma (n)-n$ und $n-\phi(n)$. Elem. Math.
  (1973), 83-86.

## Proof outline

* `soln`: if `n - φ n = 2^(k+1)·M` (`M = 509203`, prime) then `n = 2^a·u` with `u` odd and
  `n - φ n = 2^(a-1)(2u - φ u)`, so `2u - φ u = 2^i·M`. A prime power `u = p^b` gives
  `p^(b-1)(p+1) = 2^i·M`: for `b = 1`, `p = 2^i·M - 1`, which is composite by the Riesel covering
  `{3, 5, 7, 13, 17, 241}` with period 24 (`riesel`); for `b ≥ 2`, `p = M` and `M + 1` would be a
  power of two. Otherwise `4 ∣ φ u`, which forces `2u - φ u = 2M` (`no_odd_solution`): then `u` is
  squarefree and below `2M`; with `p` its largest prime and `w = u / p`, `p(2w - φ w) = 2M - φ w`
  and `w · P(w) < 2M`. A kernel-checked depth-first search over the products `w` of increasing
  odd primes below `1010` with `w · P(w) < 2M` (`dfs_cand`, `decide +kernel`) shows that the forced
  `p` is never an integer prime.
* `sigma`: count `m < x` with `m ≡ 6 (mod 12)`. If `m = s(n)` (`s = σ - id`) then (`classify`)
  either `n ≡ 2 (mod 4)`, where `σ(n) = 3σ(n/2)` forces `6 ∣ n`, so `s(n) ≥ n`, and
  `s(n) ≥ 7n/5` when `30 ∣ n`; or `4 ∣ n`, where `σ(n) ≡ 2 (mod 4)` forces
  `n ∈ {c t², c q t²}` (`c ∈ {1, 2}`, `q` prime); or `n` is an odd square `k²` with `k` prime
  (`s = k + 1`) or `k³ < x²`. The first case has at most `(11/140)x + O(1)` preimages against
  `x/12` targets; the rest are `o(x)` (Mathlib's Chebyshev bound for primes, a tail sum for
  `t > T`). Hence at least `x/560` untouchables below `x` for large `x`.
-/

@[expose] public section

open scoped ArithmeticFunction.sigma Nat
namespace Nat

/-- A natural number $m$ is untouchable when no $n : \mathbb{N}$ satisfies
$\sum_{d \in \mathrm{properDivisors}(n)} d = m$. Both $n = 0$ and $n = 1$ have proper-divisor sum
$0$, so $0$ is automatically excluded from `IsUntouchable`. -/
def IsUntouchable (m : ℕ) : Prop :=
  ¬ ∃ n : ℕ, ∑ d ∈ n.properDivisors, d = m

end Nat

namespace Set

open Filter

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set


namespace Erdos418

/-- The Browkin–Schinzel constant. -/
def bsM : ℕ := 509203

lemma bsM_prime : bsM.Prime := by unfold bsM; norm_num

/-! ### The Riesel covering -/

/-- The covering set `{3, 5, 7, 13, 17, 241}`. -/
def coverSet : List ℕ := [3, 5, 7, 13, 17, 241]

lemma cover_residues : ∀ r < 24, ∃ d ∈ coverSet, (2 ^ r * bsM) % d = 1 := by
  unfold coverSet bsM; decide

lemma cover_period : ∀ d ∈ coverSet, 2 ^ 24 % d = 1 := by
  unfold coverSet; decide

lemma cover_le : ∀ d ∈ coverSet, 2 ≤ d ∧ d ≤ 241 := by
  unfold coverSet; decide

/-- `509203` is a Riesel number: `2 ^ i * 509203 - 1` is never prime for `i ≥ 1`. -/
theorem riesel (i : ℕ) (hi : 1 ≤ i) : ¬ (2 ^ i * bsM - 1).Prime := by
  intro hp
  obtain ⟨d, hd, hdr⟩ := cover_residues (i % 24) (Nat.mod_lt _ (by norm_num))
  have hper := cover_period d hd
  obtain ⟨hd2, hd241⟩ := cover_le d hd
  have hmod : (2 ^ i * bsM) % d = 1 := by
    have : 2 ^ i = (2 ^ 24) ^ (i / 24) * 2 ^ (i % 24) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [this, mul_assoc, Nat.mul_mod, Nat.pow_mod, hper, one_pow, Nat.one_mod_eq_one.mpr (by omega),
      one_mul, Nat.mod_mod, hdr]
  have hpos : 1 ≤ 2 ^ i * bsM := Nat.one_le_iff_ne_zero.mpr (by unfold bsM; positivity)
  have hdvd : d ∣ 2 ^ i * bsM - 1 := by
    have := Nat.div_add_mod (2 ^ i * bsM) d
    rw [hmod] at this
    exact ⟨2 ^ i * bsM / d, by omega⟩
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
  · omega
  · have : 2 ≤ 2 ^ i := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    have : 2 * bsM ≤ 2 ^ i * bsM := Nat.mul_le_mul_right _ this
    unfold bsM at *
    omega

/-! ### The finite search -/

/-- `p` has a proper divisor `d` with `2 ≤ d < 30`. -/
def hasSmallDiv (p : ℕ) : Bool :=
  (List.range 30).any fun d => 2 ≤ d && d < p && p % d == 0

lemma not_prime_of_hasSmallDiv {p : ℕ} (h : hasSmallDiv p = true) : ¬ p.Prime := by
  intro hp
  simp only [hasSmallDiv, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨d, -, ⟨h2, hlt⟩, hmod⟩ := h
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

/-- A node `(w, f)` of the search, with `f = φ w`, is refuted when the forced largest prime
`p = (2M - f) / (2w - f)` is not an integer or has a small proper divisor. -/
def node (w f : ℕ) : Bool :=
  !((2 * bsM - f) % (2 * w - f) == 0) || hasSmallDiv ((2 * bsM - f) / (2 * w - f))

/-- Odd numbers in `[3, 1010)` with no divisor in `[2, 30)`: these include all odd primes
below `1010`. -/
def cand : List ℕ :=
  (List.range 1010).filter fun q => q % 2 == 1 && 3 ≤ q && !hasSmallDiv q

/-- Depth-first search over increasing chains of candidates, pruned by `w * q * q < 2M`. -/
def dfs : ℕ → ℕ → List ℕ → Bool
  | w, f, [] => node w f
  | w, f, q :: qs =>
    if w * q * q < 2 * bsM then dfs (w * q) (f * (q - 1)) qs && dfs w f qs else node w f

set_option maxRecDepth 100000 in
lemma dfs_cand : dfs 1 1 cand = true := by decide +kernel

lemma dfs_sound : ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ q ∈ l, 1 ≤ q) →
    ∀ w f, dfs w f l = true → ∀ s : List ℕ, s.Sublist l → (∀ x ∈ s, w * s.prod * x < 2 * bsM) →
      node (w * s.prod) (f * (s.map (· - 1)).prod) = true := by
  intro l
  induction l with
  | nil =>
    intro _ _ w f h s hs _
    rw [List.sublist_nil] at hs
    subst hs
    simpa [dfs] using h
  | cons q qs ih =>
    intro hpw hpos w f h s hs hlt
    rw [List.pairwise_cons] at hpw
    have hpos' : ∀ x ∈ qs, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    simp only [dfs] at h
    split_ifs at h with hq
    · rw [Bool.and_eq_true] at h
      cases hs with
      | cons _ hs' => exact ih hpw.2 hpos' w f h.2 s hs' hlt
      | cons_cons _ hs' =>
        rename_i s'
        have := ih hpw.2 hpos' (w * q) (f * (q - 1)) h.1 s' hs' (by
          intro x hx
          have := hlt x (List.mem_cons_of_mem _ hx)
          simp only [List.prod_cons] at this
          calc w * q * s'.prod * x = w * (q * s'.prod) * x := by ring
            _ < 2 * bsM := this)
        simpa [List.prod_cons, mul_assoc] using this
    · -- pruned: then `s` must be empty
      cases s with
      | nil => simpa using h
      | cons x xs =>
        exfalso
        have hx : x ∈ q :: qs := hs.subset (List.mem_cons_self)
        have hqx : q ≤ x := by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact (hpw.1 x hx).le
        have hprod : x ≤ (x :: xs).prod := by
          rw [List.prod_cons]
          have : 1 ≤ xs.prod := by
            apply Nat.one_le_iff_ne_zero.mpr
            rw [Ne, List.prod_eq_zero_iff]
            intro h0
            have := hpos 0 (hs.subset (List.mem_cons_of_mem _ h0))
            omega
          exact Nat.le_mul_of_pos_right _ this
        have := hlt x List.mem_cons_self
        have : w * q * q ≤ w * (x :: xs).prod * x :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqx.trans hprod)) hqx
        omega

lemma mem_cand {q : ℕ} (hq : q.Prime) (hodd : Odd q) (hlt : q < 1010) : q ∈ cand := by
  simp only [cand, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨hlt, ⟨Nat.odd_iff.mp hodd, ?_⟩, ?_⟩
  · have := hq.two_le
    rcases hodd with ⟨k, rfl⟩
    omega
  · cases h : hasSmallDiv q
    · rfl
    · exact absurd hq (not_prime_of_hasSmallDiv h)

lemma cand_pairwise : cand.Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

lemma cand_pos : ∀ q ∈ cand, 1 ≤ q := by
  intro q hq
  simp only [cand, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hq
  omega

/-- `φ` of a product of distinct primes. -/
lemma totient_prod_primes : ∀ (l : List ℕ), l.Nodup → (∀ q ∈ l, q.Prime) →
    φ l.prod = (l.map (· - 1)).prod := by
  intro l
  induction l with
  | nil => simp
  | cons q qs ih =>
    intro hnd hpr
    rw [List.nodup_cons] at hnd
    have hq := hpr q List.mem_cons_self
    have hcop : Nat.Coprime q qs.prod := by
      rw [Nat.Coprime, Nat.coprime_list_prod_right_iff.mpr]
      intro r hr
      exact (Nat.coprime_primes hq (hpr r (List.mem_cons_of_mem _ hr))).mpr
        (fun h => hnd.1 (h ▸ hr))
    rw [List.prod_cons, Nat.totient_mul hcop, Nat.totient_prime hq,
      ih hnd.2 (fun r hr => hpr r (List.mem_cons_of_mem _ hr))]
    simp

/-- No odd `u` satisfies `2u - φ(u) = 2 · 509203`. -/
theorem no_odd_solution (u : ℕ) (hu : Odd u) (h : 2 * u - φ u = 2 * bsM) : False := by
  have hu0 : u ≠ 0 := by rintro rfl; simp [bsM] at h
  have hφ : φ u ≤ u := Nat.totient_le u
  have hlt : u < 2 * bsM := by
    rcases hu with ⟨k, rfl⟩
    have : φ (2 * k + 1) ≥ 1 := Nat.totient_pos.mpr (by omega)
    unfold bsM at *; omega
  -- squarefree
  have hsq : Squarefree u := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq ⟨c, hc⟩
    have hqu : q ∣ u := ⟨q * c, by rw [hc]; ring⟩
    have hqφ : q ∣ φ u := by
      have : u = q * (q * c) := by rw [hc]; ring
      rw [this, Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_right q c)]
      exact dvd_mul_right _ _
    have h2M : q ∣ 2 * bsM := h ▸ Nat.dvd_sub (dvd_mul_of_dvd_right hqu 2) hqφ
    have hqodd : ¬ q ∣ 2 := by
      intro h2
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
      subst this
      exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hqu)
    have hqM : q = bsM := (Nat.prime_dvd_prime_iff_eq hq bsM_prime).mp
      ((Nat.Prime.dvd_mul hq).mp h2M |>.resolve_left hqodd)
    subst hqM
    have : bsM * bsM ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) ⟨c, hc⟩
    unfold bsM at *; omega
  set L := u.primeFactorsList with hL
  have hnd : L.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hu0).mp hsq
  have hLprod : L.prod = u := Nat.prod_primeFactorsList hu0
  have hLpr : ∀ q ∈ L, q.Prime := fun q hq => Nat.prime_of_mem_primeFactorsList hq
  have hLodd : ∀ q ∈ L, Odd q := by
    intro q hq
    have hqu : q ∣ u := Nat.dvd_of_mem_primeFactorsList hq
    exact Odd.of_dvd_nat hu hqu
  have hLne : L ≠ [] := by
    intro h0
    rw [h0, List.prod_nil] at hLprod
    subst hLprod
    simp [bsM] at h
  have hsorted : L.Pairwise (· < ·) := by
    have h1 := (Nat.primeFactorsList_sorted u).pairwise
    exact (h1.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  set p := L.getLast hLne with hp
  set s := L.dropLast with hs
  have hsp : s ++ [p] = L := List.dropLast_append_getLast hLne
  have hspw : (s ++ [p]).Pairwise (· < ·) := hsp ▸ hsorted
  rw [List.pairwise_append] at hspw
  have hs_lt_p : ∀ x ∈ s, x < p := fun x hx => hspw.2.2 x hx p List.mem_cons_self
  have hsmem : ∀ x ∈ s, x ∈ L := fun x hx => hsp ▸ List.mem_append_left _ hx
  have hpmem : p ∈ L := List.getLast_mem hLne
  have hpp : p.Prime := hLpr p hpmem
  have hu_eq : u = s.prod * p := by rw [← hLprod, ← hsp, List.prod_append]; simp
  have hspos : 0 < s.prod := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, zero_mul] at hu_eq
    exact hu0 hu_eq
  -- the search applies to `s`
  have hsnd : s.Nodup := List.Nodup.sublist (List.sublist_append_left s [p]) (hsp ▸ hnd)
  have hsub : s.Sublist cand := by
    refine List.sublist_of_subperm_of_pairwise (List.subperm_of_subset hsnd ?_) hspw.1
      cand_pairwise
    intro x hx
    have hxL := hsmem x hx
    apply mem_cand (hLpr x hxL) (hLodd x hxL)
    have h1 : x * x < x * p := Nat.mul_lt_mul_of_pos_left (hs_lt_p x hx) (hLpr x hxL).pos
    have h2 : x * p ≤ u := by
      rw [hu_eq]
      exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hspos (List.dvd_prod hx))
    unfold bsM at hlt
    nlinarith
  have hnode := dfs_sound cand cand_pairwise cand_pos 1 1 dfs_cand s hsub (by
    intro x hx
    rw [one_mul]
    calc s.prod * x < s.prod * p := Nat.mul_lt_mul_of_pos_left (hs_lt_p x hx) hspos
      _ = u := hu_eq.symm
      _ < 2 * bsM := hlt)
  rw [one_mul, one_mul] at hnode
  -- identify `f` with `φ (s.prod)` and compute `φ u`
  set w := s.prod with hw
  set f := (s.map (· - 1)).prod with hf
  have hfw : f = φ w := (totient_prod_primes s hsnd (fun x hx => hLpr x (hsmem x hx))).symm
  have hφu : φ u = f * (p - 1) := by
    rw [← hLprod, ← hsp, totient_prod_primes _ (hsp ▸ hnd) (fun x hx => hLpr x (hsp ▸ hx))]
    simp [List.prod_append, hf]
  have hfle : f ≤ w := hfw ▸ Nat.totient_le w
  -- the forced value of `p`
  have hp1 : 1 ≤ p := hpp.one_lt.le
  obtain ⟨e, he⟩ : ∃ e, 2 * w = f + e := ⟨2 * w - f, by omega⟩
  obtain ⟨P, hP⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
  have key : 2 * bsM - f = p * (2 * w - f) := by
    rw [hφu, hu_eq] at h
    have h' : 2 * (w * p) - f * (p - 1) = 2 * bsM := h
    rw [hP, Nat.add_sub_cancel] at h'
    rw [hP]
    have hexp : 2 * (w * (P + 1)) = (f + e) * (P + 1) := by rw [← he]; ring
    have : f * P ≤ 2 * (w * (P + 1)) := by rw [hexp]; nlinarith
    have h'' : 2 * bsM + f * P = (f + e) * (P + 1) := by omega
    have hdiff : 2 * w - f = e := by omega
    rw [hdiff]
    have h3 : 2 * bsM = f + e * (P + 1) := by
      have : (f + e) * (P + 1) = f * P + (f + e * (P + 1)) := by ring
      omega
    rw [h3, mul_comm]
    omega
  have hden : 0 < 2 * w - f := by
    have : 0 < w := hspos
    omega
  simp only [node, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hnode
  rcases hnode with h1 | h1
  · apply h1
    rw [key, Nat.mul_mod_left]
  · rw [key, Nat.mul_div_cancel _ hden] at h1
    exact not_prime_of_hasSmallDiv h1 hpp

lemma pow_two_cancel {c d g : ℕ} (h : 2 ^ c * g = 2 ^ d * bsM) : ∃ i, g = 2 ^ i * bsM := by
  rcases le_or_gt c d with hcd | hcd
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hcd
    refine ⟨i, ?_⟩
    rw [pow_add, mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hcd
    rw [pow_add, pow_add, mul_assoc, mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
    have : 2 ∣ bsM := ⟨2 ^ j * g, by rw [← h']; ring⟩
    simp [bsM] at this

lemma ne_two_pow_of_bsM_succ (j : ℕ) : bsM + 1 ≠ 2 ^ j := by
  intro h
  rcases le_or_gt j 18 with hj | hj
  · have : 2 ^ j ≤ 2 ^ 18 := Nat.pow_le_pow_right (by norm_num) hj
    unfold bsM at h; omega
  · have : 2 ^ 19 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    unfold bsM at h; omega

/-- **Browkin–Schinzel.** `2 ^ (k + 1) · 509203` is never of the form `n - φ n`. -/
theorem not_cototient (k n : ℕ) (h : n - φ n = 2 ^ (k + 1) * bsM) : False := by
  have hRpos : 0 < 2 ^ (k + 1) * bsM := by unfold bsM; positivity
  have hReven : 2 ∣ 2 ^ (k + 1) * bsM := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  rcases Nat.even_or_odd n with he | ho
  · rcases eq_or_ne n 0 with rfl | hn0
    · rw [Nat.totient_zero] at h; omega
    obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
    have ha : a ≠ 0 := by
      rintro rfl
      simp only [pow_zero, one_mul] at he
      exact (Nat.not_even_iff_odd.mpr hu) he
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have hcop : Nat.Coprime (2 ^ a) u :=
      Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hu)
    have hφ : φ (2 ^ a * u) = 2 ^ (a - 1) * φ u := by
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (Nat.pos_of_ne_zero ha)]
      simp
    have hφu : φ u ≤ u := Nat.totient_le u
    have hsplit : 2 ^ a * u - φ (2 ^ a * u) = 2 ^ (a - 1) * (2 * u - φ u) := by
      rw [hφ, Nat.mul_sub]
      congr 1
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)]
    rw [hsplit] at h
    obtain ⟨i, hg⟩ := pow_two_cancel h
    -- `g = 2u - φ u = 2^i · M`
    rcases eq_or_ne u 1 with rfl | hu1
    · simp at hg
      have : bsM ∣ 1 := ⟨2 ^ i, by rw [hg]; ring⟩
      simp [bsM] at this
    set p := u.minFac with hp
    have hpp : p.Prime := Nat.minFac_prime hu1
    have hpu : p ∣ u := Nat.minFac_dvd u
    have hpodd : Odd p := Odd.of_dvd_nat hu hpu
    have hp3 : 3 ≤ p := by
      have := hpp.two_le
      rcases hpodd with ⟨t, ht⟩
      omega
    obtain ⟨b, r, hpr, hur⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu0 p hpp.one_lt.ne'
    have hb : b ≠ 0 := by
      rintro rfl
      simp only [pow_zero, one_mul] at hur
      exact hpr (hur ▸ hpu)
    have hr0 : r ≠ 0 := by rintro rfl; simp at hur; exact hu0 hur
    rcases eq_or_ne r 1 with rfl | hr1
    · -- `u` is a prime power
      rw [mul_one] at hur
      have hφpb : φ u = p ^ (b - 1) * (p - 1) := by
        rw [hur, Nat.totient_prime_pow hpp (Nat.pos_of_ne_zero hb)]
      have hpb : p ^ b = p ^ (b - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hb)]
      have hgval : 2 * u - φ u = p ^ (b - 1) * (p + 1) := by
        rw [hφpb, hur, hpb]
        have hsum : p ^ (b - 1) * (p + 1) + p ^ (b - 1) * (p - 1) = 2 * (p ^ (b - 1) * p) := by
          rw [← Nat.mul_add, show p + 1 + (p - 1) = 2 * p by omega]; ring
        omega
      rw [hgval] at hg
      rcases eq_or_ne b 1 with rfl | hb1
      · simp only [Nat.sub_self, pow_zero, one_mul] at hg
        rcases eq_or_ne i 0 with rfl | hi
        · simp only [pow_zero, one_mul] at hg
          rcases hpodd with ⟨t, ht⟩
          unfold bsM at hg
          omega
        · apply riesel i (Nat.one_le_iff_ne_zero.mpr hi)
          have : p = 2 ^ i * bsM - 1 := by omega
          rw [← this]
          exact hpp
      · -- `b ≥ 2`: then `p = M` and `M + 1` would be a power of two
        have hpdvd : p ∣ 2 ^ i * bsM := by
          rw [← hg]
          apply dvd_mul_of_dvd_left
          exact dvd_pow_self p (by omega)
        have hp2 : Nat.Coprime p (2 ^ i) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_primes hpp Nat.prime_two).mpr (by omega))
        have hpM : p = bsM :=
          (Nat.prime_dvd_prime_iff_eq hpp bsM_prime).mp (hp2.dvd_of_dvd_mul_left hpdvd)
        rw [hpM] at hg
        obtain ⟨c, hc⟩ : ∃ c, b - 1 = c + 1 := ⟨b - 2, by omega⟩
        rw [hc, pow_succ] at hg
        have hg' : bsM * (bsM ^ c * (bsM + 1)) = bsM * 2 ^ i := by
          rw [mul_comm bsM (2 ^ i), ← hg]; ring
        have hg'' := Nat.eq_of_mul_eq_mul_left (by unfold bsM; norm_num) hg'
        have hdvd : bsM + 1 ∣ 2 ^ i := ⟨bsM ^ c, by rw [← hg'']; ring⟩
        obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
        exact ne_two_pow_of_bsM_succ j hj
    · -- at least two distinct prime factors: `4 ∣ φ u`
      have hcop' : Nat.Coprime (p ^ b) r :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpr)
      have hrodd : Odd r := Odd.of_dvd_nat hu ⟨p ^ b, by rw [hur]; ring⟩
      have hr3 : 2 < r := by
        rcases hrodd with ⟨t, ht⟩
        omega
      have hpb2 : 2 < p ^ b := by
        calc 2 < p := by omega
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ b := Nat.pow_le_pow_right hpp.pos (Nat.one_le_iff_ne_zero.mpr hb)
      have h4 : 4 ∣ φ u := by
        rw [hur, Nat.totient_mul hcop']
        obtain ⟨x, hx⟩ := Nat.totient_even hpb2
        obtain ⟨y, hy⟩ := Nat.totient_even hr3
        exact ⟨x * y, by rw [hx, hy]; ring⟩
      obtain ⟨t, ht⟩ := h4
      rcases hu with ⟨v, hv⟩
      have hi1 : i = 1 := by
        rcases i with _ | _ | i
        · simp only [pow_zero, one_mul] at hg
          unfold bsM at hg
          omega
        · rfl
        · have : 2 * u - φ u = 4 * (2 ^ i * bsM) := by rw [hg]; ring
          omega
      subst hi1
      exact no_odd_solution u ⟨v, hv⟩ (by rw [hg]; ring)
  · rcases eq_or_ne n 1 with rfl | hn1
    · rw [Nat.totient_one] at h; omega
    have hn2 : 2 < n := by
      rcases ho with ⟨t, ht⟩
      omega
    obtain ⟨t, ht⟩ := Nat.totient_even hn2
    have hle : φ n ≤ n := Nat.totient_le n
    obtain ⟨x, hx⟩ := hReven
    rcases ho with ⟨s, hs⟩
    omega

/--
A solution to erdos_418 was shown by Browkin and Schinzel [BrSc95] by showing that any integer of
the form $2^(k + 1)\cdot 509203$ is not of the form $n - \phi(n)$.
-/
theorem erdos_418.variants.soln :
    { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ := by
  rintro m ⟨k, rfl⟩ ⟨n, hn⟩
  exact not_cototient k n hn


/-- Proper-divisor sum `s(n) = σ(n) - n`. -/
def sd (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

lemma sd_add_self (n : ℕ) : sd n + n = σ 1 n := by
  rw [sd, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]

/-- `σ(d) · k ≤ σ(d · k)`. -/
lemma sigma_mul_le (d k : ℕ) : σ 1 d * k ≤ σ 1 (d * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, Finset.sum_mul]
  have hinj : Set.InjOn (fun e => e * k) (d.divisors : Set ℕ) := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right hk h
  have himg : ∑ i ∈ d.divisors, i * k = ∑ y ∈ d.divisors.image (· * k), y :=
    (Finset.sum_image (f := fun y => y) (fun a ha b hb h => hinj ha hb h)).symm
  rw [himg]
  apply Finset.sum_le_sum_of_subset
  intro y hy
  simp only [Finset.mem_image, Nat.mem_divisors] at hy ⊢
  obtain ⟨e, ⟨he, -⟩, rfl⟩ := hy
  exact ⟨Nat.mul_dvd_mul_right he k, by positivity⟩

lemma sigma_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (hodd : Odd p) (e : ℕ) :
    σ 1 (p ^ e) % 2 = (e + 1) % 2 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hpk : ∀ k, p ^ k % 2 = 1 := fun k => Nat.odd_iff.mp (hodd.pow)
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hpk]
    omega

lemma sigma_two_pow_odd (a : ℕ) : σ 1 (2 ^ a) % 2 = 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow_succ, Nat.mul_mod_left]

lemma sigma_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) : σ 1 (a * b) = σ 1 a * σ 1 b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

/-- For odd `u`, `σ(u)` odd forces `u` to be a square. -/
lemma isSquare_of_sigma_odd : ∀ u : ℕ, Odd u → σ 1 u % 2 = 1 → IsSquare u := by
  intro u
  induction u using Nat.recOnPrimeCoprime with
  | zero => intro h; simp at h
  | prime_pow p n hp =>
    intro hu hs
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, by simp⟩
    have hpo : Odd p := Odd.of_dvd_nat hu (dvd_pow_self p hn.ne')
    rw [sigma_prime_pow_mod_two hp hpo] at hs
    obtain ⟨m, rfl⟩ : Even n := by rw [Nat.even_iff]; omega
    exact ⟨p ^ m, by ring⟩
  | coprime a b _ _ hab iha ihb =>
    intro hu hs
    rw [Nat.odd_mul] at hu
    rw [sigma_mul_coprime hab, Nat.mul_mod] at hs
    have ha : σ 1 a % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (σ 1 a) with h | h <;> simp_all
    have hb : σ 1 b % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (σ 1 b) with h | h <;> simp_all
    exact (iha hu.1 ha).mul (ihb hu.2 hb)

/-- Numbers of the form `q · t²` with `q` prime. -/
def IsPrimeTimesSquare (u : ℕ) : Prop := ∃ q t, q.Prime ∧ u = q * t ^ 2

/-- For odd `u`, `4 ∤ σ(u)` forces `u = t²` or `u = q t²`. -/
lemma sq_or_primeSq_of_not_four_dvd :
    ∀ u : ℕ, Odd u → ¬ 4 ∣ σ 1 u → IsSquare u ∨ IsPrimeTimesSquare u := by
  intro u
  induction u using Nat.recOnPrimeCoprime with
  | zero => intro h; simp at h
  | prime_pow p n hp =>
    intro _ _
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl ⟨p ^ m, by ring⟩
    · exact Or.inr ⟨p, p ^ m, hp, by ring⟩
  | coprime a b _ _ hab iha ihb =>
    intro hu hs
    rw [Nat.odd_mul] at hu
    rw [sigma_mul_coprime hab] at hs
    have h4 : ∀ x y : ℕ, x % 2 = 0 → y % 2 = 0 → 4 ∣ x * y := by
      intro x y hx hy
      obtain ⟨x', rfl⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx
      obtain ⟨y', rfl⟩ : 2 ∣ y := Nat.dvd_of_mod_eq_zero hy
      exact ⟨x' * y', by ring⟩
    rcases Nat.mod_two_eq_zero_or_one (σ 1 a) with ha | ha
    · rcases Nat.mod_two_eq_zero_or_one (σ 1 b) with hb | hb
      · exact absurd (h4 _ _ ha hb) hs
      · obtain ⟨s, rfl⟩ := isSquare_of_sigma_odd b hu.2 hb
        have ha4 : ¬ 4 ∣ σ 1 a := fun h => hs (dvd_mul_of_dvd_left h _)
        rcases iha hu.1 ha4 with ⟨r, rfl⟩ | ⟨q, t, hq, rfl⟩
        · exact Or.inl ⟨r * s, by ring⟩
        · exact Or.inr ⟨q, t * s, hq, by ring⟩
    · obtain ⟨r, rfl⟩ := isSquare_of_sigma_odd a hu.1 ha
      have hb4 : ¬ 4 ∣ σ 1 b := fun h => hs (dvd_mul_of_dvd_right h _)
      rcases ihb hu.2 hb4 with ⟨s, rfl⟩ | ⟨q, t, hq, rfl⟩
      · exact Or.inl ⟨r * s, by ring⟩
      · exact Or.inr ⟨q, r * t, hq, by ring⟩

lemma sigma_six : σ 1 6 = 12 := by decide
lemma sigma_thirty : σ 1 30 = 72 := by decide
lemma sigma_four : σ 1 4 = 7 := by decide
lemma sigma_two : σ 1 2 = 3 := by decide

lemma sd_zero : sd 0 = 0 := by simp [sd]
lemma sd_one : sd 1 = 0 := by simp [sd]

lemma sd_prime_sq {p : ℕ} (hp : p.Prime) : sd (p ^ 2) = p + 1 := by
  have h := sd_add_self (p ^ 2)
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h
  simp [Finset.sum_range_succ] at h
  linarith

/-- The rare shapes `c t²` and `c q t²`, `c ∈ {1, 2}`, `q` prime. -/
def IsRare (n : ℕ) : Prop :=
  ∃ c t, (c = 1 ∨ c = 2) ∧ (n = c * t ^ 2 ∨ ∃ q, q.Prime ∧ n = c * q * t ^ 2)

lemma two_pow_eq (a : ℕ) : ∃ c, (c = 1 ∨ c = 2) ∧ 2 ^ a = c * (2 ^ (a / 2)) ^ 2 := by
  rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [show (m + m) / 2 = m by omega]; ring
  · refine ⟨2, Or.inr rfl, ?_⟩
    rw [show (2 * m + 1) / 2 = m by omega]; ring

/-- Where a preimage of an `m ≡ 6 (mod 12)` with `m < x` can lie. -/
lemma classify (n x : ℕ) (h12 : sd n % 12 = 6) (hx : sd n < x) :
    (n < x ∧ (n % 60 = 6 ∨ n % 60 = 18 ∨ n % 60 = 42 ∨ n % 60 = 54)) ∨
    (7 * n < 5 * x ∧ n % 60 = 30) ∨
    (n < 2 * x ∧ IsRare n) ∨
    (∃ q, q.Prime ∧ q < x ∧ n = q ^ 2) ∨
    (∃ k, k ^ 3 < x ^ 2 ∧ n = k ^ 2) := by
  have hσ := sd_add_self n
  rcases Nat.even_or_odd n with he | ho
  · rcases eq_or_ne n 0 with rfl | hn0
    · rw [sd_zero] at h12; omega
    obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
    have ha : a ≠ 0 := by
      rintro rfl
      simp only [pow_zero, one_mul] at he
      exact (Nat.not_even_iff_odd.mpr hu) he
    have hcop : Nat.Coprime (2 ^ a) u :=
      Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hu)
    have hσ0 := hσ
    rw [sigma_mul_coprime hcop] at hσ
    have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu
    rcases eq_or_ne a 1 with rfl | ha1
    · rw [pow_one, sigma_two] at hσ
      rw [pow_one] at *
      -- `3 ∣ n`, so `6 ∣ n`
      have hu3 : u % 3 = 0 := by omega
      obtain ⟨c, hc⟩ : 6 ∣ 2 * u := ⟨u / 3, by omega⟩
      have h6 := sigma_mul_le 6 c
      rw [sigma_six, ← hc] at h6
      by_cases h5 : 5 ∣ 2 * u
      · obtain ⟨c', hc'⟩ : 30 ∣ 2 * u := ⟨u / 15, by omega⟩
        have h30 := sigma_mul_le 30 c'
        rw [sigma_thirty, ← hc'] at h30
        right; left
        constructor <;> omega
      · left
        constructor <;> omega
    · -- `a ≥ 2`
      right; right; left
      have h4a : 4 ∣ 2 ^ a := by
        obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
        exact ⟨2 ^ b, by ring⟩
      obtain ⟨c, hc⟩ : 4 ∣ 2 ^ a * u := dvd_mul_of_dvd_left h4a u
      have h7 := sigma_mul_le 4 c
      rw [sigma_four, ← hc] at h7
      refine ⟨by omega, ?_⟩
      have hσu : ¬ 4 ∣ σ 1 u := by
        intro h
        obtain ⟨y, hy⟩ := h
        rw [hy, show σ 1 (2 ^ a) * (4 * y) = 4 * (σ 1 (2 ^ a) * y) by ring] at hσ
        omega
      obtain ⟨c0, hc0, h2a⟩ := two_pow_eq a
      rcases sq_or_primeSq_of_not_four_dvd u hu hσu with ⟨r, rfl⟩ | ⟨q, t, hq, rfl⟩
      · exact ⟨c0, 2 ^ (a / 2) * r, hc0, Or.inl (by rw [h2a]; ring)⟩
      · exact ⟨c0, 2 ^ (a / 2) * t, hc0, Or.inr ⟨q, hq, by rw [h2a]; ring⟩⟩
  · -- odd `n`: must be an odd square
    have hσodd : σ 1 n % 2 = 1 := by
      have := Nat.odd_iff.mp ho
      omega
    obtain ⟨k, hk⟩ := isSquare_of_sigma_odd n ho hσodd
    have hk2 : n = k ^ 2 := by rw [hk]; ring
    rcases Nat.lt_or_ge k 2 with hk1 | hk1
    · interval_cases k
      · simp at hk; subst hk; simp at ho
      · simp at hk; subst hk; rw [sd_one] at h12; omega
    by_cases hkp : k.Prime
    · right; right; right; left
      rw [hk2, sd_prime_sq hkp] at hx
      exact ⟨k, hkp, by omega, hk2⟩
    · right; right; right; right
      refine ⟨k, ?_, hk2⟩
      set q := k.minFac with hq
      have hqd : q ∣ k := Nat.minFac_dvd k
      obtain ⟨j, hj⟩ := hqd
      have hq2 : 2 ≤ q := (Nat.minFac_prime (by omega)).two_le
      have hj2 : 2 ≤ j := by
        by_contra hcon
        interval_cases j
        · omega
        · rw [mul_one] at hj
          exact hkp (hj ▸ Nat.minFac_prime (by omega))
      have hqj : q ≤ j := Nat.minFac_le_of_dvd hj2 ⟨q, by rw [hj]; ring⟩
      have hmem : k * j ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors, hk2]
        refine ⟨⟨q, by rw [hj]; ring⟩, ?_⟩
        rw [hj]
        have : j < q * j := by nlinarith
        nlinarith
      have hle : k * j ≤ sd n := Finset.single_le_sum (f := fun d => d) (by simp) hmem
      have h3 : k ^ 3 ≤ (k * j) ^ 2 := by
        rw [hj]
        have : q * (q * j) ^ 3 ≤ q * (q * j * j) ^ 2 := by
          have : (q * j) ^ 3 * q ≤ (q * j * j) ^ 2 * q := by
            have e1 : (q * j) ^ 3 * q = q ^ 4 * j ^ 3 := by ring
            have e2 : (q * j * j) ^ 2 * q = q ^ 3 * j ^ 4 := by ring
            rw [e1, e2]
            have : q ^ 4 * j ^ 3 = q ^ 3 * j ^ 3 * q := by ring
            have : q ^ 3 * j ^ 4 = q ^ 3 * j ^ 3 * j := by ring
            nlinarith [Nat.mul_le_mul_left (q ^ 3 * j ^ 3) hqj]
          linarith
        exact Nat.le_of_mul_le_mul_left this (by omega)
      calc k ^ 3 ≤ (k * j) ^ 2 := h3
        _ ≤ (sd n) ^ 2 := Nat.pow_le_pow_left hle 2
        _ < x ^ 2 := Nat.pow_lt_pow_left hx (by norm_num)

/-! ### Counting -/

open Finset

lemma card_mod_class (x r v : ℕ) :
    ((range x).filter (fun n => n % r = v)).card ≤ x / r + 1 := by
  calc ((range x).filter (fun n => n % r = v)).card ≤ (range (x / r + 1)).card := by
        apply card_le_card_of_injOn (fun n => n / r)
        · intro n hn
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hn ⊢
          have := Nat.div_le_div_right (c := r) hn.1.le
          omega
        · intro a ha b hb hab
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb
          simp only at hab
          rw [← Nat.div_add_mod a r, ← Nat.div_add_mod b r, hab, ha.2, hb.2]
    _ = x / r + 1 := card_range _

lemma primes_card_le (X : ℕ) : ((range X).filter Nat.Prime).card ≤ Nat.primeCounting X := by
  rw [← Nat.count_eq_card_filter_range, Nat.primeCounting]
  exact Nat.count_monotone _ (Nat.le_succ X)

lemma primes_small {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ X ≥ N, (((range X).filter Nat.Prime).card : ℝ) ≤ ε * X := by
  have h1 := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have h2 : ∀ᶠ y : ℝ in Filter.atTop, (Real.log 4 + 1) / ε ≤ Real.log y :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h3 : ∀ᶠ y : ℝ in Filter.atTop, (1 : ℝ) < y := Filter.eventually_gt_atTop 1
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨⌈Y⌉₊, fun X hX => ?_⟩
  have hXY : Y ≤ (X : ℝ) := (Nat.le_ceil Y).trans (by exact_mod_cast hX)
  obtain ⟨hπ, hlog, hX1⟩ := hY X hXY
  rw [Nat.floor_natCast] at hπ
  have hlogpos : 0 < Real.log X := Real.log_pos hX1
  have hc : ((range X).filter Nat.Prime).card ≤ Nat.primeCounting X := primes_card_le X
  calc (((range X).filter Nat.Prime).card : ℝ) ≤ Nat.primeCounting X := by exact_mod_cast hc
    _ ≤ (Real.log 4 + 1) * X / Real.log X := hπ
    _ ≤ ε * X := by
      rw [div_le_iff₀ hlogpos]
      have : Real.log 4 + 1 ≤ ε * Real.log X := by
        rwa [div_le_iff₀ hε, mul_comm] at hlog
      have hX0 : (0 : ℝ) ≤ X := by positivity
      nlinarith

lemma cubes_small {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x ≥ N, (((range x).filter (fun k => k ^ 3 < x ^ 2)).card : ℝ) ≤ ε * x := by
  set M : ℕ := ⌈2 / ε⌉₊ + 1 with hM
  have hM1 : 1 ≤ M := by omega
  have hMε : 2 / ε ≤ M := by
    have := Nat.le_ceil (2 / ε)
    rw [hM]; push_cast; linarith
  refine ⟨M ^ 3 + M, fun x hx => ?_⟩
  have hsub : (range x).filter (fun k => k ^ 3 < x ^ 2) ⊆ range (x / M + 1) := by
    intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    by_contra hcon
    have hMk : x < M * k := by
      have := Nat.lt_mul_div_succ x (show 0 < M by omega)
      nlinarith
    have h3 : x ^ 3 < (M * k) ^ 3 := Nat.pow_lt_pow_left hMk (by norm_num)
    have h4 : M ^ 3 * x ^ 2 ≤ x ^ 3 := by
      have : M ^ 3 ≤ x := by omega
      calc M ^ 3 * x ^ 2 ≤ x * x ^ 2 := Nat.mul_le_mul_right _ this
        _ = x ^ 3 := by ring
    have h5 : M ^ 3 * x ^ 2 < M ^ 3 * k ^ 3 := by
      calc M ^ 3 * x ^ 2 < (M * k) ^ 3 := lt_of_le_of_lt h4 h3
        _ = M ^ 3 * k ^ 3 := by ring
    have := Nat.lt_of_mul_lt_mul_left h5
    omega
  have hc := card_le_card hsub
  rw [card_range] at hc
  have hxM : ((x / M : ℕ) : ℝ) ≤ (x : ℝ) / M := Nat.cast_div_le
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hx2 : 2 / ε ≤ (x : ℝ) := by
    have : (M : ℝ) ≤ x := by exact_mod_cast (show M ≤ x by omega)
    linarith
  calc (((range x).filter (fun k => k ^ 3 < x ^ 2)).card : ℝ) ≤ (x / M : ℕ) + 1 := by
        exact_mod_cast hc
    _ ≤ (x : ℝ) / M + 1 := by linarith
    _ ≤ ε * x := by
      have h1 : (x : ℝ) / M ≤ ε * x / 2 := by
        rw [div_le_iff₀ hMpos]
        have hx0 : (0 : ℝ) ≤ x := by positivity
        have : 2 ≤ ε * M := by rwa [div_le_iff₀ hε, mul_comm] at hMε
        nlinarith
      have h2 : 1 ≤ ε * x / 2 := by
        rw [div_le_iff₀ hε, mul_comm] at hx2
        linarith
      linarith

lemma tail_sum (M : ℕ) (hM : 1 ≤ M) :
    ∀ N, M ≤ N → ∑ t ∈ Ioc M N, (1 : ℝ) / (t : ℝ) ^ 2 ≤ 1 / M - 1 / N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [sum_Ioc_succ_top hMN]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have key : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hN0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma mult_card (X t : ℕ) (ht : 0 < t) :
    ((range X).filter (fun n => 0 < n ∧ t ^ 2 ∣ n)).card ≤ X / t ^ 2 := by
  have ht2 : 0 < t ^ 2 := by positivity
  calc ((range X).filter (fun n => 0 < n ∧ t ^ 2 ∣ n)).card ≤ (range (X / t ^ 2)).card := by
        apply card_le_card_of_injOn (fun n => n / t ^ 2 - 1)
        · intro n hn
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hn ⊢
          obtain ⟨hnX, hn0, j, rfl⟩ := hn
          rw [Nat.mul_div_cancel_left _ ht2]
          have hj : 1 ≤ j := by
            rcases Nat.eq_zero_or_pos j with rfl | h
            · simp at hn0
            · exact h
          have : j ≤ X / t ^ 2 := (Nat.le_div_iff_mul_le ht2).mpr (by nlinarith)
          omega
        · intro a ha b hb hab
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb
          simp only at hab
          obtain ⟨-, ha0, j, rfl⟩ := ha
          obtain ⟨-, hb0, k, rfl⟩ := hb
          rw [Nat.mul_div_cancel_left _ ht2, Nat.mul_div_cancel_left _ ht2] at hab
          have hj : 1 ≤ j := Nat.pos_of_ne_zero (by rintro rfl; simp at ha0)
          have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hb0)
          have : j = k := by omega
          rw [this]
    _ = X / t ^ 2 := card_range _

open Classical in
lemma rare_small {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ X ≥ N, (((range X).filter IsRare).card : ℝ) ≤ ε * X := by
  set M : ℕ := ⌈3 / ε⌉₊ + 1 with hM
  have hM1 : 1 ≤ M := by omega
  have hMε : 3 / ε ≤ M := by
    have := Nat.le_ceil (3 / ε)
    rw [hM]; push_cast; linarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hε' : 0 < ε / (6 * (M + 1)) := by positivity
  obtain ⟨N1, hN1⟩ := primes_small hε'
  refine ⟨max N1 (⌈6 * (M + 1) / ε⌉₊), fun X hX => ?_⟩
  have hXN1 : N1 ≤ X := le_of_max_le_left hX
  have hXc : 6 * (M + 1) / ε ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hX)
  set P := (range X).filter Nat.Prime with hP
  set C : Finset ℕ := {1, 2}
  set S1 := (C ×ˢ range (M + 1)).image (fun p => p.1 * p.2 ^ 2)
  set S2 := ((C ×ˢ range (M + 1)) ×ˢ P).image (fun p => p.1.1 * p.2 * p.1.2 ^ 2)
  set S3 := (Ioc M X).biUnion (fun t => (range X).filter (fun n => 0 < n ∧ t ^ 2 ∣ n))
  have hsub : (range X).filter IsRare ⊆ S1 ∪ S2 ∪ S3 := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨hnX, c, t, hc, hn'⟩ := hn
    have hcC : c ∈ C := by rcases hc with rfl | rfl <;> simp [C]
    have hc1 : 1 ≤ c := by rcases hc with rfl | rfl <;> norm_num
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · -- `n = 0`
      have : n = 0 := by rcases hn' with h | ⟨q, -, h⟩ <;> simp [h]
      subst this
      apply mem_union_left; apply mem_union_left
      exact mem_image.mpr ⟨(c, 0), by simp [hcC], by simp⟩
    rcases le_or_gt t M with htM | htM
    · rcases hn' with h | ⟨q, hq, h⟩
      · apply mem_union_left; apply mem_union_left
        exact mem_image.mpr ⟨(c, t), by simp [hcC]; omega, h.symm⟩
      · apply mem_union_left; apply mem_union_right
        have hqn : q ≤ n := by
          rw [h]
          have : 1 ≤ c * t ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
          calc q = 1 * q := (one_mul q).symm
            _ ≤ c * t ^ 2 * q := Nat.mul_le_mul_right _ this
            _ = c * q * t ^ 2 := by ring
        refine mem_image.mpr ⟨((c, t), q), ?_, h.symm⟩
        simp only [mem_product, mem_range, hP, mem_filter]
        exact ⟨⟨hcC, by omega⟩, by omega, hq⟩
    · apply mem_union_right
      have hpos : 0 < n := by
        rcases hn' with h | ⟨q, hq, h⟩
        · rw [h]; positivity
        · rw [h]; have := hq.pos; positivity
      have hdvd : t ^ 2 ∣ n := by
        rcases hn' with h | ⟨q, -, h⟩
        · exact ⟨c, by rw [h]; ring⟩
        · exact ⟨c * q, by rw [h]; ring⟩
      have htX : t ≤ X := by
        have : t ≤ t ^ 2 := by nlinarith
        have := Nat.le_of_dvd hpos hdvd
        omega
      simp only [S3, mem_biUnion, mem_Ioc, mem_filter, mem_range]
      exact ⟨t, ⟨htM, htX⟩, hnX, hpos, hdvd⟩
  have hc := card_le_card hsub
  have hc1 : S1.card ≤ 2 * (M + 1) := by
    refine card_image_le.trans ?_
    rw [card_product, card_range]; simp [C]
  have hc2 : S2.card ≤ 2 * (M + 1) * P.card := by
    refine card_image_le.trans ?_
    rw [card_product, card_product, card_range]; simp [C]
  have hc3 : (S3.card : ℝ) ≤ X / M := by
    have h1 : S3.card ≤ ∑ t ∈ Ioc M X, X / t ^ 2 := by
      refine card_biUnion_le.trans (sum_le_sum fun t ht => ?_)
      exact mult_card X t (by simp at ht; omega)
    have h2 : (((∑ t ∈ Ioc M X, X / t ^ 2 : ℕ)) : ℝ) ≤
        ∑ t ∈ Ioc M X, (X : ℝ) * (1 / (t : ℝ) ^ 2) := by
      push_cast
      apply sum_le_sum
      intro t _
      calc ((X / t ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((t ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        _ = (X : ℝ) * (1 / (t : ℝ) ^ 2) := by push_cast; ring
    have h3 : ∑ t ∈ Ioc M X, (X : ℝ) * (1 / (t : ℝ) ^ 2) ≤ (X : ℝ) / M := by
      rw [← mul_sum]
      rcases le_or_gt M X with hMX | hMX
      · have := tail_sum M hM1 X hMX
        have hX0 : (0 : ℝ) ≤ X := by positivity
        have : ∑ t ∈ Ioc M X, (1 : ℝ) / (t : ℝ) ^ 2 ≤ 1 / M := by
          have : (0 : ℝ) ≤ 1 / X := by positivity
          linarith
        calc (X : ℝ) * ∑ t ∈ Ioc M X, (1 : ℝ) / (t : ℝ) ^ 2 ≤ X * (1 / M) :=
              mul_le_mul_of_nonneg_left this hX0
          _ = X / M := by ring
      · rw [Ioc_eq_empty (by omega)]; simp; positivity
    calc (S3.card : ℝ) ≤ ((∑ t ∈ Ioc M X, X / t ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2
      _ ≤ _ := h3
  have hPb := hN1 X hXN1
  have hunion : ((S1 ∪ S2 ∪ S3).card : ℝ) ≤ S1.card + S2.card + S3.card := by
    have := (card_union_le (S1 ∪ S2) S3).trans (Nat.add_le_add_right (card_union_le S1 S2) _)
    exact_mod_cast this
  have e1 : ((2 * (M + 1) : ℕ) : ℝ) ≤ ε * X / 3 := by
    push_cast
    rw [div_le_iff₀ hε] at hXc
    linarith
  have e2 : ((2 * (M + 1) * P.card : ℕ) : ℝ) ≤ ε * X / 3 := by
    push_cast
    have hM0 : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
    calc 2 * ((M : ℝ) + 1) * P.card ≤ 2 * ((M : ℝ) + 1) * (ε / (6 * (M + 1)) * X) :=
          mul_le_mul_of_nonneg_left hPb hM0.le
      _ = ε * X / 3 := by field_simp; ring
  have e3 : (X : ℝ) / M ≤ ε * X / 3 := by
    rw [div_le_iff₀ hMpos]
    have hX0 : (0 : ℝ) ≤ X := by positivity
    have : 3 ≤ ε * M := by rwa [div_le_iff₀ hε, mul_comm] at hMε
    nlinarith
  have hc1' : (S1.card : ℝ) ≤ ((2 * (M + 1) : ℕ) : ℝ) := by exact_mod_cast hc1
  have hc2' : (S2.card : ℝ) ≤ ((2 * (M + 1) * P.card : ℕ) : ℝ) := by exact_mod_cast hc2
  have hc' : (((range X).filter IsRare).card : ℝ) ≤ ((S1 ∪ S2 ∪ S3).card : ℝ) := by
    exact_mod_cast hc
  linarith

open Classical in
lemma count_main (x : ℕ) :
    x / 12 ≤ ((range x).filter Nat.IsUntouchable).card
      + ((range x).filter (fun n => n % 60 = 6)).card
      + ((range x).filter (fun n => n % 60 = 18)).card
      + ((range x).filter (fun n => n % 60 = 42)).card
      + ((range x).filter (fun n => n % 60 = 54)).card
      + ((range (5 * x / 7 + 1)).filter (fun n => n % 60 = 30)).card
      + ((range (2 * x)).filter IsRare).card
      + ((range x).filter Nat.Prime).card
      + ((range x).filter (fun k => k ^ 3 < x ^ 2)).card := by
  set G := (range x).filter (fun m => m % 12 = 6)
  have hG : x / 12 ≤ G.card := by
    calc x / 12 = (range (x / 12)).card := (card_range _).symm
      _ ≤ G.card := by
        apply card_le_card_of_injOn (fun i => 12 * i + 6)
        · intro i hi
          simp only [coe_range, Set.mem_Iio] at hi
          simp only [G, Finset.mem_coe, mem_filter, mem_range]
          have := Nat.div_mul_le_self x 12
          constructor <;> omega
        · intro a _ b _ h
          simp only at h
          omega
  set A1 := (range x).filter (fun n => n % 60 = 6)
  set A2 := (range x).filter (fun n => n % 60 = 18)
  set A3 := (range x).filter (fun n => n % 60 = 42)
  set A4 := (range x).filter (fun n => n % 60 = 54)
  set A5 := (range (5 * x / 7 + 1)).filter (fun n => n % 60 = 30)
  set R := (range (2 * x)).filter IsRare
  set Q := (range x).filter Nat.Prime
  set K := (range x).filter (fun k => k ^ 3 < x ^ 2)
  obtain ⟨P, hPdef⟩ : ∃ P, P = A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ R ∪ Q.image (· ^ 2) ∪ K.image (· ^ 2) :=
    ⟨_, rfl⟩
  have hsub : G ⊆ (range x).filter Nat.IsUntouchable ∪ P.image sd := by
    intro m hm
    simp only [G, mem_filter, mem_range] at hm
    by_cases hU : m.IsUntouchable
    · exact mem_union_left _ (by simp [hm.1, hU])
    apply mem_union_right
    obtain ⟨n, hn⟩ := not_not.mp hU
    have hsd : sd n = m := hn
    refine mem_image.mpr ⟨n, ?_, hsd⟩
    have h12 : sd n % 12 = 6 := hsd ▸ hm.2
    have hx : sd n < x := hsd ▸ hm.1
    simp only [hPdef, A1, A2, A3, A4, A5, R, Q, K, mem_union, mem_filter, mem_range, mem_image]
    rcases classify n x h12 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨q, hq, hqx, rfl⟩ |
      ⟨k, hk, rfl⟩
    · omega
    · have : n ≤ 5 * x / 7 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
      omega
    · tauto
    · exact Or.inl (Or.inr ⟨q, ⟨hqx, hq⟩, rfl⟩)
    · refine Or.inr ⟨k, ⟨?_, hk⟩, rfl⟩
      by_contra hkx'
      have hkx : x ≤ k := not_lt.mp hkx'
      have hx1 : 1 ≤ x := by
        rcases Nat.eq_zero_or_pos x with rfl | h
        · simp at hk
        · exact h
      have : x ^ 2 ≤ x ^ 3 := Nat.pow_le_pow_right hx1 (by norm_num)
      have : x ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hkx 3
      omega
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hP : P.card ≤ A1.card + A2.card + A3.card + A4.card + A5.card + R.card + Q.card + K.card := by
    have e1 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ R ∪ Q.image (· ^ 2)) (K.image (· ^ 2))
    have e2 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ R) (Q.image (· ^ 2))
    have e3 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5) R
    have e4 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4) A5
    have e5 := card_union_le (A1 ∪ A2 ∪ A3) A4
    have e6 := card_union_le (A1 ∪ A2) A3
    have e7 := card_union_le A1 A2
    have e8 : (Q.image (· ^ 2)).card ≤ Q.card := card_image_le
    have e9 : (K.image (· ^ 2)).card ≤ K.card := card_image_le
    rw [hPdef]
    omega
  have hPi : (P.image sd).card ≤ P.card := card_image_le
  omega

open Classical in
lemma untouchable_count :
    ∃ N : ℕ, ∀ x ≥ N, (x : ℝ) / 560 ≤ ((range x).filter Nat.IsUntouchable).card := by
  obtain ⟨N1, hN1⟩ := rare_small (show (0 : ℝ) < 1 / 5040 by norm_num)
  obtain ⟨N2, hN2⟩ := primes_small (show (0 : ℝ) < 1 / 2520 by norm_num)
  obtain ⟨N3, hN3⟩ := cubes_small (show (0 : ℝ) < 1 / 2520 by norm_num)
  refine ⟨N1 + N2 + N3 + 4000, fun x hx => ?_⟩
  have hR := hN1 (2 * x) (by omega)
  have hQ := hN2 x (by omega)
  have hK := hN3 x (by omega)
  have hmain := count_main x
  have c1 := card_mod_class x 60 6
  have c2 := card_mod_class x 60 18
  have c3 := card_mod_class x 60 42
  have c4 := card_mod_class x 60 54
  have c5 := card_mod_class (5 * x / 7 + 1) 60 30
  have hx12 : (x : ℝ) / 12 - 1 ≤ ((x / 12 : ℕ) : ℝ) := by
    have h := Nat.div_add_mod x 12
    have h' := Nat.mod_lt x (show 12 > 0 by norm_num)
    have : (x : ℝ) = 12 * ((x / 12 : ℕ) : ℝ) + ((x % 12 : ℕ) : ℝ) := by exact_mod_cast h.symm
    have : ((x % 12 : ℕ) : ℝ) < 12 := by exact_mod_cast h'
    linarith
  have hx60 : ((x / 60 : ℕ) : ℝ) ≤ (x : ℝ) / 60 := Nat.cast_div_le
  have hx7 : ((5 * x / 7 : ℕ) : ℝ) ≤ 5 * (x : ℝ) / 7 := by
    have := Nat.cast_div_le (α := ℝ) (m := 5 * x) (n := 7)
    push_cast at this; linarith
  have hx760 : (((5 * x / 7 + 1) / 60 : ℕ) : ℝ) ≤ ((5 * x / 7 + 1 : ℕ) : ℝ) / 60 :=
    Nat.cast_div_le
  push_cast at hx760
  have hmainR : ((x / 12 : ℕ) : ℝ) ≤ (((range x).filter Nat.IsUntouchable).card : ℝ)
      + ((range x).filter (fun n => n % 60 = 6)).card
      + ((range x).filter (fun n => n % 60 = 18)).card
      + ((range x).filter (fun n => n % 60 = 42)).card
      + ((range x).filter (fun n => n % 60 = 54)).card
      + ((range (5 * x / 7 + 1)).filter (fun n => n % 60 = 30)).card
      + ((range (2 * x)).filter IsRare).card
      + ((range x).filter Nat.Prime).card
      + ((range x).filter (fun k => k ^ 3 < x ^ 2)).card := by exact_mod_cast hmain
  have c1' : (((range x).filter (fun n => n % 60 = 6)).card : ℝ) ≤ ((x / 60 : ℕ) : ℝ) + 1 := by
    exact_mod_cast c1
  have c2' : (((range x).filter (fun n => n % 60 = 18)).card : ℝ) ≤ ((x / 60 : ℕ) : ℝ) + 1 := by
    exact_mod_cast c2
  have c3' : (((range x).filter (fun n => n % 60 = 42)).card : ℝ) ≤ ((x / 60 : ℕ) : ℝ) + 1 := by
    exact_mod_cast c3
  have c4' : (((range x).filter (fun n => n % 60 = 54)).card : ℝ) ≤ ((x / 60 : ℕ) : ℝ) + 1 := by
    exact_mod_cast c4
  have c5' : (((range (5 * x / 7 + 1)).filter (fun n => n % 60 = 30)).card : ℝ) ≤
      (((5 * x / 7 + 1) / 60 : ℕ) : ℝ) + 1 := by exact_mod_cast c5
  have hxN : (4000 : ℝ) ≤ x := by exact_mod_cast (show 4000 ≤ x by omega)
  push_cast at hR
  linarith

/--
Erdős [Er73b] has shown that a positive density set of natural numbers cannot be written as
$\sigma(n)-n$ (numbers not of this form are called nonaliquot, or sometimes untouchable).

Here "positive density" means positive lower density: Banks and Luca [BaLu05] proved that the
set of nonaliquots has lower density at least $1/48$, Chen and Zhao [ChZh11] improved this to
$0.06$, and it is not known whether the natural density of the nonaliquots exists (Pollack and
Pomerance [PoPo16] give a heuristic predicting its value).
-/
theorem erdos_418.variants.sigma :
    0 < {n : ℕ | n.IsUntouchable}.lowerDensity := by
  classical
  obtain ⟨N, hN⟩ := untouchable_count
  have hpd : ∀ b : ℕ, {n : ℕ | n.IsUntouchable}.partialDensity Set.univ b =
      (((range b).filter Nat.IsUntouchable).card : ℝ) / b := by
    intro b
    have e1 : ({n : ℕ | n.IsUntouchable} ∩ Set.univ) ∩ Set.Iio b =
        ↑((range b).filter Nat.IsUntouchable) := by
      ext n; simp [and_comm]
    have e2 : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(range b) := by
      ext n; simp
    simp only [Set.partialDensity, e1, e2, Set.ncard_coe_finset, card_range]
  have hle : (1 : ℝ) / 560 ≤ {n : ℕ | n.IsUntouchable}.lowerDensity := by
    unfold Set.lowerDensity
    apply Filter.le_liminf_of_le
    · apply Filter.isCoboundedUnder_ge_of_le Filter.atTop (x := 1)
      intro b
      rw [hpd]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · rw [div_le_one (by exact_mod_cast hb)]
        exact_mod_cast (card_filter_le _ _).trans (card_range b).le
    · filter_upwards [Filter.eventually_ge_atTop (N + 1)] with b hb
      rw [hpd]
      have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      rw [le_div_iff₀ hb0]
      have := hN b (by omega)
      linarith
  linarith

end Erdos418
