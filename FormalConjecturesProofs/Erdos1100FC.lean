module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic

@[expose] public section

open scoped ArithmeticFunction.omega

namespace Erdos1100

/-- $\tau_\perp(n)$ is the number of indices $i$ such that the divisors $d_i<d_{i+1}$ of $n$ that
are consecutive in increasing order are coprime. As in `Erdos1099`, `Nat.nth (· ∣ n) i` is the
$(i+1)$-th smallest divisor of `n` (counting from $0$), and `i` runs over the $\tau(n)-1$ pairs of
consecutive divisors. For $n = 0$ and $n = 1$ there are no such pairs and the value is $0$. -/
noncomputable def tauPerp (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))).card

private lemma finite_divisors_pred {m : ℕ} (hm : 0 < m) :
    (Set.ofPred (· ∣ m)).Finite :=
  (Set.finite_Iic m).subset fun _ hd => Nat.le_of_dvd hm hd

private lemma toFinset_divisors_card {m : ℕ} (hm : 0 < m) (hf : (Set.ofPred (· ∣ m)).Finite) :
    hf.toFinset.card = m.divisors.card := by
  congr 1
  ext d
  simp [hm.ne']

private lemma card_divisors_mul_prime_of_lt {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hmq : m < q) :
    (m * q).divisors.card = 2 * m.divisors.card := by
  have hdisj : Disjoint m.divisors (m.divisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    obtain ⟨y, hy, rfl⟩ := hx2
    have hypos : 0 < y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 hm
    have hxle : q * y ≤ m := Nat.le_of_dvd hm (Nat.mem_divisors.mp hx1).1
    have hqle : q ≤ q * y := Nat.le_mul_of_pos_right q hypos
    omega
  have heq : (m * q).divisors = m.divisors ∪ m.divisors.image (q * ·) := by
    ext x
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, mul_ne_zero_iff]
    constructor
    · rintro ⟨hdvd, hm0, _⟩
      by_cases hqx : q ∣ x
      · right
        obtain ⟨y, rfl⟩ := hqx
        refine ⟨y, ⟨?_, hm0⟩, rfl⟩
        rw [mul_comm m q] at hdvd
        exact (mul_dvd_mul_iff_left hq.ne_zero).mp hdvd
      · left
        have hcop_qx : q.Coprime x := hq.coprime_iff_not_dvd.mpr hqx
        exact ⟨hcop_qx.symm.dvd_of_dvd_mul_right hdvd, hm0⟩
    · rintro (⟨hdvd, hm0⟩ | ⟨y, ⟨hdvd, hm0⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_left hdvd q, hm0, hq.ne_zero⟩
      · exact ⟨by rw [mul_comm q y]; exact mul_dvd_mul_right hdvd q, hm0, hq.ne_zero⟩
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), two_mul]

private lemma count_dvd_mul_prime_of_le {m q d : ℕ} (hm : 0 < m) (hq : q.Prime) (hdq : d ≤ q) :
    Nat.count (· ∣ m * q) d = Nat.count (· ∣ m) d := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hxd
  constructor
  · intro hdvd
    have hxq : x < q := lt_of_lt_of_le hxd hdq
    have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos hm hq.pos)
    have hndvd : ¬ q ∣ x := Nat.not_dvd_of_pos_of_lt hxpos hxq
    exact (hq.coprime_iff_not_dvd.mpr hndvd).symm.dvd_of_dvd_mul_right hdvd
  · intro hdvd
    exact dvd_mul_of_dvd_left hdvd q

private lemma count_dvd_mul_prime_mul {m q a : ℕ} (hm : 0 < m) (hq : q.Prime) (hmq : m < q)
    (ha : 1 ≤ a) :
    Nat.count (· ∣ m * q) (q * a) = m.divisors.card + Nat.count (· ∣ m) a := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  set B := ((Finset.range a).filter (· ∣ m)).image (q * ·)
  have hdisj : Disjoint m.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx2
    obtain ⟨y, ⟨_, hym⟩, rfl⟩ := hx2
    have hypos : 0 < y := Nat.pos_of_dvd_of_pos hym hm
    have hxle : q * y ≤ m := Nat.le_of_dvd hm (Nat.mem_divisors.mp hx1).1
    have hqle : q ≤ q * y := Nat.le_mul_of_pos_right q hypos
    omega
  have heq : (Finset.range (q * a)).filter (· ∣ m * q) = m.divisors ∪ B := by
    ext x
    simp only [B, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
      Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨hxlt, hdvd⟩
      by_cases hqx : q ∣ x
      · right
        obtain ⟨y, rfl⟩ := hqx
        refine ⟨y, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_mul_lt_mul_left hxlt (Nat.zero_le q)
        · rw [mul_comm m q] at hdvd
          exact (mul_dvd_mul_iff_left hq.ne_zero).mp hdvd
      · left
        have hcop_qx : q.Coprime x := hq.coprime_iff_not_dvd.mpr hqx
        exact ⟨hcop_qx.symm.dvd_of_dvd_mul_right hdvd, hm.ne'⟩
    · rintro (⟨hdvd, _⟩ | ⟨y, ⟨hylt, hym⟩, rfl⟩)
      · have hxle : x ≤ m := Nat.le_of_dvd hm hdvd
        have hqle : q ≤ q * a := Nat.le_mul_of_pos_right q (by omega)
        exact ⟨by omega, dvd_mul_of_dvd_left hdvd q⟩
      · exact ⟨Nat.mul_lt_mul_of_pos_left hylt hq.pos,
          by rw [mul_comm q y]; exact mul_dvd_mul_right hym q⟩
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h)]

private lemma nth_dvd_mul_prime_of_lt {m q i : ℕ} (hm : 0 < m) (hq : q.Prime) (hmq : m < q)
    (hi : i < m.divisors.card) :
    Nat.nth (· ∣ m * q) i = Nat.nth (· ∣ m) i := by
  have hf := finite_divisors_pred hm
  have hcard := toFinset_divisors_card hm hf
  have hi' : i < hf.toFinset.card := by omega
  set d := Nat.nth (· ∣ m) i
  have hdm : d ∣ m := Nat.nth_mem_of_lt_card hf hi'
  have hdle : d ≤ q := le_trans (Nat.le_of_dvd hm hdm) hmq.le
  have hcnt : Nat.count (· ∣ m * q) d = i := by
    rw [count_dvd_mul_prime_of_le hm hq hdle]
    exact Nat.count_nth_of_lt_card_finite hf hi'
  rw [← hcnt, Nat.nth_count (p := (· ∣ m * q)) (dvd_mul_of_dvd_left hdm q)]

private lemma nth_dvd_mul_prime_add {m q r : ℕ} (hm : 0 < m) (hq : q.Prime) (hmq : m < q)
    (hr : r < m.divisors.card) :
    Nat.nth (· ∣ m * q) (m.divisors.card + r) = q * Nat.nth (· ∣ m) r := by
  have hf := finite_divisors_pred hm
  have hcard := toFinset_divisors_card hm hf
  have hr' : r < hf.toFinset.card := by omega
  set a := Nat.nth (· ∣ m) r
  have ham : a ∣ m := Nat.nth_mem_of_lt_card hf hr'
  have hapos : 1 ≤ a := Nat.pos_of_dvd_of_pos ham hm
  have hcnt : Nat.count (· ∣ m * q) (q * a) = m.divisors.card + r := by
    rw [count_dvd_mul_prime_mul hm hq hmq hapos, Nat.count_nth_of_lt_card_finite hf hr']
  have hqad : q * a ∣ m * q := by
    rw [mul_comm q a]
    exact mul_dvd_mul_right ham q
  rw [← hcnt, Nat.nth_count (p := (· ∣ m * q)) hqad]

private lemma nth_dvd_zero {m : ℕ} (hm : 0 < m) : Nat.nth (· ∣ m) 0 = 1 := by
  have hcnt : Nat.count (· ∣ m) 1 = 0 := by
    rw [Nat.count_one]
    simp [hm.ne']
  rw [← hcnt, Nat.nth_count (p := (· ∣ m)) (one_dvd m)]

private lemma tauPerp_mul_prime_of_lt {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hmq : m < q) :
    tauPerp (m * q) = tauPerp m + 1 := by
  have hcard_mq := card_divisors_mul_prime_of_lt hm hq hmq
  have hf := finite_divisors_pred hm
  have hcard := toFinset_divisors_card hm hf
  set t := m.divisors.card
  have ht : 1 ≤ t := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩⟩
  let Smq := Finset.univ.filter fun i : Fin ((m * q).divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ m * q) i) (Nat.nth (· ∣ m * q) ((i : ℕ) + 1))
  let Sm := Finset.univ.filter fun i : Fin (m.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ m) i) (Nat.nth (· ∣ m) ((i : ℕ) + 1))
  let i0 : Fin ((m * q).divisors.card - 1) := ⟨t - 1, by omega⟩
  let emb : Fin (m.divisors.card - 1) ↪ Fin ((m * q).divisors.card - 1) :=
    ⟨fun j => ⟨j.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hi0_mem : i0 ∈ Smq := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show Nat.Coprime (Nat.nth (· ∣ m * q) (t - 1)) (Nat.nth (· ∣ m * q) (t - 1 + 1))
    have h1 : Nat.nth (· ∣ m * q) (t - 1) = Nat.nth (· ∣ m) (t - 1) :=
      nth_dvd_mul_prime_of_lt hm hq hmq (by omega)
    have h2 : Nat.nth (· ∣ m * q) (t - 1 + 1) = q := by
      have ht0 : t - 1 + 1 = t + 0 := by omega
      rw [ht0, nth_dvd_mul_prime_add hm hq hmq (by omega), nth_dvd_zero hm, mul_one]
    rw [h1, h2]
    have hdvd : Nat.nth (· ∣ m) (t - 1) ∣ m := Nat.nth_mem_of_lt_card hf (by omega)
    have hpos : 0 < Nat.nth (· ∣ m) (t - 1) := Nat.pos_of_dvd_of_pos hdvd hm
    have hltq : Nat.nth (· ∣ m) (t - 1) < q := lt_of_le_of_lt (Nat.le_of_dvd hm hdvd) hmq
    exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hltq)).symm
  have hnot_mem : i0 ∉ Sm.map emb := by
    intro h
    rw [Finset.mem_map] at h
    obtain ⟨j, _, hj⟩ := h
    have hv : j.1 = t - 1 := congrArg Fin.val hj
    omega
  have hSmq : Smq = insert i0 (Sm.map emb) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_map]
    constructor
    · intro hi
      have hcop : Nat.Coprime (Nat.nth (· ∣ m * q) i) (Nat.nth (· ∣ m * q) ((i : ℕ) + 1)) :=
        (Finset.mem_filter.mp hi).2
      by_cases hlt : (i : ℕ) < t - 1
      · right
        refine ⟨⟨i.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
        rw [← nth_dvd_mul_prime_of_lt hm hq hmq (by omega),
          ← nth_dvd_mul_prime_of_lt hm hq hmq (by omega)]
        exact hcop
      · by_cases heq : (i : ℕ) = t - 1
        · left
          exact Fin.ext heq
        · exfalso
          set r := (i : ℕ) - t
          have hi_eq : (i : ℕ) = t + r := by omega
          have hr : r < t := by omega
          have hr1 : r + 1 < t := by omega
          rw [hi_eq, nth_dvd_mul_prime_add hm hq hmq hr, add_assoc,
            nth_dvd_mul_prime_add hm hq hmq hr1] at hcop
          have hq1 : q ∣ 1 := by
            rw [← hcop.gcd_eq_one]
            exact Nat.dvd_gcd (dvd_mul_right q _) (dvd_mul_right q _)
          exact hq.not_dvd_one hq1
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact hi0_mem
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hcop : Nat.Coprime (Nat.nth (· ∣ m) j) (Nat.nth (· ∣ m) ((j : ℕ) + 1)) :=
          (Finset.mem_filter.mp hj).2
        show Nat.Coprime (Nat.nth (· ∣ m * q) j.1) (Nat.nth (· ∣ m * q) (j.1 + 1))
        rw [nth_dvd_mul_prime_of_lt hm hq hmq (by omega),
          nth_dvd_mul_prime_of_lt hm hq hmq (by omega)]
        exact hcop
  change Smq.card = Sm.card + 1
  rw [hSmq, Finset.card_insert_of_notMem hnot_mem, Finset.card_map]

/--
There is equality $\tau_\perp(n)=\omega(n)$ for infinitely many $n$: Erdős and Hall [ErHa78, p. 480]
note equality when $n=p_1\cdots p_k$ and $p_i>p_1\cdots p_{i-1}$ for $2\leq i\leq k$. Such $n$
exist for every $k$, which we state.
-/
theorem erdos_1100.variants.eq_omega (k : ℕ) :
    ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = k := by
  induction k with
  | zero =>
    refine ⟨1, squarefree_one, ArithmeticFunction.cardDistinctFactors_one, ?_⟩
    simp [tauPerp]
  | succ k ih =>
    obtain ⟨m, hmsq, hmω, hmτ⟩ := ih
    have hm : 0 < m := Nat.pos_of_ne_zero hmsq.ne_zero
    obtain ⟨q, hqm, hq⟩ := Nat.exists_infinite_primes (m + 1)
    have hmq : m < q := by omega
    have hcop : m.Coprime q :=
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hmq)).symm
    refine ⟨m * q, ?_, ?_, ?_⟩
    · exact (Nat.squarefree_mul hcop).mpr ⟨hmsq, hq.squarefree⟩
    · rw [ArithmeticFunction.cardDistinctFactors_mul hcop, hmω,
        ArithmeticFunction.cardDistinctFactors_apply_prime hq]
    · rw [tauPerp_mul_prime_of_lt hm hq hmq, hmτ]

end Erdos1100
