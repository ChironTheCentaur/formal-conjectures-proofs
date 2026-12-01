module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

section

open scoped Pointwise

/--
A set $S$ is said to be product-free if the product set $S \cdot S$ is disjoint from $S$,
i.e. if the equation $x \cdot y = z$ has no solution with $x, y, z \in S$.
-/
@[to_additive IsSumFree /--
A set $A$ is said to be sum-free if the sumset $A + A$ is disjoint from $A$, i.e.
if the equation $a + b = c$ has no solution with $a, b, c \in A$.
-/]
def IsProductFree {M : Type*} [Mul M] (S : Set M) : Prop := Disjoint (S * S) S

@[to_additive isSumFree_iff]
theorem isProductFree_iff {M : Type*} [Mul M] {S : Set M} :
    IsProductFree S ↔ ∀ x ∈ S, ∀ y ∈ S, x * y ∉ S := by
  simp only [IsProductFree, Set.disjoint_left, Set.mem_mul]
  constructor
  · intro h x hx y hy hxy
    exact h ⟨x, hx, y, hy, rfl⟩ hxy
  · rintro h _ ⟨x, hx, y, hy, rfl⟩ hxy
    exact h x hx y hy hxy

end

namespace Erdos792

private lemma exists_prime_dvd_mod3_eq_two :
    ∀ m : ℕ, m % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hm1 : m ≠ 1 := by omega
    set q := m.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hm1
    have hq_dvd : q ∣ m := Nat.minFac_dvd m
    have hq_mod : q % 3 ≠ 0 := by
      intro h0
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have h3m : 3 ∣ m := dvd_trans h3q hq_dvd
      omega
    by_cases hq2 : q % 3 = 2
    · exact ⟨q, hq_prime, hq_dvd, hq2⟩
    · have hq1 : q % 3 = 1 := by omega
      set r := m / q
      have hqr : q * r = m := Nat.mul_div_cancel' hq_dvd
      have hr_lt : r < m := Nat.div_lt_self (by omega) hq_prime.one_lt
      have hr_mod : r % 3 = 2 := by
        have hmul : (q * r) % 3 = (q % 3 * (r % 3)) % 3 := Nat.mul_mod q r 3
        rw [hqr, hm, hq1, one_mul, Nat.mod_mod] at hmul
        exact hmul.symm
      obtain ⟨p, hp_prime, hp_dvd_r, hp_mod⟩ := ih r hr_lt hr_mod
      exact ⟨p, hp_prime, dvd_trans hp_dvd_r ⟨q, by rw [mul_comm]; exact hqr.symm⟩, hp_mod⟩

private lemma exists_prime_gt_mod3_eq_two (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % 3 = 2 := by
  have hfac : 1 ≤ N.factorial := Nat.factorial_pos N
  set m := 3 * N.factorial - 1
  have hm_add : m + 1 = 3 * N.factorial := by omega
  have hm_mod : m % 3 = 2 := by omega
  obtain ⟨p, hp_prime, hp_dvd_m, hp_mod⟩ := exists_prime_dvd_mod3_eq_two m hm_mod
  refine ⟨p, hp_prime, ?_, hp_mod⟩
  by_contra hle
  have hp_le : p ≤ N := by omega
  have hp_dvd_fac : p ∣ N.factorial := Nat.dvd_factorial hp_prime.pos hp_le
  have hp_dvd_3fac : p ∣ 3 * N.factorial := dvd_mul_of_dvd_right hp_dvd_fac 3
  rw [← hm_add] at hp_dvd_3fac
  have hp_dvd_one : p ∣ 1 := (Nat.dvd_add_right hp_dvd_m).mp hp_dvd_3fac
  exact hp_prime.not_dvd_one hp_dvd_one

/--
Alon and Kleitman [AlKl90, Proposition 1.1] improved the lower bound to $(n+1)/3$.
Here we restrict to sets of $n \geq 3$ positive integers, to match Bourgain's bound below.
-/
theorem erdos_792.variants.alon_kleitman (A : Finset ℤ)
    (h_positive : ∀ a ∈ A, 0 < a) (h_card : 3 ≤ A.card) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 1 ≤ 3 * B.card := by
  set N : ℕ := A.sup Int.natAbs
  obtain ⟨p, hp_prime, hp_gt, hp_mod⟩ := exists_prime_gt_mod3_eq_two N
  have : Fact p.Prime := ⟨hp_prime⟩
  set k : ℕ := p / 3
  have hp_eq : p = 3 * k + 2 := by omega
  let M : Finset (ZMod p) :=
    Finset.univ.filter (fun z : ZMod p => k + 1 ≤ z.val ∧ z.val ≤ 2 * k + 1)
  have hM_mem : ∀ z : ZMod p, z ∈ M ↔ k + 1 ≤ z.val ∧ z.val ≤ 2 * k + 1 := by
    intro z; simp [M]
  have h0_not_mem_M : (0 : ZMod p) ∉ M := by
    rw [hM_mem, ZMod.val_zero]; omega
  have hM_sum_free : ∀ z₁ ∈ M, ∀ z₂ ∈ M, z₁ + z₂ ∉ M := by
    intro z₁ hz₁ z₂ hz₂ hsum
    rw [hM_mem] at hz₁ hz₂ hsum
    rw [ZMod.val_add] at hsum
    by_cases hlt : z₁.val + z₂.val < p
    · rw [Nat.mod_eq_of_lt hlt] at hsum
      omega
    · have hge : p ≤ z₁.val + z₂.val := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hsum
      omega
  have hM_card : M.card = k + 1 := by
    have hM_eq : M = (Finset.Icc (k + 1) (2 * k + 1)).image (Nat.cast : ℕ → ZMod p) := by
      ext z
      rw [hM_mem, Finset.mem_image]
      constructor
      · intro hz
        refine ⟨z.val, Finset.mem_Icc.mpr hz, ZMod.natCast_zmod_val z⟩
      · rintro ⟨r, hr, rfl⟩
        rw [Finset.mem_Icc] at hr
        rw [ZMod.val_natCast_of_lt (by omega)]
        exact hr
    rw [hM_eq, Finset.card_image_of_injOn]
    · rw [Nat.card_Icc]; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact hval
  let U : Finset (ZMod p) := Finset.univ.erase 0
  have hU_card : U.card = 3 * k + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    omega
  let B : ZMod p → Finset ℤ := fun x => A.filter (fun a => x * (a : ZMod p) ∈ M)
  have hB_sub : ∀ x, B x ⊆ A := fun x => Finset.filter_subset _ _
  have hB_sum_free : ∀ x, IsSumFree ((B x : Finset ℤ) : Set ℤ) := by
    intro x
    rw [isSumFree_iff]
    intro b hb c hc hbc
    simp only [Finset.mem_coe, B, Finset.mem_filter] at hb hc hbc
    have hadd : x * ((b + c : ℤ) : ZMod p) = x * (b : ZMod p) + x * (c : ZMod p) := by
      rw [Int.cast_add, mul_add]
    rw [hadd] at hbc
    exact hM_sum_free _ hb.2 _ hc.2 hbc.2
  have ha_ne_zero : ∀ a ∈ A, (a : ZMod p) ≠ 0 := by
    intro a ha hzero
    have ha_pos : 0 < a := h_positive a ha
    have ha_le : a.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) ha
    have ha_lt : a.natAbs < p := lt_of_le_of_lt ha_le hp_gt
    have ha_cast : (a : ZMod p) = ((a.natAbs : ℕ) : ZMod p) := by
      have hnat : ((a.natAbs : ℕ) : ℤ) = a := Int.natAbs_of_nonneg (le_of_lt ha_pos)
      conv_lhs => rw [← hnat]
      exact Int.cast_natCast a.natAbs
    have hval : ((a : ZMod p)).val = a.natAbs := by
      rw [ha_cast, ZMod.val_natCast_of_lt ha_lt]
    rw [hzero, ZMod.val_zero] at hval
    omega
  have hcount_a : ∀ a ∈ A, (U.filter (fun x => x * (a : ZMod p) ∈ M)).card = k + 1 := by
    intro a ha
    have hu : (a : ZMod p) ≠ 0 := ha_ne_zero a ha
    rw [← hM_card]
    refine Finset.card_bij (fun x _ => x * (a : ZMod p)) ?_ ?_ ?_
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h
      exact mul_right_cancel₀ hu h
    · intro y hy
      refine ⟨y * (a : ZMod p)⁻¹, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro h0
          have hy0 : y = 0 := by
            have := congrArg (· * (a : ZMod p)) h0
            simp [inv_mul_cancel_right₀ hu] at this
            exact this
          exact h0_not_mem_M (hy0 ▸ hy)
        · rwa [inv_mul_cancel_right₀ hu y]
      · exact inv_mul_cancel_right₀ hu y
  have hsum : ∑ x ∈ U, (B x).card = A.card * (k + 1) := by
    have h1 : ∑ x ∈ U, (B x).card =
        ∑ x ∈ U, ∑ a ∈ A, if x * (a : ZMod p) ∈ M then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact Finset.card_filter _ _
    rw [h1, Finset.sum_comm]
    have h2 : ∀ a ∈ A, (∑ x ∈ U, if x * (a : ZMod p) ∈ M then 1 else 0) = k + 1 := by
      intro a ha
      rw [← Finset.card_filter]
      exact hcount_a a ha
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  have hex : ∃ x ∈ U, A.card + 1 ≤ 3 * (B x).card := by
    by_contra h
    have hle_pt : ∀ x ∈ U, 3 * (B x).card ≤ A.card := by
      intro x hx
      by_contra hgt
      exact h ⟨x, hx, by omega⟩
    have hle : ∑ x ∈ U, 3 * (B x).card ≤ ∑ x ∈ U, A.card := Finset.sum_le_sum hle_pt
    rw [← Finset.mul_sum, hsum, Finset.sum_const, hU_card, smul_eq_mul] at hle
    have hcalc : 3 * (A.card * (k + 1)) = (3 * k + 1) * A.card + 2 * A.card := by ring
    omega
  obtain ⟨x, _, hx_card⟩ := hex
  exact ⟨B x, hB_sub x, hB_sum_free x, hx_card⟩

end Erdos792
