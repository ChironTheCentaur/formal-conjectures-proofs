module

public import Mathlib
public import FormalConjecturesProofs.Erdos158SidonFC
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic

/-!
# Erdős Problem 41, pairwise variant

Statement verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/41.lean` (`NtupleCondition` and `erdos_41.variants.pairwise`;
the `category`/`AMS` attributes are dropped, as elsewhere in this repository).

## Proof

* `NtupleCondition A 2` gives `IsSidon A`: apply it to the two-element multisets `{i₁, i₂}`
  and `{j₁, j₂}`.
* Suppose some `ε > 0` has `|A ∩ [1, N]| ≥ ε √N` for all large `N`. Then
  `A(4^j) / 2^j ≥ ε / 2` for all large `j`, where `A(x) = |A ∩ [0, x)|`. Pick `r` with
  `10 / r < ε / 2` and `r²` past the threshold. Then `A(4^j)/2^j > 10/r` on `r² < j ≤ 2r²`, which
  `Erdos158SidonFC.key` (FC-P43) refutes for a Sidon set.
* So for every `ε > 0` the ratio is frequently `< ε`. It is nonnegative, so its `liminf` is `0`.
-/

@[expose] public section

open Filter Set

namespace Erdos41
variable {α : Type} [AddCommMonoid α]

/--
`NtupleCondition A n` says that the sum of `n` elements of `A` determines the summands,
counted with multiplicity and up to permutation.

Multisets allow a summand to occur more than once, while multiset equality identifies precisely the
trivial coincidences obtained by reordering the summands.
-/
def NtupleCondition (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

end Erdos41

namespace Erdos41SidonFC

open Erdos41 Erdos158SidonFC

/-- The pairwise `NtupleCondition` is the Sidon property. -/
lemma isSidon_of_ntuple {A : Set ℕ} (h : NtupleCondition A 2) : IsSidon A := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  have hI : ∀ x ∈ ({i₁, i₂} : Multiset ℕ), x ∈ A := by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hJ : ∀ x ∈ ({j₁, j₂} : Multiset ℕ), x ∈ A := by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have heq := h {i₁, i₂} {j₁, j₂} hI hJ (by simp) (by simp) (by simpa using hsum)
  have hm : j₁ ∈ ({i₁, i₂} : Multiset ℕ) := by rw [heq]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · left; refine ⟨rfl, ?_⟩; omega
  · right; refine ⟨?_, rfl⟩; omega

/-- `|A ∩ [1, N]| ≤ A(N + 1)`. -/
lemma ncard_Icc_le_cnt (A : Set ℕ) (N : ℕ) : (A ∩ Icc 1 N).ncard ≤ cnt A 0 (N + 1) := by
  rw [← ncard_eq_cnt]
  refine Set.ncard_le_ncard ?_ (Set.finite_Iio _ |>.inter_of_right A)
  rintro x ⟨hx, -, hxN⟩
  exact ⟨hx, Nat.lt_succ_of_le hxN⟩

/-- For every `ε > 0` the ratio is frequently below `ε`. -/
lemma frequently_lt {A : Set ℕ} (hA : IsSidon A) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N in atTop, ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ).sqrt < ε := by
  by_contra hfr
  rw [Filter.not_frequently] at hfr
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hfr
  -- choose `r` with `20 < r ε` and `N0 ≤ r`
  obtain ⟨m, hm⟩ := exists_nat_gt (20 / ε)
  set r := m + N0 + 1 with hr
  have hr1 : 1 ≤ r := by omega
  apply key hA r hr1
  intro j hj
  have hj' := Finset.mem_Ico.1 hj
  have hrj : r ≤ j := by nlinarith
  have hj1 : 1 ≤ j := le_trans hr1 hrj
  have h4j : 4 ≤ 4 ^ j := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
  have hjN : N0 ≤ 4 ^ j - 1 := by
    have : j < 4 ^ j := Nat.lt_pow_self (by norm_num)
    omega
  have hx := hN0 (4 ^ j - 1) hjN
  push Not at hx
  -- `√(4^j - 1) ≥ 2^j / 2`
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hcast : (((4 ^ j - 1 : ℕ)) : ℝ) = (2 ^ j : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2j1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hsq : (2 ^ j : ℝ) / 2 ≤ (((4 ^ j - 1 : ℕ)) : ℝ).sqrt := by
    rw [hcast]
    apply Real.le_sqrt_of_sq_le
    have h22 : (2 : ℝ) ≤ 2 ^ j := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj1
    have : (4 : ℝ) ≤ (2 ^ j) ^ 2 := by nlinarith
    rw [div_pow]
    norm_num
    linarith
  have hsqpos : 0 < (((4 ^ j - 1 : ℕ)) : ℝ).sqrt := lt_of_lt_of_le (by positivity) hsq
  -- `A(4^j) ≥ ε √(4^j - 1)`
  have hc : ε * (((4 ^ j - 1 : ℕ)) : ℝ).sqrt ≤ (cnt A 0 (4 ^ j) : ℝ) := by
    have h1 := (le_div_iff₀ hsqpos).1 hx
    have h2 : ((A ∩ Icc 1 (4 ^ j - 1)).ncard : ℝ) ≤ (cnt A 0 (4 ^ j) : ℝ) := by
      have := ncard_Icc_le_cnt A (4 ^ j - 1)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact_mod_cast this
    linarith
  have hεr : 20 < (r : ℝ) * ε := by
    have hmr : (m : ℝ) ≤ r := by exact_mod_cast (by omega : m ≤ r)
    have := (div_lt_iff₀ hε).1 hm
    nlinarith
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  rw [div_lt_div_iff₀ hrpos h2j]
  nlinarith [mul_le_mul_of_nonneg_left hsq hε.le]

end Erdos41SidonFC

namespace Erdos41

open Erdos41SidonFC

-- `hA` is not needed: the liminf is `0` for every Sidon set (a finite set has ratio → 0).
set_option linter.unusedVariables false in
/--
Erdős proved that if the pairwise sums $a+b$ are all distinct aside from the trivial
coincidences, then
$$\liminf_{N \to \infty} \frac{\lvert A \cap \{1,\ldots,N\}\rvert}{N^{1/2}}=0.$$
-/
theorem erdos_41.variants.pairwise (A : Set ℕ) (hA₂ : NtupleCondition A 2) (hA : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ).sqrt) = 0 := by
  have hS := isSidon_of_ntuple hA₂
  have hnn : ∀ N : ℕ, (0 : ℝ) ≤ (A ∩ Icc 1 N).ncard / (N : ℝ).sqrt := fun N => by positivity
  have hbdd : IsBoundedUnder (· ≥ ·) atTop
      (fun N : ℕ => ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ).sqrt) :=
    isBoundedUnder_of ⟨0, hnn⟩
  have hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ => ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ).sqrt) :=
    ⟨1, fun a ha => by
      rw [eventually_map] at ha
      obtain ⟨x, h1, h2⟩ := ((frequently_lt hS one_pos).and_eventually ha).exists
      exact h2.trans h1.le⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact Filter.liminf_le_of_frequently_le ((frequently_lt hS hε).mono fun _ h => h.le) hbdd
  · exact Filter.le_liminf_of_le hcob (Eventually.of_forall hnn)

end Erdos41
