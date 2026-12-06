/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import FormalConjecturesProofs.Erdos418CototientFC

/-!
# Erdős Problem 338: Restricted Orders of Additive Bases

Clean-room formal proofs of solved variants from Erdős Problem 338:
- `Erdos338.erdos_338.variants.bateman`
- `Erdos338.erdos_338.variants.kelly`
- `Erdos338.erdos_338.variants.kelly_lowerDensity`
- `Erdos338.erdos_338.variants.squares`
- `Erdos338.erdos_338.variants.hegyvari_hennecart_plagne`
-/

@[expose] public section

namespace Erdos338

open Filter

def HasOrder (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = m

def HasRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ t ∧ ∑ x ∈ S, x = m

noncomputable def basisOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : HasOrder A h), (h : ℕ∞)

noncomputable def restrictedOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : HasRestrictedOrder A t), (t : ℕ∞)

section Helpers

open scoped Matrix

private lemma basisOrder_eq_of {A : Set ℕ} {k : ℕ}
    (hk : HasOrder A k) (hmin : ∀ h < k, ¬ HasOrder A h) :
    basisOrder A = k := by
  apply le_antisymm
  · exact iInf₂_le k hk
  · refine le_iInf₂ fun h hh => ?_
    exact_mod_cast (not_lt.mp fun hlt => hmin h hlt hh)

private lemma restrictedOrder_eq_of {A : Set ℕ} {k : ℕ}
    (hk : HasRestrictedOrder A k) (hmin : ∀ t < k, ¬ HasRestrictedOrder A t) :
    restrictedOrder A = k := by
  apply le_antisymm
  · exact iInf₂_le k hk
  · refine le_iInf₂ fun t ht => ?_
    exact_mod_cast (not_lt.mp fun hlt => hmin t hlt ht)

/-! ### Part 1: Bateman's example (`erdos_338.variants.bateman`) -/

private lemma bateman_multiset_mod {h : ℕ} (S : Multiset ℕ)
    (hS : ∀ x ∈ S, x ∈ insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) :
    ∃ q : ℕ, S.sum = S.count 1 + h * q := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    have ha : a = 1 ∨ (0 < a ∧ h ∣ a) := by simpa using hS a (Multiset.mem_cons_self a s)
    obtain ⟨q, hq⟩ := ih (fun x hx => hS x (Multiset.mem_cons_of_mem hx))
    rcases ha with rfl | ⟨_, ⟨c, rfl⟩⟩
    · refine ⟨q, ?_⟩
      simp only [Multiset.sum_cons, Multiset.count_cons_self, hq]
      omega
    · by_cases h1 : h * c = 1
      · refine ⟨q, ?_⟩
        rw [h1]
        simp only [Multiset.sum_cons, Multiset.count_cons_self, hq]
        omega
      · refine ⟨c + q, ?_⟩
        rw [Multiset.sum_cons, Multiset.count_cons_of_ne (Ne.symm h1), hq]
        ring

private lemma bateman_count_eq_card_sum {S : Multiset ℕ} (h : S.count 1 = S.card) :
    S.sum = S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a = 1
    · subst ha
      have hs : s.count 1 = s.card := by
        simp only [Multiset.count_cons_self, Multiset.card_cons] at h
        omega
      simp only [Multiset.sum_cons, Multiset.card_cons, ih hs]
      omega
    · exfalso
      have hc : (a ::ₘ s).count 1 = s.count 1 := Multiset.count_cons_of_ne (Ne.symm ha) s
      have hle : s.count 1 ≤ s.card := Multiset.count_le_card 1 s
      rw [hc, Multiset.card_cons] at h
      omega

private lemma bateman_finset_mod {h : ℕ} (hh : 2 ≤ h) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x ∈ insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) :
    (∑ x ∈ S, x) % h = 0 ∨ (∑ x ∈ S, x) % h = 1 := by
  have hdiv : h ∣ ∑ x ∈ S.erase 1, x := by
    apply Finset.dvd_sum
    intro x hx
    have hxS : x ∈ S := Finset.mem_of_mem_erase hx
    have hx1 : x ≠ 1 := Finset.ne_of_mem_erase hx
    rcases hS x hxS with rfl | ⟨_, hdvd⟩
    · exact absurd rfl hx1
    · exact hdvd
  obtain ⟨q, hq⟩ := hdiv
  by_cases h1 : 1 ∈ S
  · have hsum : ∑ x ∈ S, x = 1 + ∑ x ∈ S.erase 1, x := (Finset.add_sum_erase S id h1).symm
    rw [hsum, hq]
    right
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have herase : S.erase 1 = S := Finset.erase_eq_of_notMem h1
    rw [← herase, hq]
    left
    exact Nat.mul_mod_right h q

theorem erdos_338.variants.bateman (h : ℕ) (hh : 3 ≤ h) :
    basisOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) = h ∧
      ¬ ∃ t, HasRestrictedOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) t := by
  set A : Set ℕ := insert 1 {x : ℕ | 0 < x ∧ h ∣ x}
  refine ⟨basisOrder_eq_of ?_ ?_, ?_⟩
  · rw [HasOrder, Filter.eventually_atTop]
    refine ⟨h, fun m hm => ?_⟩
    set q := m / h
    set r := m % h
    have hq : 0 < q := Nat.div_pos hm (by omega)
    have hr : r < h := Nat.mod_lt m (by omega)
    refine ⟨(h * q) ::ₘ Multiset.replicate r 1, ?_, ?_, ?_⟩
    · intro x hx
      rw [Multiset.mem_cons] at hx
      rcases hx with rfl | hx
      · right; exact ⟨Nat.mul_pos (by omega) hq, dvd_mul_right h q⟩
      · rw [Multiset.mem_replicate] at hx
        left; exact hx.2
    · simp only [Multiset.card_cons, Multiset.card_replicate]
      omega
    · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
      exact Nat.div_add_mod m h
  · intro k hk hord
    rw [HasOrder, Filter.eventually_atTop] at hord
    obtain ⟨N, hN⟩ := hord
    let m := h * (N + 1) + (h - 1)
    have hm : N ≤ m := by dsimp only [m]; nlinarith
    obtain ⟨S, hSA, hcard, hsum⟩ := hN m hm
    obtain ⟨q, hq⟩ := bateman_multiset_mod S hSA
    have hmod1 : m % h = h - 1 := by
      dsimp only [m]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : S.sum % h = (S.count 1) % h := by
      rw [hq, Nat.add_mul_mod_self_left]
    rw [hsum] at hmod2
    have hcount_ge : h - 1 ≤ S.count 1 := by
      have : (S.count 1) % h = h - 1 := by omega
      have hle : (S.count 1) % h ≤ S.count 1 := Nat.mod_le _ _
      omega
    have hcount_le : S.count 1 ≤ S.card := Multiset.count_le_card 1 S
    have heq : S.count 1 = S.card := by omega
    have hsum_eq := bateman_count_eq_card_sum heq
    have hm_gt : h ≤ h * (N + 1) := Nat.le_mul_of_pos_right h (Nat.succ_pos N)
    dsimp only [m] at hsum
    omega
  · rintro ⟨t, ht⟩
    rw [HasRestrictedOrder, Filter.eventually_atTop] at ht
    obtain ⟨N, hN⟩ := ht
    let m := h * N + 2
    have hm : N ≤ m := by dsimp only [m]; nlinarith
    obtain ⟨S, hSA, _, hsum⟩ := hN m hm
    have hmod := bateman_finset_mod (by omega) S hSA
    rw [hsum] at hmod
    have hm_mod : m % h = 2 := by
      dsimp only [m]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega

/-! ### Part 2: Hegyvári–Hennecart–Plagne construction (`erdos_338.variants.hegyvari_hennecart_plagne`) -/

private def binWeight : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + binWeight ((n + 1) / 2)

private lemma binWeight_eq (n : ℕ) : binWeight n = n % 2 + binWeight (n / 2) := by
  cases n with
  | zero => simp [binWeight]
  | succ k => rw [binWeight]

private lemma binWeight_succ_le (n : ℕ) : binWeight (n + 1) ≤ binWeight n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [binWeight_eq (n + 1), binWeight_eq n]
    by_cases hpar : n % 2 = 0
    · have h1 : (n + 1) % 2 = 1 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      rw [h1, h2, hpar]
      omega
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      rw [h1, h2]
      have := ih (n / 2) hlt
      omega

private lemma binWeight_add_two_pow_le (j : ℕ) :
    ∀ n : ℕ, binWeight (n + 2 ^ j) ≤ binWeight n + 1 := by
  induction j with
  | zero =>
    intro n; simpa using binWeight_succ_le n
  | succ j ih =>
    intro n
    rw [binWeight_eq (n + 2 ^ (j + 1)), binWeight_eq n]
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have hmod : (n + 2 ^ (j + 1)) % 2 = n % 2 := by rw [hpow]; omega
    have hdiv : (n + 2 ^ (j + 1)) / 2 = n / 2 + 2 ^ j := by rw [hpow]; omega
    rw [hmod, hdiv]
    have := ih (n / 2)
    omega

private lemma binWeight_add_two_pow_of_lt :
    ∀ m x : ℕ, x < 2 ^ m → binWeight (x + 2 ^ m) = binWeight x + 1 := by
  intro m
  induction m with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0
    rw [pow_zero, zero_add, binWeight_eq 1]
    simp [binWeight]
  | succ m ih =>
    intro x hx
    rw [binWeight_eq (x + 2 ^ (m + 1)), binWeight_eq x]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hmod : (x + 2 ^ (m + 1)) % 2 = x % 2 := by rw [hpow]; omega
    have hdiv : (x + 2 ^ (m + 1)) / 2 = x / 2 + 2 ^ m := by rw [hpow]; omega
    have hlt : x / 2 < 2 ^ m := by rw [hpow] at hx; omega
    rw [hmod, hdiv, ih (x / 2) hlt]
    omega

private lemma binWeight_two_pow_sub_one (m : ℕ) : binWeight (2 ^ m - 1) = m := by
  induction m with
  | zero => simp [binWeight]
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have heq : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    rw [binWeight_eq (2 ^ (m + 1) - 1), heq]
    have hmod : (2 * (2 ^ m - 1) + 1) % 2 = 1 := by omega
    have hdiv : (2 * (2 ^ m - 1) + 1) / 2 = 2 ^ m - 1 := by omega
    rw [hmod, hdiv, ih]
    omega

private def hhpWeight (m n : ℕ) : ℕ :=
  n / 2 ^ m + binWeight (n % 2 ^ m)

private lemma hhpWeight_add_two_pow_le {m j : ℕ} (hj : j ≤ m) (n : ℕ) :
    hhpWeight m (n + 2 ^ j) ≤ hhpWeight m n + 1 := by
  unfold hhpWeight
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  by_cases hjm : j = m
  · subst hjm
    rw [Nat.add_div_right n hpos, Nat.add_mod_right]
    omega
  · have hjlt : j < m := lt_of_le_of_ne hj hjm
    have h2j_lt : 2 ^ j < 2 ^ m := Nat.pow_lt_pow_right (by decide) hjlt
    set q := n / 2 ^ m
    set r := n % 2 ^ m
    have hn : n = 2 ^ m * q + r := (Nat.div_add_mod n (2 ^ m)).symm
    have hr : r < 2 ^ m := Nat.mod_lt n hpos
    by_cases hsum : r + 2 ^ j < 2 ^ m
    · have hdiv : (n + 2 ^ j) / 2 ^ m = q := by
        rw [hn, add_assoc, Nat.mul_add_div hpos, Nat.div_eq_of_lt hsum, add_zero]
      have hmod : (n + 2 ^ j) % 2 ^ m = r + 2 ^ j := by
        rw [hn, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum]
      rw [hdiv, hmod]
      have := binWeight_add_two_pow_le j r
      omega
    · set r' := r + 2 ^ j - 2 ^ m
      have hr'_lt : r' < 2 ^ m := by omega
      have hsplit : n + 2 ^ j = 2 ^ m * (q + 1) + r' := by
        rw [hn, mul_add, mul_one]; omega
      have hdiv : (n + 2 ^ j) / 2 ^ m = q + 1 := by
        rw [hsplit, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr'_lt, add_zero]
      have hmod : (n + 2 ^ j) % 2 ^ m = r' := by
        rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hr'_lt]
      rw [hdiv, hmod]
      have hbw1 : binWeight (r + 2 ^ j) ≤ binWeight r + 1 := binWeight_add_two_pow_le j r
      have hbw2 : binWeight (r' + 2 ^ m) = binWeight r' + 1 :=
        binWeight_add_two_pow_of_lt m r' hr'_lt
      have hr'_eq : r' + 2 ^ m = r + 2 ^ j := by omega
      rw [hr'_eq] at hbw2
      omega

private lemma hhpWeight_multiset_le {m : ℕ} (S : Multiset ℕ)
    (hS : ∀ y ∈ S, y = 0 ∨ ∃ j ≤ m, y = 2 ^ j) :
    hhpWeight m S.sum ≤ S.card := by
  induction S using Multiset.induction_on with
  | empty => simp [hhpWeight, binWeight]
  | cons a s ih =>
    have ha := hS a (Multiset.mem_cons_self a s)
    have hs := ih (fun y hy => hS y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.sum_cons, Multiset.card_cons, add_comm a s.sum]
    rcases ha with rfl | ⟨j, hj, rfl⟩
    · simp only [add_zero]; omega
    · exact (hhpWeight_add_two_pow_le hj s.sum).trans (by omega)

private lemma exists_finset_two_pow_sum :
    ∀ m d : ℕ, d < 2 ^ m →
      ∃ J : Finset ℕ, (∀ j ∈ J, j < m) ∧ ∑ j ∈ J, 2 ^ j = d := by
  intro m
  induction m with
  | zero =>
    intro d hd
    have hd0 : d = 0 := by omega
    subst hd0
    exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    intro d hd
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    by_cases hlt : d < 2 ^ m
    · obtain ⟨J, hJ, hsum⟩ := ih d hlt
      exact ⟨J, fun j hj => Nat.lt_succ_of_lt (hJ j hj), hsum⟩
    · obtain ⟨J, hJ, hsum⟩ := ih (d - 2 ^ m) (by omega)
      have hm_not : m ∉ J := fun hm => absurd (hJ m hm) (lt_irrefl m)
      refine ⟨insert m J, ?_, ?_⟩
      · intro j hj
        rw [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hJ j hj)
      · rw [Finset.sum_insert hm_not, hsum]
        omega

private lemma exists_finset_two_pow_pos_sum {m d : ℕ} (hd : d < 2 ^ (m + 1)) :
    ∃ J : Finset ℕ, (∀ j ∈ J, 1 ≤ j ∧ j ≤ m) ∧
      J.card ≤ m ∧ d % 2 + ∑ j ∈ J, 2 ^ j = d := by
  have hhalf : d / 2 < 2 ^ m := by
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  obtain ⟨J₀, hJ₀, hsum₀⟩ := exists_finset_two_pow_sum m (d / 2) hhalf
  set J := J₀.image (· + 1)
  refine ⟨J, ?_, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    have := hJ₀ i hi
    omega
  · have hsub : J₀ ⊆ Finset.range m := fun i hi => Finset.mem_range.mpr (hJ₀ i hi)
    calc J.card ≤ J₀.card := Finset.card_image_le
      _ ≤ (Finset.range m).card := Finset.card_le_card hsub
      _ = m := Finset.card_range m
  · have hsumJ : ∑ j ∈ J, 2 ^ j = 2 * ∑ i ∈ J₀, 2 ^ i := by
      rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsumJ, hsum₀]
    omega

private lemma sum_two_pow_Icc (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, 2 ^ j = 2 ^ (m + 1) - 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have h1 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have h2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    omega

private lemma hhp_finset_mod_bound {m : ℕ} (S : Finset ℕ)
    (hS : ∀ x ∈ S, x ∈ (Finset.Icc 1 m).image (fun j => 2 ^ j) ∨
      x % (3 * 2 ^ m) = 0 ∨ x % (3 * 2 ^ m) = 1) :
    ∃ q : ℕ, ∑ x ∈ S, x = (3 * 2 ^ m) * q +
      (∑ x ∈ S ∩ (Finset.Icc 1 m).image (fun j => 2 ^ j), x) +
      (S.filter (fun x => x % (3 * 2 ^ m) = 1)).card := by
  set M := 3 * 2 ^ m
  set F := (Finset.Icc 1 m).image (fun j => 2 ^ j)
  have hF_mod : ∀ x ∈ F, 2 ≤ x ∧ x < M := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_Icc] at hj
    have h1 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj.1
    have h2 : 2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hj.2
    have h3 : 0 < 2 ^ m := Nat.two_pow_pos m
    omega
  have hdisj1 : Disjoint (S ∩ F) (S.filter (fun x => x % M = 1)) := by
    rw [Finset.disjoint_left]
    intro x hxF hx1
    have hlt := hF_mod x (Finset.mem_inter.mp hxF).2
    have hm1 := (Finset.mem_filter.mp hx1).2
    rw [Nat.mod_eq_of_lt hlt.2] at hm1
    omega
  have hdisj2 : Disjoint ((S ∩ F) ∪ S.filter (fun x => x % M = 1))
      (S.filter (fun x => x % M = 0)) := by
    rw [Finset.disjoint_left]
    intro x hxL hx0
    have hm0 := (Finset.mem_filter.mp hx0).2
    rw [Finset.mem_union] at hxL
    rcases hxL with hxF | hx1
    · have hlt := hF_mod x (Finset.mem_inter.mp hxF).2
      rw [Nat.mod_eq_of_lt hlt.2] at hm0
      omega
    · have hm1 := (Finset.mem_filter.mp hx1).2
      omega
  have hunion : S = ((S ∩ F) ∪ S.filter (fun x => x % M = 1)) ∪
      S.filter (fun x => x % M = 0) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
    constructor
    · intro hx
      rcases hS x hx with hF | h0 | h1
      · left; left; exact ⟨hx, hF⟩
      · right; exact ⟨hx, h0⟩
      · left; right; exact ⟨hx, h1⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hsum0 : M ∣ ∑ x ∈ S.filter (fun x => x % M = 0), x :=
    Finset.dvd_sum fun x hx => Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hx).2
  obtain ⟨q₀, hq₀⟩ := hsum0
  have hsum1 : ∃ q₁ : ℕ, ∑ x ∈ S.filter (fun x => x % M = 1), x =
      M * q₁ + (S.filter (fun x => x % M = 1)).card := by
    refine ⟨∑ x ∈ S.filter (fun x => x % M = 1), (x / M), ?_⟩
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hm1 := (Finset.mem_filter.mp hx).2
    have hdiv := Nat.div_add_mod x M
    omega
  obtain ⟨q₁, hq₁⟩ := hsum1
  refine ⟨q₀ + q₁, ?_⟩
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, hq₀, hq₁]
  ring

theorem erdos_338.variants.hegyvari_hennecart_plagne :
    ∀ k : ℕ, 2 ≤ k → ∃ A : Set ℕ,
      basisOrder A = k ∧ restrictedOrder A = (2 ^ (k - 2) + k - 1 : ℕ) := by
  intro k hk
  set m := k - 2 with hm_def
  have hkm : k = m + 2 := by omega
  have htarget : 2 ^ (k - 2) + k - 1 = 2 ^ m + m + 1 := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [← hm_def]; omega
  set M := 3 * 2 ^ m with hM_def
  set F : Finset ℕ := (Finset.Icc 1 m).image (fun j => 2 ^ j)
  set A : Set ℕ := {x : ℕ | x ∈ F ∨ x % M = 0 ∨ x % M = 1}
  have hMpos : 0 < M := Nat.mul_pos (by decide) (Nat.two_pow_pos m)
  have hF_bounds : ∀ x ∈ F, 2 ≤ x ∧ x < M := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_Icc] at hj
    have h1 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj.1
    have h2 : 2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hj.2
    have h3 : 0 < 2 ^ m := Nat.two_pow_pos m
    omega
  refine ⟨A, ?_, ?_⟩
  · -- Part A: basisOrder A = k
    apply basisOrder_eq_of
    · -- HasOrder A k
      rw [HasOrder, Filter.eventually_atTop]
      refine ⟨0, fun n _ => ?_⟩
      set q := n / M
      set r := n % M
      have hr_lt : r < M := Nat.mod_lt n hMpos
      have hn : n = M * q + r := (Nat.div_add_mod n M).symm
      by_cases hm0 : m = 0
      · have hk2 : k = 2 := by omega
        have hM3 : M = 3 := by simp [M, hm0]
        have hr3 : r < 3 := by omega
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr0 | hr1 | hr2
        · refine ⟨{M * q}, ?_, ?_, ?_⟩
          · intro x hx; rw [Multiset.mem_singleton] at hx; subst hx
            right; left; exact Nat.mul_mod_right M q
          · simp; omega
          · simp; omega
        · refine ⟨{M * q + 1}, ?_, ?_, ?_⟩
          · intro x hx; rw [Multiset.mem_singleton] at hx; subst hx
            right; right; rw [Nat.mul_add_mod, hM3]
          · simp; omega
          · simp; omega
        · refine ⟨(M * q + 1) ::ₘ {1}, ?_, ?_, ?_⟩
          · intro x hx
            rw [Multiset.mem_cons, Multiset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · right; right; rw [Nat.mul_add_mod, hM3]
            · right; right; rw [hM3]
          · simp; omega
          · simp; omega
      · -- m ≥ 1
        have hm1 : 1 ≤ m := by omega
        set c := r / 2 ^ m
        set d := r % 2 ^ m
        have hc : c ≤ 2 := by
          have h2m : 0 < 2 ^ m := Nat.two_pow_pos m
          have hlt3 : r < 2 ^ m * 3 := by rw [mul_comm]; exact hr_lt
          have := Nat.div_lt_of_lt_mul hlt3
          omega
        have hd_lt : d < 2 ^ m := Nat.mod_lt r (Nat.two_pow_pos m)
        have hdm : d < 2 ^ ((m - 1) + 1) := by rwa [Nat.sub_add_cancel hm1]
        obtain ⟨J, hJ_mem, hJ_card, hJ_sum⟩ := exists_finset_two_pow_pos_sum hdm
        set S : Multiset ℕ :=
          (M * q + d % 2) ::ₘ (Multiset.replicate c (2 ^ m) + (J.val.map (fun j => 2 ^ j)))
        refine ⟨S, ?_, ?_, ?_⟩
        · intro x hx
          simp only [S, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_replicate,
            Multiset.mem_map] at hx
          rcases hx with rfl | ⟨_, rfl⟩ | ⟨j, hj, rfl⟩
          · have hdm2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
            have hMgt1 : 1 < M := by have := Nat.two_pow_pos m; omega
            rcases hdm2 with h0 | h1
            · right; left; rw [h0, add_zero]; exact Nat.mul_mod_right M q
            · right; right; rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hMgt1]
          · left
            exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, le_refl m⟩, rfl⟩
          · left
            have hj' := hJ_mem j (Finset.mem_def.mpr hj)
            exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩, rfl⟩
        · simp only [S, Multiset.card_cons, Multiset.card_add, Multiset.card_replicate,
            Multiset.card_map]
          have : J.val.card = J.card := rfl
          omega
        · simp only [S, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate,
            smul_eq_mul]
          have hmap_sum : (J.val.map (fun j => 2 ^ j)).sum = ∑ j ∈ J, 2 ^ j := rfl
          rw [hmap_sum]
          have hr_eq : r = 2 ^ m * c + d := (Nat.div_add_mod r (2 ^ m)).symm
          have hcm : c * 2 ^ m = 2 ^ m * c := Nat.mul_comm c (2 ^ m)
          omega
    · -- ∀ h < k, ¬ HasOrder A h
      intro h hh hord
      rw [HasOrder, Filter.eventually_atTop] at hord
      obtain ⟨N, hN⟩ := hord
      let n := M * (N + 1) + (M - 1)
      have hn : N ≤ n := by dsimp only [n]; nlinarith
      obtain ⟨S, hSA, hcard, hsum⟩ := hN n hn
      set S' := S.map (· % M)
      have hS'_mem : ∀ y ∈ S', y = 0 ∨ ∃ j ≤ m, y = 2 ^ j := by
        intro y hy
        rw [Multiset.mem_map] at hy
        obtain ⟨x, hxS, rfl⟩ := hy
        rcases hSA x hxS with hxF | hx0 | hx1
        · rw [Finset.mem_image] at hxF
          obtain ⟨j, hj, rfl⟩ := hxF
          rw [Finset.mem_Icc] at hj
          have hlt := (hF_bounds (2 ^ j) (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr hj, rfl⟩)).2
          right; exact ⟨j, hj.2, Nat.mod_eq_of_lt hlt⟩
        · left; exact hx0
        · right; exact ⟨0, Nat.zero_le m, by simpa using hx1⟩
      have hmod_eq : S'.sum % M = S.sum % M := by
        clear hS'_mem hSA hcard hsum
        induction S using Multiset.induction_on with
        | empty => simp [S']
        | cons a s ih =>
          simp only [S', Multiset.map_cons, Multiset.sum_cons] at ih ⊢
          rw [Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]
      have hn_mod : n % M = M - 1 := by
        dsimp only [n]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hsum, hn_mod] at hmod_eq
      set t := S'.sum / M
      have hS'_sum : S'.sum = M * t + (M - 1) := by
        have h := Nat.div_add_mod S'.sum M
        rw [hmod_eq] at h
        exact h.symm
      have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
      have hdecomp : S'.sum = 2 ^ m * (3 * t + 2) + (2 ^ m - 1) := by
        rw [hS'_sum, hM_def]
        have h1 : 3 * 2 ^ m * t = 2 ^ m * (3 * t) := by ring
        have h2 : 2 ^ m * (3 * t + 2) = 2 ^ m * (3 * t) + 2 * 2 ^ m := by ring
        omega
      have hw : hhpWeight m S'.sum = (3 * t + 2) + m := by
        unfold hhpWeight
        rw [hdecomp, Nat.mul_add_div h2m_pos, Nat.div_eq_of_lt (by omega), add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), binWeight_two_pow_sub_one]
      have hle := hhpWeight_multiset_le S' hS'_mem
      rw [hw, Multiset.card_map] at hle
      omega
  · -- Part B: restrictedOrder A = 2 ^ m + m + 1
    rw [htarget]
    apply restrictedOrder_eq_of
    · -- HasRestrictedOrder A (2 ^ m + m + 1)
      rw [HasRestrictedOrder, Filter.eventually_atTop]
      set T := 2 ^ m + m + 1
      refine ⟨M * ((T + 2) * (T + 2)), fun n hn => ?_⟩
      set q := n / M
      set r := n % M
      have hr_lt : r < M := Nat.mod_lt n hMpos
      have hn_eq : n = M * q + r := (Nat.div_add_mod n M).symm
      have hq_ge : (T + 2) * (T + 2) ≤ q := by
        have : M * ((T + 2) * (T + 2)) ≤ M * q + r := by omega
        nlinarith
      by_cases hr_small : r < 2 ^ (m + 1)
      · obtain ⟨J, hJ_mem, hJ_card, hJ_sum⟩ := exists_finset_two_pow_pos_sum hr_small
        set G := J.image (fun j => 2 ^ j)
        let L := M * q + r % 2
        have hG_sub : ∀ x ∈ G, x ∈ F := by
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨j, hj, rfl⟩ := hx
          exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr (hJ_mem j hj), rfl⟩
        have hL_gt : ∀ x ∈ G, x < L := by
          intro x hx
          have hlt := (hF_bounds x (hG_sub x hx)).2
          have hq1 : 1 ≤ q := by nlinarith
          have hMq : M ≤ M * q := Nat.le_mul_of_pos_right M hq1
          dsimp only [L]
          omega
        have hL_not : L ∉ G := fun h => absurd (hL_gt L h) (lt_irrefl L)
        refine ⟨insert L G, ?_, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · have hMgt1 : 1 < M := by have := Nat.two_pow_pos m; omega
            have hr2 : r % 2 = 0 ∨ r % 2 = 1 := by omega
            rcases hr2 with h0 | h1
            · right; left; dsimp only [L]; rw [h0, add_zero]; exact Nat.mul_mod_right M q
            · right; right; dsimp only [L]; rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hMgt1]
          · left; exact hG_sub x hx
        · rw [Finset.card_insert_of_notMem hL_not]
          have hGcard : G.card ≤ J.card := Finset.card_image_le
          have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          omega
        · rw [Finset.sum_insert hL_not]
          have hGsum : ∑ x ∈ G, x = ∑ j ∈ J, 2 ^ j :=
            Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective (by decide) h)
          rw [hGsum]
          dsimp only [L]
          omega
      · -- 2 ^ (m + 1) ≤ r < 3 * 2 ^ m
        have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have h2mp1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        set r' := r - (2 ^ (m + 1) - 2)
        have hr'_ge : 2 ≤ r' := by omega
        have hr'_le : r' ≤ 2 ^ m + 1 := by omega
        have hinj : Function.Injective (fun i => M * i + 1) := by
          intro a b hab
          dsimp only at hab
          have h1 : M * a = M * b := by omega
          exact Nat.eq_of_mul_eq_mul_left hMpos h1
        set ones : Finset ℕ := (Finset.range (r' - 1)).image (fun i => M * i + 1)
        have hones_card : ones.card = r' - 1 := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
        have hones_sum : ∑ x ∈ ones, x = M * (∑ i ∈ Finset.range (r' - 1), i) + (r' - 1) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_add_distrib,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        have hF_sum : ∑ x ∈ F, x = 2 ^ (m + 1) - 2 := by
          rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective (by decide) h)]
          exact sum_two_pow_Icc m
        have hF_card : F.card = m := by
          rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by decide)),
            Nat.card_Icc]
          omega
        set idxSum := ∑ i ∈ Finset.range (r' - 1), i
        have hidx_lt : idxSum + r' < q := by
          have hsum_le : idxSum ≤ (r' - 1) * (r' - 1) := by
            calc idxSum ≤ ∑ _i ∈ Finset.range (r' - 1), (r' - 1) :=
                  Finset.sum_le_sum fun i hi => le_of_lt (Finset.mem_range.mp hi)
              _ = (r' - 1) * (r' - 1) := by simp [smul_eq_mul]
          have hr'1 : r' - 1 ≤ T := by omega
          have hsq : (r' - 1) * (r' - 1) ≤ T * T := Nat.mul_le_mul hr'1 hr'1
          have hr'T : r' ≤ T := by omega
          nlinarith
        let L := M * (q - idxSum) + 1
        have hdisj_F_ones : Disjoint F ones := by
          rw [Finset.disjoint_left]
          intro x hxF hx1
          have hlt := hF_bounds x hxF
          rw [Finset.mem_image] at hx1
          obtain ⟨i, _, rfl⟩ := hx1
          have hMgt1 : 1 < M := by omega
          have hm1 : (M * i + 1) % M = 1 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hMgt1]
          rw [Nat.mod_eq_of_lt hlt.2] at hm1
          omega
        have hL_not_F : L ∉ F := by
          intro hLF
          have hlt := (hF_bounds L hLF).2
          have hsub : 1 ≤ q - idxSum := by omega
          dsimp only [L] at hlt
          nlinarith
        have hL_not_ones : L ∉ ones := by
          intro hL1
          rw [Finset.mem_image] at hL1
          obtain ⟨i, hi, hiL⟩ := hL1
          rw [Finset.mem_range] at hi
          have heq : i = q - idxSum := hinj hiL
          omega
        have hL_not : L ∉ F ∪ ones := by
          rw [Finset.mem_union]
          exact not_or.mpr ⟨hL_not_F, hL_not_ones⟩
        refine ⟨insert L (F ∪ ones), ?_, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert, Finset.mem_union] at hx
          have hMgt1 : 1 < M := by omega
          rcases hx with rfl | hxF | hx1
          · right; right; dsimp only [L]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hMgt1]
          · left; exact hxF
          · rw [Finset.mem_image] at hx1
            obtain ⟨i, _, rfl⟩ := hx1
            right; right; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hMgt1]
        · rw [Finset.card_insert_of_notMem hL_not, Finset.card_union_of_disjoint hdisj_F_ones,
            hF_card, hones_card]
          omega
        · rw [Finset.sum_insert hL_not, Finset.sum_union hdisj_F_ones, hF_sum, hones_sum]
          have hqM : M * (q - idxSum) + M * idxSum = M * q := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          dsimp only [L]
          omega
    · -- ∀ t < 2 ^ m + m + 1, ¬ HasRestrictedOrder A t
      intro t ht hord
      rw [HasRestrictedOrder, Filter.eventually_atTop] at hord
      obtain ⟨N, hN⟩ := hord
      let n := M * (N + 1) + (M - 1)
      have hn : N ≤ n := by dsimp only [n]; nlinarith
      obtain ⟨S, hSA, hcard, hsum⟩ := hN n hn
      obtain ⟨q, hq⟩ := hhp_finset_mod_bound S hSA
      set SF := S ∩ F
      set S1 := S.filter (fun x => x % M = 1)
      set R := (∑ x ∈ SF, x) + S1.card
      have hmod : R % M = (M - 1) := by
        have h1 : n % M = M - 1 := by
          dsimp only [n]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have h2 : n = M * q + R := by
          rw [← hsum, hq, ← hM_def]
          dsimp only [R, SF, S1]
          omega
        rw [h2, Nat.mul_add_mod] at h1
        exact h1
      have hR_ge : M - 1 ≤ R := by
        have := Nat.mod_le R M; omega
      have hdisj : Disjoint SF S1 := by
        rw [Finset.disjoint_left]
        intro x hxF hx1
        have hlt := hF_bounds x (Finset.mem_inter.mp hxF).2
        have hm1 := (Finset.mem_filter.mp hx1).2
        rw [Nat.mod_eq_of_lt hlt.2] at hm1
        omega
      have hsub_S : SF ∪ S1 ⊆ S := by
        intro x hx
        rw [Finset.mem_union] at hx
        rcases hx with hx | hx
        · exact (Finset.mem_inter.mp hx).1
        · exact (Finset.mem_filter.mp hx).1
      have hcards : SF.card + S1.card ≤ S.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub_S
      have hSF_sum : ∑ x ∈ SF, x = (∑ x ∈ SF, (x - 1)) + SF.card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hge := (hF_bounds x (Finset.mem_inter.mp hx).2).1
        omega
      have hSF_le_F : ∑ x ∈ SF, (x - 1) ≤ ∑ x ∈ F, (x - 1) :=
        Finset.sum_le_sum_of_subset Finset.inter_subset_right
      have hF_sub1 : ∑ x ∈ F, (x - 1) + F.card = ∑ x ∈ F, x := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hge := (hF_bounds x hx).1
        omega
      have hF_sum : ∑ x ∈ F, x = 2 ^ (m + 1) - 2 := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective (by decide) h)]
        exact sum_two_pow_Icc m
      have hF_card : F.card = m := by
        rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by decide)),
          Nat.card_Icc]
        omega
      have h2mp1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      dsimp only [R] at hR_ge
      rw [hM_def] at hR_ge
      omega

/-! ### Part 3: Kelly's theorems (`erdos_338.variants.kelly` & `kelly_lowerDensity`) -/

private def HasRep (A : Set ℕ) (k n : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ k ∧ ∑ x ∈ S, x = n

private lemma hasRep_mono {A : Set ℕ} {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (h : HasRep A k₁ n) :
    HasRep A k₂ n := by
  obtain ⟨S, hSA, hcard, hsum⟩ := h
  exact ⟨S, hSA, hcard.trans hk, hsum⟩

private lemma hasRep_of_mem {A : Set ℕ} {n : ℕ} (hn : n ∈ A) : HasRep A 1 n :=
  ⟨{n}, fun x hx => by rw [Finset.mem_singleton] at hx; rwa [hx], by simp, by simp⟩

private lemma hasOrder_two_unpack {A : Set ℕ} (hA : HasOrder A 2) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, n ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, a + b = n := by
  rw [HasOrder, Filter.eventually_atTop] at hA
  obtain ⟨N, hN⟩ := hA
  refine ⟨max N 1, le_max_right N 1, fun n hn => ?_⟩
  obtain ⟨S, hSA, hcard, hsum⟩ := hN n (le_trans (le_max_left N 1) hn)
  have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hc with h0 | h1 | h2
  · rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hsum
    have : 1 ≤ n := le_trans (le_max_right N 1) hn
    omega
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h1
    simp only [Multiset.sum_singleton] at hsum
    subst hsum
    left; exact hSA a (Multiset.mem_singleton_self a)
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h2
    simp only [Multiset.sum_pair] at hsum
    right
    exact ⟨a, hSA a (by simp), b, hSA b (by simp), hsum⟩

private lemma odd_hasRep_two {A : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    {n : ℕ} (hn : N₀ ≤ n) (hodd : n % 2 = 1) : HasRep A 2 n := by
  rcases hN₀ n hn with hmem | ⟨a, ha, b, hb, hab⟩
  · exact hasRep_mono (by decide) (hasRep_of_mem hmem)
  · have hne : a ≠ b := by rintro rfl; omega
    refine ⟨{a, b}, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hne]
    · rw [Finset.sum_pair hne, hab]

private lemma exists_odd_mem {A : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, a + b = n) :
    ∃ y ∈ A, y % 2 = 1 := by
  have hrep := odd_hasRep_two hN₀ (n := 2 * N₀ + 1) (by omega) (by omega)
  obtain ⟨S, hSA, _, hsum⟩ := hrep
  by_contra hall
  push Not at hall
  have heven : ∀ x ∈ S, 2 ∣ x := fun x hx => by
    have := hall x (hSA x hx); omega
  have hdiv : 2 ∣ ∑ x ∈ S, x := Finset.dvd_sum heven
  rw [hsum] at hdiv
  omega

private lemma mem_of_erase_card_le_one {A : Set ℕ} {S : Finset ℕ} {y v : ℕ}
    (hSA : ∀ x ∈ S, x ∈ A) (hcard : S.card ≤ 2) (hy : y ∈ S)
    (hsum : ∑ x ∈ S, x = y + v) (hv : 0 < v) : v ∈ A := by
  have herase_sum : ∑ x ∈ S.erase y, x = v := by
    have h := Finset.add_sum_erase S id hy
    simp only [id_eq] at h
    omega
  have herase_card : (S.erase y).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hy]; omega
  have hne : (S.erase y).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at herase_sum
    omega
  have hcard1 : (S.erase y).card = 1 := by
    have := Finset.card_pos.mpr hne; omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
  rw [hz, Finset.sum_singleton] at herase_sum
  subst herase_sum
  exact hSA z (Finset.mem_of_mem_erase (by rw [hz]; exact Finset.mem_singleton_self z))

private lemma even_not_hasRep_three_sub {A : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    {y m : ℕ} (hyA : y ∈ A) (hy_odd : y % 2 = 1)
    (hm_even : m % 2 = 0) (hm_gt : 2 * y + N₀ < m) (hnot : ¬ HasRep A 3 m) :
    m - 2 * y ∈ A := by
  have hrep := odd_hasRep_two hN₀ (n := m - y) (by omega) (by omega)
  obtain ⟨S, hSA, hcard, hsum⟩ := hrep
  have hyS : y ∈ S := by
    by_contra hynot
    apply hnot
    refine ⟨insert y S, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hyA
      · exact hSA x hx
    · rw [Finset.card_insert_of_notMem hynot]; omega
    · rw [Finset.sum_insert hynot, hsum]; omega
  exact mem_of_erase_card_le_one hSA hcard hyS (by omega) (by omega)

private lemma even_not_hasRep_two_half {A : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    {m : ℕ} (hm : N₀ ≤ m) (hnot : ¬ HasRep A 2 m) :
    m % 2 = 0 ∧ m / 2 ∈ A := by
  have hm_even : m % 2 = 0 := by
    by_contra hodd
    exact hnot (odd_hasRep_two hN₀ hm (by omega))
  refine ⟨hm_even, ?_⟩
  rcases hN₀ m hm with hmem | ⟨a, ha, b, hb, hab⟩
  · exact absurd (hasRep_mono (by decide) (hasRep_of_mem hmem)) hnot
  · have heq : a = b := by
      by_contra hne
      apply hnot
      refine ⟨{a, b}, ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hne]
      · rw [Finset.sum_pair hne, hab]
    subst heq
    have hdiv : m / 2 = a := by omega
    rwa [hdiv]

private lemma kelly_of_good_pair {A : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, n ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    {x y : ℕ} (hxA : x ∈ A) (hx_even : x % 2 = 0)
    (hyA : y ∈ A) (hy_odd : y % 2 = 1)
    (h2xy : N₀ ≤ 2 * x + y) (hx2y : HasRep A 3 (x + 2 * y)) :
    HasRestrictedOrder A 4 := by
  rw [HasRestrictedOrder, Filter.eventually_atTop]
  refine ⟨2 * (2 * x + y) + 2 * (x + 2 * y) + N₀ + 1, fun m hm => ?_⟩
  by_cases hpar : m % 2 = 1
  · exact hasRep_mono (by decide) (odd_hasRep_two hN₀ (by omega) hpar)
  · have hm_even : m % 2 = 0 := by omega
    have hxy_ne : x ≠ y := by omega
    have hrep := odd_hasRep_two hN₀ (n := m - (x + y)) (by omega) (by omega)
    obtain ⟨S, hSA, hcard, hsum⟩ := hrep
    by_cases hxS : x ∈ S
    · have hvA : m - (2 * x + y) ∈ A :=
        mem_of_erase_card_le_one hSA hcard hxS (by omega) (by omega)
      obtain ⟨T, hTA, hTcard, hTsum⟩ := odd_hasRep_two hN₀ h2xy (by omega)
      set v := m - (2 * x + y)
      have hv_not : v ∉ T := by
        intro hvT
        have hle : v ≤ ∑ t ∈ T, t := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hvT
        omega
      refine ⟨insert v T, ?_, ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · exact hvA
        · exact hTA z hz
      · rw [Finset.card_insert_of_notMem hv_not]; omega
      · rw [Finset.sum_insert hv_not, hTsum]; omega
    · by_cases hyS : y ∈ S
      · have hvA : m - (x + 2 * y) ∈ A :=
          mem_of_erase_card_le_one hSA hcard hyS (by omega) (by omega)
        obtain ⟨T, hTA, hTcard, hTsum⟩ := hx2y
        set v := m - (x + 2 * y)
        have hv_not : v ∉ T := by
          intro hvT
          have hle : v ≤ ∑ t ∈ T, t := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hvT
          omega
        refine ⟨insert v T, ?_, ?_, ?_⟩
        · intro z hz
          rw [Finset.mem_insert] at hz
          rcases hz with rfl | hz
          · exact hvA
          · exact hTA z hz
        · rw [Finset.card_insert_of_notMem hv_not]; omega
        · rw [Finset.sum_insert hv_not, hTsum]; omega
      · have hx_not : x ∉ insert y S := by
          rw [Finset.mem_insert]; exact not_or.mpr ⟨hxy_ne, hxS⟩
        refine ⟨insert x (insert y S), ?_, ?_, ?_⟩
        · intro z hz
          rw [Finset.mem_insert, Finset.mem_insert] at hz
          rcases hz with rfl | rfl | hz
          · exact hxA
          · exact hyA
          · exact hSA z hz
        · rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hyS]; omega
        · rw [Finset.sum_insert hx_not, Finset.sum_insert hyS, hsum]; omega

theorem erdos_338.variants.kelly (A : Set ℕ) (hA : HasOrder A 2) :
    HasRestrictedOrder A 4 := by
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := hasOrder_two_unpack hA
  by_cases hR3 : HasRestrictedOrder A 3
  · rw [HasRestrictedOrder, Filter.eventually_atTop] at hR3 ⊢
    obtain ⟨M, hM⟩ := hR3
    exact ⟨M, fun m hm => hasRep_mono (by decide) (hM m hm)⟩
  · obtain ⟨y₀, hy₀A, hy₀_odd⟩ := exists_odd_mem hN₀
    by_cases huniq : ∀ y ∈ A, y % 2 = 1 → y = y₀
    · -- Only one odd element y₀ in A: every large even integer is in A!
      rw [HasRestrictedOrder, Filter.eventually_atTop]
      refine ⟨N₀ + y₀ + 1, fun m hm => ?_⟩
      by_cases hpar : m % 2 = 1
      · exact hasRep_mono (by decide) (odd_hasRep_two hN₀ (by omega) hpar)
      · have hrep := odd_hasRep_two hN₀ (n := m + y₀) (by omega) (by omega)
        obtain ⟨S, hSA, hcard, hsum⟩ := hrep
        have hy₀S : y₀ ∈ S := by
          by_contra hnot
          have heven : ∀ x ∈ S, 2 ∣ x := fun x hx => by
            by_contra hodd
            have h1 : x % 2 = 1 := by omega
            exact hnot (huniq x (hSA x hx) h1 ▸ hx)
          have hdiv : 2 ∣ ∑ x ∈ S, x := Finset.dvd_sum heven
          rw [hsum] at hdiv
          omega
        have hmA : m ∈ A := mem_of_erase_card_le_one hSA hcard hy₀S (by omega) (by omega)
        exact hasRep_mono (by decide) (hasRep_of_mem hmA)
    · -- At least two distinct odd elements y₁ < y₂ in A
      push Not at huniq
      obtain ⟨y', hy'A, hy'_odd, hy'_ne⟩ := huniq
      obtain ⟨y₁, y₂, hy₁A, hy₁_odd, hy₂A, hy₂_odd, hy_lt⟩ :
          ∃ y₁ y₂, y₁ ∈ A ∧ y₁ % 2 = 1 ∧ y₂ ∈ A ∧ y₂ % 2 = 1 ∧ y₁ < y₂ := by
        rcases lt_or_gt_of_ne hy'_ne with hlt | hgt
        · exact ⟨y', y₀, hy'A, hy'_odd, hy₀A, hy₀_odd, hlt⟩
        · exact ⟨y₀, y', hy₀A, hy₀_odd, hy'A, hy'_odd, hgt⟩
      -- Since ¬ HasRestrictedOrder A 3, pick a large even k with ¬ HasRep A 3 k
      have hk_exists : ∃ k > 2 * y₂ + 2 * y₁ + N₀, k % 2 = 0 ∧ ¬ HasRep A 3 k := by
        by_contra hno
        push Not at hno
        apply hR3
        rw [HasRestrictedOrder, Filter.eventually_atTop]
        refine ⟨2 * y₂ + 2 * y₁ + N₀ + 1, fun m hm => ?_⟩
        by_cases hpar : m % 2 = 1
        · exact hasRep_mono (by decide) (odd_hasRep_two hN₀ (by omega) hpar)
        · exact hno m (by omega) (by omega)
      obtain ⟨k, hk_gt, hk_even, hk_not⟩ := hk_exists
      set x₀ := k - 2 * y₁
      have hx₀A : x₀ ∈ A := even_not_hasRep_three_sub hN₀ hy₁A hy₁_odd hk_even (by omega) hk_not
      have hx₀_even : x₀ % 2 = 0 := by omega
      have hx₀_ge : 2 * y₂ + N₀ < x₀ := by omega
      by_cases hpair : ∃ x ∈ A, x % 2 = 0 ∧ x₀ ≤ x ∧
          (HasRep A 3 (x + 2 * y₁) ∨ HasRep A 3 (x + 2 * y₂))
      · obtain ⟨x, hxA, hx_even, hx_ge, hx_rep⟩ := hpair
        rcases hx_rep with h1 | h2
        · exact kelly_of_good_pair hN₀ hxA hx_even hy₁A hy₁_odd (by omega) h1
        · exact kelly_of_good_pair hN₀ hxA hx_even hy₂A hy₂_odd (by omega) h2
      · exfalso
        push Not at hpair
        set d := 2 * y₂ - 2 * y₁
        have hd_pos : 0 < d := by omega
        have hd_even : d % 2 = 0 := by omega
        have hstep : ∀ x ∈ A, x % 2 = 0 → x₀ ≤ x → x + d ∈ A := fun x hxA hxe hxge => by
          have hnot2 : ¬ HasRep A 3 (x + 2 * y₂) := (hpair x hxA hxe hxge).2
          have hsub := even_not_hasRep_three_sub hN₀ hy₁A hy₁_odd
            (m := x + 2 * y₂) (by omega) (by omega) hnot2
          have heq : x + 2 * y₂ - 2 * y₁ = x + d := by omega
          rwa [heq] at hsub
        have hx₁A : x₀ + d ∈ A := hstep x₀ hx₀A hx₀_even (le_refl x₀)
        have hx₂A : x₀ + 2 * d ∈ A := by
          have := hstep (x₀ + d) hx₁A (by omega) (by omega)
          have heq : x₀ + d + d = x₀ + 2 * d := by omega
          rwa [heq] at this
        have hx₃A : x₀ + 3 * d ∈ A := by
          have := hstep (x₀ + 2 * d) hx₂A (by omega) (by omega)
          have heq : x₀ + 2 * d + d = x₀ + 3 * d := by omega
          rwa [heq] at this
        have hx₄A : x₀ + 4 * d ∈ A := by
          have := hstep (x₀ + 3 * d) hx₃A (by omega) (by omega)
          have heq : x₀ + 3 * d + d = x₀ + 4 * d := by omega
          rwa [heq] at this
        have haA : (x₀ + 2 * y₁) / 2 ∈ A :=
          (even_not_hasRep_two_half hN₀ (by omega) fun h =>
            (hpair x₀ hx₀A hx₀_even (le_refl x₀)).1 (hasRep_mono (by decide) h)).2
        have hbA : (x₀ + 4 * d + 2 * y₁) / 2 ∈ A :=
          (even_not_hasRep_two_half hN₀ (by omega) fun h =>
            (hpair (x₀ + 4 * d) hx₄A (by omega) (by omega)).1 (hasRep_mono (by decide) h)).2
        set a := (x₀ + 2 * y₁) / 2
        set b := (x₀ + 4 * d + 2 * y₁) / 2
        have hab_ne : a ≠ b := by omega
        have hab_sum : a + b = x₀ + 2 * d + 2 * y₁ := by omega
        have hrep2 : HasRep A 3 (x₀ + 2 * d + 2 * y₁) := by
          refine ⟨{a, b}, ?_, ?_, ?_⟩
          · intro z hz
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · rw [Finset.card_pair hab_ne]; decide
          · rw [Finset.sum_pair hab_ne, hab_sum]
        exact (hpair (x₀ + 2 * d) hx₂A (by omega) (by omega)).1 hrep2

theorem erdos_338.variants.kelly_lowerDensity (A : Set ℕ) (hA : HasOrder A 2)
    (hd : 0 < A.lowerDensity) : HasRestrictedOrder A 3 := by
  classical
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := hasOrder_two_unpack hA
  set δ : ℝ := A.lowerDensity / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < A.lowerDensity := by dsimp only [δ]; linarith
  have hbdd : atTop.IsBoundedUnder (· ≥ ·) (fun b : ℕ => A.partialDensity Set.univ b) :=
    Filter.isBoundedUnder_of ⟨0, fun b => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  have hev : ∀ᶠ b : ℕ in atTop, δ < A.partialDensity Set.univ b :=
    Filter.eventually_lt_of_lt_liminf hδ_lt hbdd
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  have hdens : ∀ b ≥ max M₀ 1, δ * (b : ℝ) ≤ (((Finset.range b).filter (· ∈ A)).card : ℝ) := by
    intro b hb
    have hb_pos : 0 < b := lt_of_lt_of_le (by omega) hb
    have hlt := hM₀ b (le_trans (le_max_left M₀ 1) hb)
    have e1 : (A ∩ Set.univ) ∩ Set.Iio b = ↑((Finset.range b).filter (· ∈ A)) := by
      ext x; simp [and_comm]
    have e2 : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(Finset.range b) := by
      ext x; simp
    simp only [Set.partialDensity, e1, e2, Set.ncard_coe_finset, Finset.card_range] at hlt
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb_pos
    exact le_of_lt ((lt_div_iff₀ hbR).mp hlt)
  set U : Set ℕ := {u : ℕ | u ∈ A ∧ ¬ HasRep A 2 (2 * u)}
  have hU_3ap : ThreeAPFree U := by
    intro a ha b hb c hc habc
    by_contra hne
    have hac : a ≠ c := by omega
    apply hb.2
    refine ⟨{a, c}, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha.1
      · exact hc.1
    · rw [Finset.card_pair hac]
    · rw [Finset.sum_pair hac]; omega
  set ε : ℝ := δ / 16
  have hε_pos : 0 < ε := by positivity
  set K : ℕ := cornersTheoremBound (ε / 3)
  have hU_bound : ∀ n ≥ K, (((Finset.range n).filter (· ∈ U)).card : ℝ) < ε * n := by
    intro n hn
    by_contra hge
    push Not at hge
    have hsub : (Finset.range n).filter (· ∈ U) ⊆ Finset.range n := Finset.filter_subset _ _
    have h3ap : ThreeAPFree (((Finset.range n).filter (· ∈ U) : Finset ℕ) : Set ℕ) :=
      hU_3ap.mono (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
    exact roth_3ap_theorem_nat ε hε_pos hn _ hsub hge h3ap
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt ((δ + (N₀ : ℝ)) / (δ / 8))
  rw [HasRestrictedOrder, Filter.eventually_atTop]
  refine ⟨max (4 * max M₀ 1 + 4 * N₀ + 4) (max K (M₂ + 1)), fun m hm => ?_⟩
  by_cases hpar : m % 2 = 1
  · exact hasRep_mono (by decide) (odd_hasRep_two hN₀ (by omega) hpar)
  · by_contra hnot
    have hm_even : m % 2 = 0 := by omega
    set q := m / 4
    have hq_ge1 : max M₀ 1 ≤ q := by omega
    have hq_geN : N₀ ≤ q := by omega
    have hm_geK : K ≤ m := by omega
    set S_A := (Finset.Ico N₀ q).filter (· ∈ A)
    set S_U := (Finset.range m).filter (· ∈ U)
    set S_case1 := S_A.filter (fun a => ¬ HasRep A 2 (m - a))
    set S_case2 := S_A.filter (fun a => HasRep A 2 (m - a))
    have hcard_split : S_A.card ≤ S_case1.card + S_case2.card := by
      have hsub : S_A ⊆ S_case1 ∪ S_case2 := by
        intro a ha
        rw [Finset.mem_union]
        by_cases h2 : HasRep A 2 (m - a)
        · right; exact Finset.mem_filter.mpr ⟨ha, h2⟩
        · left; exact Finset.mem_filter.mpr ⟨ha, h2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard1 : S_case1.card ≤ S_U.card := by
      refine Finset.card_le_card_of_injOn (fun a => (m - a) / 2) ?_ ?_
      · intro a ha
        have ha' := Finset.mem_filter.mp ha
        have haIco := Finset.mem_Ico.mp (Finset.mem_filter.mp ha'.1).1
        have hhalf := even_not_hasRep_two_half hN₀ (m := m - a) (by omega) ha'.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), hhalf.2, ?_⟩
        have heq : 2 * ((m - a) / 2) = m - a := by omega
        rw [heq]; exact ha'.2
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 := even_not_hasRep_two_half hN₀ (m := m - a₁)
          (by have := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).1; omega)
          (Finset.mem_filter.mp ha₁).2
        have h2 := even_not_hasRep_two_half hN₀ (m := m - a₂)
          (by have := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1; omega)
          (Finset.mem_filter.mp ha₂).2
        have hi1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).1
        have hi2 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1
        dsimp only at heq
        omega
    have hcard2 : S_case2.card ≤ S_U.card := by
      refine Finset.card_le_card fun a ha => ?_
      have ha' := Finset.mem_filter.mp ha
      have haA := Finset.mem_filter.mp ha'.1
      have haIco := Finset.mem_Ico.mp haA.1
      obtain ⟨T, hTA, hTcard, hTsum⟩ := ha'.2
      have haT : a ∈ T := by
        by_contra hanot
        apply hnot
        refine ⟨insert a T, ?_, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact haA.2
          · exact hTA x hx
        · rw [Finset.card_insert_of_notMem hanot]; omega
        · rw [Finset.sum_insert hanot, hTsum]; omega
      have hzA : m - 2 * a ∈ A :=
        mem_of_erase_card_le_one hTA hTcard haT (by omega) (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), haA.2, ?_⟩
      intro h2a
      obtain ⟨W, hWA, hWcard, hWsum⟩ := h2a
      set z := m - 2 * a
      have hz_not : z ∉ W := by
        intro hzW
        have hle : z ≤ ∑ w ∈ W, w := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hzW
        omega
      apply hnot
      refine ⟨insert z W, ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact hzA
        · exact hWA x hx
      · rw [Finset.card_insert_of_notMem hz_not]; omega
      · rw [Finset.sum_insert hz_not, hWsum]; omega
    have hS_A_lower : ((Finset.range q).filter (· ∈ A)).card ≤ S_A.card + N₀ := by
      have hsub : (Finset.range q).filter (· ∈ A) ⊆ S_A ∪ Finset.range N₀ := by
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        have haq := Finset.mem_range.mp ha'.1
        rw [Finset.mem_union]
        by_cases hlt : a < N₀
        · right; exact Finset.mem_range.mpr hlt
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, haq⟩, ha'.2⟩
      calc ((Finset.range q).filter (· ∈ A)).card
          ≤ (S_A ∪ Finset.range N₀).card := Finset.card_le_card hsub
        _ ≤ S_A.card + (Finset.range N₀).card := Finset.card_union_le _ _
        _ = S_A.card + N₀ := by rw [Finset.card_range]
    have hlow : δ * (q : ℝ) ≤ (S_A.card : ℝ) + N₀ := by
      have h1 := hdens q hq_ge1
      have h2 : (((Finset.range q).filter (· ∈ A)).card : ℝ) ≤ (S_A.card : ℝ) + N₀ := by
        exact_mod_cast hS_A_lower
      linarith
    have hup : (S_A.card : ℝ) < 2 * (ε * (m : ℝ)) := by
      have h1 : (S_A.card : ℝ) ≤ 2 * (S_U.card : ℝ) := by
        have : S_A.card ≤ 2 * S_U.card := by omega
        exact_mod_cast this
      have h2 : (S_U.card : ℝ) < ε * (m : ℝ) := hU_bound m hm_geK
      linarith
    have hq_real : (m : ℝ) / 4 - 1 ≤ (q : ℝ) := by
      have hnat : m ≤ 4 * q + 3 := by omega
      have hR : (m : ℝ) ≤ 4 * (q : ℝ) + 3 := by exact_mod_cast hnat
      linarith
    have hm_gt : (δ + (N₀ : ℝ)) / (δ / 8) < (m : ℝ) := by
      have hnat : M₂ < m := by omega
      have hR : (M₂ : ℝ) < (m : ℝ) := by exact_mod_cast hnat
      linarith
    have hδ8_pos : 0 < δ / 8 := by linarith
    have hm_mul : δ + (N₀ : ℝ) < (m : ℝ) * (δ / 8) := (div_lt_iff₀ hδ8_pos).mp hm_gt
    have hε_eq : 2 * (ε * (m : ℝ)) = (δ / 8) * (m : ℝ) := by dsimp only [ε]; ring
    have hδq : δ * ((m : ℝ) / 4 - 1) ≤ δ * (q : ℝ) :=
      mul_le_mul_of_nonneg_left hq_real (le_of_lt hδ_pos)
    linarith

/-! ### Part 4: Squares (`erdos_338.variants.squares`) via Ankeny's three-squares proof -/

private lemma sq_mod_eight (a : ℕ) :
    a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have hlt := Nat.mod_lt a (by decide : 0 < 8)
  rw [Nat.pow_mod]
  interval_cases (a % 8) <;> decide

private lemma sq_mod_sixteen (a : ℕ) :
    a ^ 2 % 16 = 0 ∨ a ^ 2 % 16 = 1 ∨ a ^ 2 % 16 = 4 ∨ a ^ 2 % 16 = 9 := by
  have hlt := Nat.mod_lt a (by decide : 0 < 16)
  rw [Nat.pow_mod]
  interval_cases (a % 16) <;> decide

private lemma ne_of_two_sq_add_sq_mod16 {a b m : ℕ}
    (h : 2 * a ^ 2 + b ^ 2 = m)
    (hm : m % 8 = 5 ∨ m % 16 = 10 ∨ m % 16 = 14) : False := by
  have ha := sq_mod_sixteen a
  have hb := sq_mod_sixteen b
  omega

private lemma sq_mod_eight_odd_iff (x : ℕ) :
    (x % 2 = 1 → x ^ 2 % 8 = 1) ∧ (x % 2 = 0 → x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4) := by
  have hlt := Nat.mod_lt x (by decide : 0 < 8)
  constructor <;> intro hx
  · rw [Nat.pow_mod]
    have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  · rw [Nat.pow_mod]
    have : x % 8 = 0 ∨ x % 8 = 2 ∨ x % 8 = 4 ∨ x % 8 = 6 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide

private lemma even_of_sum_four_sq_mod_eight {a b c d : ℕ}
    (h : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 8 = 0) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 := by
  have ha := sq_mod_eight_odd_iff a
  have hb := sq_mod_eight_odd_iff b
  have hc := sq_mod_eight_odd_iff c
  have hd := sq_mod_eight_odd_iff d
  have hmod : (a ^ 2 % 8 + b ^ 2 % 8 + c ^ 2 % 8 + d ^ 2 % 8) % 8 = 0 := by omega
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1 <;>
  rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1 <;>
  rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
  · exact ⟨ha0, hb0, hc0, hd0⟩
  all_goals
    try (have := ha.1 ha1)
    try (have := ha.2 ha0)
    try (have := hb.1 hb1)
    try (have := hb.2 hb0)
    try (have := hc.1 hc1)
    try (have := hc.2 hc0)
    try (have := hd.1 hd1)
    try (have := hd.2 hd0)
    omega

private lemma multiset_card_le_three_sq {S : Multiset ℕ}
    (hS : ∀ x ∈ S, x ∈ Set.range (fun k : ℕ => k ^ 2)) (hcard : S.card ≤ 3) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = S.sum := by
  have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hc with h0 | h1 | h2 | h3
  · rw [Multiset.card_eq_zero.mp h0]
    exact ⟨0, 0, 0, by simp⟩
  · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp h1
    obtain ⟨a, rfl⟩ := hS x (Multiset.mem_singleton_self x)
    exact ⟨a, 0, 0, by simp⟩
  · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp h2
    obtain ⟨a, rfl⟩ := hS x (by simp)
    obtain ⟨b, rfl⟩ := hS y (by simp)
    exact ⟨a, b, 0, by simp⟩
  · obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.mp h3
    obtain ⟨a, rfl⟩ := hS x (by simp)
    obtain ⟨b, rfl⟩ := hS y (by simp)
    obtain ⟨c, rfl⟩ := hS z (by simp)
    exact ⟨a, b, c, by simp; ring⟩

private lemma finset_card_le_four_sq {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ∈ Set.range (fun k : ℕ => k ^ 2)) (hcard : S.card ≤ 4) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = ∑ x ∈ S, x ∧
      ∀ x ∈ S, x = a ^ 2 ∨ x = b ^ 2 ∨ x = c ^ 2 ∨ x = d ^ 2 := by
  have hlen : S.toList.length ≤ 4 := by rwa [Finset.length_toList]
  have hsum : S.toList.sum = ∑ x ∈ S, x := Finset.sum_toList S
  have hmem : ∀ x ∈ S.toList, x ∈ S := fun x hx => Finset.mem_toList.mp hx
  match hL : S.toList with
  | [] =>
    refine ⟨0, 0, 0, 0, ?_, fun x hx => ?_⟩
    · rw [← hsum, hL]; simp
    · have : x ∈ S.toList := Finset.mem_toList.mpr hx
      rw [hL] at this; simp at this
  | [x₁] =>
    obtain ⟨a, rfl⟩ := hS x₁ (hmem x₁ (by rw [hL]; simp))
    refine ⟨a, 0, 0, 0, ?_, fun x hx => ?_⟩
    · rw [← hsum, hL]; simp
    · have : x ∈ S.toList := Finset.mem_toList.mpr hx
      rw [hL] at this; simp at this; left; exact this
  | [x₁, x₂] =>
    obtain ⟨a, rfl⟩ := hS x₁ (hmem x₁ (by rw [hL]; simp))
    obtain ⟨b, rfl⟩ := hS x₂ (hmem x₂ (by rw [hL]; simp))
    refine ⟨a, b, 0, 0, ?_, fun x hx => ?_⟩
    · rw [← hsum, hL]; simp
    · have : x ∈ S.toList := Finset.mem_toList.mpr hx
      rw [hL] at this; simp at this
      rcases this with rfl | rfl
      · left; rfl
      · right; left; rfl
  | [x₁, x₂, x₃] =>
    obtain ⟨a, rfl⟩ := hS x₁ (hmem x₁ (by rw [hL]; simp))
    obtain ⟨b, rfl⟩ := hS x₂ (hmem x₂ (by rw [hL]; simp))
    obtain ⟨c, rfl⟩ := hS x₃ (hmem x₃ (by rw [hL]; simp))
    refine ⟨a, b, c, 0, ?_, fun x hx => ?_⟩
    · rw [← hsum, hL]; simp; ring
    · have : x ∈ S.toList := Finset.mem_toList.mpr hx
      rw [hL] at this; simp at this
      rcases this with rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
  | [x₁, x₂, x₃, x₄] =>
    obtain ⟨a, rfl⟩ := hS x₁ (hmem x₁ (by rw [hL]; simp))
    obtain ⟨b, rfl⟩ := hS x₂ (hmem x₂ (by rw [hL]; simp))
    obtain ⟨c, rfl⟩ := hS x₃ (hmem x₃ (by rw [hL]; simp))
    obtain ⟨d, rfl⟩ := hS x₄ (hmem x₄ (by rw [hL]; simp))
    refine ⟨a, b, c, d, ?_, fun x hx => ?_⟩
    · rw [← hsum, hL]; simp; ring
    · have : x ∈ S.toList := Finset.mem_toList.mpr hx
      rw [hL] at this; simp at this
      rcases this with rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
  | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hL] at hlen; simp at hlen; omega

private lemma not_four_distinct_squares_two_mul_four_pow (k : ℕ) :
    ¬ ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ Set.range (fun n : ℕ => n ^ 2)) ∧
      S.card ≤ 4 ∧ ∑ x ∈ S, x = 2 * 4 ^ k := by
  induction k with
  | zero =>
    rintro ⟨S, hS, _, hsum⟩
    simp only [pow_zero, mul_one] at hsum
    have hsub : S ⊆ ({0, 1} : Finset ℕ) := by
      intro x hx
      have hle : x ≤ 2 := by
        have h1 := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
        simp only [id_eq] at h1
        omega
      obtain ⟨a, rfl⟩ := hS x hx
      have ha : a ≤ 1 := by nlinarith
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp
    have hsum_le : ∑ x ∈ S, x ≤ ∑ x ∈ ({0, 1} : Finset ℕ), x :=
      Finset.sum_le_sum_of_subset hsub
    simp at hsum_le
    omega
  | succ k ih =>
    rintro ⟨S, hS, hcard, hsum⟩
    obtain ⟨a, b, c, d, habcd, hmem⟩ := finset_card_le_four_sq hS hcard
    have hmod8 : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 8 = 0 := by
      rw [habcd, hsum]
      have : 2 * 4 ^ (k + 1) = 8 * 4 ^ k := by ring
      rw [this]; exact Nat.mul_mod_right 8 (4 ^ k)
    obtain ⟨ha, hb, hc, hd⟩ := even_of_sum_four_sq_mod_eight hmod8
    have hdiv4 : ∀ x ∈ S, 4 ∣ x := by
      intro x hx
      rcases hmem x hx with rfl | rfl | rfl | rfl
      · refine ⟨(a / 2) ^ 2, ?_⟩; have h1 : a = 2 * (a / 2) := by omega
        calc a ^ 2 = (2 * (a / 2)) ^ 2 := by rw [← h1]
          _ = 4 * (a / 2) ^ 2 := by ring
      · refine ⟨(b / 2) ^ 2, ?_⟩; have h1 : b = 2 * (b / 2) := by omega
        calc b ^ 2 = (2 * (b / 2)) ^ 2 := by rw [← h1]
          _ = 4 * (b / 2) ^ 2 := by ring
      · refine ⟨(c / 2) ^ 2, ?_⟩; have h1 : c = 2 * (c / 2) := by omega
        calc c ^ 2 = (2 * (c / 2)) ^ 2 := by rw [← h1]
          _ = 4 * (c / 2) ^ 2 := by ring
      · refine ⟨(d / 2) ^ 2, ?_⟩; have h1 : d = 2 * (d / 2) := by omega
        calc d ^ 2 = (2 * (d / 2)) ^ 2 := by rw [← h1]
          _ = 4 * (d / 2) ^ 2 := by ring
    set S' := S.image (· / 4)
    apply ih
    refine ⟨S', ?_, (Finset.card_image_le).trans hcard, ?_⟩
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hxS, rfl⟩ := hy
      obtain ⟨r, rfl⟩ := hS x hxS
      have hr4 : 4 ∣ r ^ 2 := hdiv4 (r ^ 2) hxS
      have hr2 : r % 2 = 0 := by
        by_contra hodd
        have h1 : r ^ 2 % 4 = 1 := by
          have hr1 : r = 2 * (r / 2) + 1 := by omega
          have hr2' : r ^ 2 = 4 * ((r / 2) ^ 2 + r / 2) + 1 := by nlinarith
          omega
        omega
      refine ⟨r / 2, ?_⟩
      have hr1 : r = 2 * (r / 2) := by omega
      have hr2' : r ^ 2 = 4 * (r / 2) ^ 2 := by nlinarith
      dsimp only
      omega
    · have hinj : Set.InjOn (· / 4) (S : Set ℕ) := by
        intro x₁ hx₁ x₂ hx₂ hdiv
        dsimp only at hdiv
        obtain ⟨k₁, hk₁⟩ := hdiv4 x₁ hx₁
        obtain ⟨k₂, hk₂⟩ := hdiv4 x₂ hx₂
        omega
      have h4sum : 4 * ∑ y ∈ S', y = ∑ x ∈ S, x := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨k₀, hk₀⟩ := hdiv4 x hx
        omega
      have : 2 * 4 ^ (k + 1) = 4 * (2 * 4 ^ k) := by ring
      omega

/-! #### Ankeny's 1957 proof of Legendre's three-squares theorem for `m % 8 ∈ {2, 5, 6}` -/

private lemma exists_sq_mul_squarefree (m : ℕ) (hm : 0 < m) :
    ∃ s m₀ : ℕ, Squarefree m₀ ∧ 0 < m₀ ∧ s ^ 2 * m₀ = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsf : Squarefree m
    · exact ⟨1, m, hsf, hm, by ring⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      obtain ⟨d, hdvd, hnu⟩ := hsf
      have hd2 : 2 ≤ d := by
        by_contra hlt
        rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
        · simp at hdvd; omega
        · exact hnu isUnit_one
      obtain ⟨m', hm'⟩ := hdvd
      have hm'_pos : 0 < m' := by
        by_contra h0
        have : m' = 0 := by omega
        subst this; simp at hm'; omega
      have hm'_lt : m' < m := by
        have h4 : 4 ≤ d * d := by nlinarith
        nlinarith
      obtain ⟨s', m₀, hsf₀, hm₀_pos, heq⟩ := ih m' hm'_lt hm'_pos
      refine ⟨d * s', m₀, hsf₀, hm₀_pos, ?_⟩
      calc (d * s') ^ 2 * m₀ = d * d * (s' ^ 2 * m₀) := by ring
        _ = d * d * m' := by rw [heq]
        _ = m := hm'.symm

private lemma prod_primeFactors_of_squarefree {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    ∏ l ∈ d.primeFactors, l = d := by
  have hfac := Nat.prod_primeFactors_pow_factorization hd0
  conv_rhs => rw [hfac]
  refine Finset.prod_congr rfl fun l hl => ?_
  have hle : d.factorization l ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ d.factorization l := by omega
    have hpow : l ^ 2 ∣ d := (Nat.Prime.pow_dvd_iff_le_factorization
      (Nat.prime_of_mem_primeFactors hl) hd0).mpr h2
    have hsq : l * l ∣ d := by rwa [sq] at hpow
    exact (Nat.prime_of_mem_primeFactors hl).not_isUnit (hd l hsq)
  have hpos : 0 < d.factorization l :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization d ▸ hl))
  have heq1 : d.factorization l = 1 := by omega
  rw [heq1, pow_one]

private lemma exists_coprime_jacobi_eq_neg_one {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) :
    ∃ c : ℕ, l.Coprime c ∧ jacobiSym (c : ℤ) l = jacobiSym (-1 : ℤ) l := by
  have : Fact l.Prime := ⟨hl⟩
  have hl_odd : Odd l := hl.odd_of_ne_two hl2
  by_cases h4 : l % 4 = 1
  · refine ⟨1, Nat.coprime_one_right l, ?_⟩
    rw [Nat.cast_one, jacobiSym.one_left, jacobiSym.at_neg_one hl_odd,
      ZMod.χ₄_nat_one_mod_four h4]
  · have h43 : l % 4 = 3 := by
      have := hl_odd; obtain ⟨k, rfl⟩ := this; omega
    have hchar : ringChar (ZMod l) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]; exact hl2
    obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare hchar
    refine ⟨z.val, ?_, ?_⟩
    · have hz0 : z ≠ 0 := by
        intro h0; subst h0; exact hz ⟨0, by simp⟩
      have hval_pos : 0 < z.val := Nat.pos_of_ne_zero fun h => hz0 ((ZMod.val_eq_zero z).mp h)
      have hval_lt : z.val < l := z.val_lt
      exact (hl.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hval_pos hval_lt)
    · have hcast : ((z.val : ℤ) : ZMod l) = z := by simp
      have hns : ¬ IsSquare ((z.val : ℤ) : ZMod l) := by rwa [hcast]
      have hj : jacobiSym (z.val : ℤ) l = -1 :=
        (ZMod.nonsquare_iff_jacobiSym_eq_neg_one).mpr hns
      rw [hj, jacobiSym.at_neg_one hl_odd, ZMod.χ₄_nat_three_mod_four h43]

private lemma exists_crt_jacobi (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime ∧ l ≠ 2)
    (r8 : ℕ) (hr8 : r8 % 2 = 1) :
    ∃ r : ℕ, r % 8 = r8 % 8 ∧
      ∀ l ∈ S, l.Coprime r ∧ jacobiSym (r : ℤ) l = jacobiSym (-1 : ℤ) l := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨r8, rfl, by simp⟩
  | @insert l S hl_not ih =>
    have hS' : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have ⟨hl_prime, hl_ne2⟩ := hS l (Finset.mem_insert_self l S)
    obtain ⟨r₀, hr₀_8, hr₀_S⟩ := ih hS'
    obtain ⟨c, hc_cop, hc_jac⟩ := exists_coprime_jacobi_eq_neg_one hl_prime hl_ne2
    set Q := 8 * ∏ q ∈ S, q
    have hcop_Ql : Q.Coprime l := by
      rw [Nat.coprime_comm, hl_prime.coprime_iff_not_dvd]
      intro hdvd
      rcases hl_prime.dvd_mul.mp hdvd with h8 | hprod
      · have : l ∣ 2 ^ 3 := h8
        have : l ∣ 2 := hl_prime.dvd_of_dvd_pow this
        have := Nat.le_of_dvd (by decide) this
        have := hl_prime.two_le
        omega
      · obtain ⟨q, hqS, hql⟩ := (Prime.dvd_finsetProd_iff hl_prime.prime _).mp hprod
        have hq_prime := (hS' q hqS).1
        have heq : l = q := (Nat.prime_dvd_prime_iff_eq hl_prime hq_prime).mp hql
        exact hl_not (heq ▸ hqS)
    obtain ⟨r₁, hr₁_Q, hr₁_l⟩ := Nat.chineseRemainder hcop_Ql r₀ c
    refine ⟨r₁, ?_, ?_⟩
    · have h8 : r₁ ≡ r₀ [MOD 8] := hr₁_Q.of_dvd (dvd_mul_right 8 _)
      rw [Nat.ModEq] at h8
      omega
    · intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hqS
      · have hmod : (r₁ : ℤ) % q = (c : ℤ) % q := by exact_mod_cast hr₁_l
        refine ⟨?_, ?_⟩
        · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.ModEq.gcd_eq hr₁_l,
            ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm]
          exact hc_cop
        · rw [jacobiSym.mod_left (r₁ : ℤ) q, hmod, ← jacobiSym.mod_left (c : ℤ) q, hc_jac]
      · have hqQ : q ∣ Q := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqS) 8
        have hmod_nat : r₁ ≡ r₀ [MOD q] := hr₁_Q.of_dvd hqQ
        have hmod : (r₁ : ℤ) % q = (r₀ : ℤ) % q := by exact_mod_cast hmod_nat
        refine ⟨?_, ?_⟩
        · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.ModEq.gcd_eq hmod_nat,
            ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm]
          exact (hr₀_S q hqS).1
        · rw [jacobiSym.mod_left (r₁ : ℤ) q, hmod, ← jacobiSym.mod_left (r₀ : ℤ) q,
            (hr₀_S q hqS).2]

private lemma exists_crt_sq_mod (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (k : ℤ)
    (hsq : ∀ l ∈ S, ∃ u : ℤ, (l : ℤ) ∣ u ^ 2 + k) :
    ∃ u : ℤ, ((∏ l ∈ S, l : ℕ) : ℤ) ∣ u ^ 2 + k := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert l S hl_not ih =>
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hl_prime : l.Prime := hS l (Finset.mem_insert_self l S)
    obtain ⟨u₁, hu₁⟩ := ih hS' (fun q hq => hsq q (Finset.mem_insert_of_mem hq))
    obtain ⟨u₂, hu₂⟩ := hsq l (Finset.mem_insert_self l S)
    set P := ∏ q ∈ S, q
    have hcop : l.Coprime P := by
      rw [hl_prime.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hqS, hql⟩ := (Prime.dvd_finsetProd_iff hl_prime.prime _).mp hdvd
      exact hl_not ((Nat.prime_dvd_prime_iff_eq hl_prime (hS' q hqS)).mp hql ▸ hqS)
    have hbez : (1 : ℤ) = (l : ℤ) * Int.gcdA (l : ℤ) (P : ℤ) + (P : ℤ) * Int.gcdB (l : ℤ) (P : ℤ) := by
      have hg := Int.gcd_eq_gcd_ab (l : ℤ) (P : ℤ)
      have hgcd1 : Int.gcd (l : ℤ) (P : ℤ) = 1 := by exact_mod_cast hcop
      rw [hgcd1, Nat.cast_one] at hg
      exact hg
    set u := u₁ * ((l : ℤ) * Int.gcdA (l : ℤ) (P : ℤ)) + u₂ * ((P : ℤ) * Int.gcdB (l : ℤ) (P : ℤ))
    have hmod_P : (P : ℤ) ∣ u - u₁ := by
      refine ⟨(u₂ - u₁) * Int.gcdB (l : ℤ) (P : ℤ), ?_⟩
      dsimp only [u]
      linear_combination -u₁ * hbez
    have hmod_l : (l : ℤ) ∣ u - u₂ := by
      refine ⟨(u₁ - u₂) * Int.gcdA (l : ℤ) (P : ℤ), ?_⟩
      dsimp only [u]
      linear_combination -u₂ * hbez
    have hdvd_P : (P : ℤ) ∣ u ^ 2 + k := by
      obtain ⟨c₁, hc₁⟩ := hu₁
      obtain ⟨c₂, hc₂⟩ := hmod_P
      refine ⟨c₁ + (u + u₁) * c₂, ?_⟩
      linear_combination hc₁ + (u + u₁) * hc₂
    have hdvd_l : (l : ℤ) ∣ u ^ 2 + k := by
      obtain ⟨c₁, hc₁⟩ := hu₂
      obtain ⟨c₂, hc₂⟩ := hmod_l
      refine ⟨c₁ + (u + u₂) * c₂, ?_⟩
      linear_combination hc₁ + (u + u₂) * hc₂
    rw [Finset.prod_insert hl_not, Nat.cast_mul]
    have hcopZ : IsCoprime (l : ℤ) (P : ℤ) :=
      ⟨Int.gcdA (l : ℤ) (P : ℤ), Int.gcdB (l : ℤ) (P : ℤ), by linear_combination -hbez⟩
    exact ⟨u, hcopZ.mul_dvd hdvd_l hdvd_P⟩

private lemma ankeny_parameters {m : ℕ} (hm_sf : Squarefree m) (hm_pos : 0 < m)
    (hm8 : m % 8 = 2 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ p : ℕ, ∃ a b k t : ℤ,
      0 < p ∧ p * a ^ 2 + 1 = (m : ℤ) * t ∧ (p : ℤ) * k = b ^ 2 + t := by
  set d := if m % 2 = 0 then m / 2 else m
  have hd_odd : Odd d := by
    rw [Nat.odd_iff]
    dsimp only [d]; split_ifs <;> omega
  have hd_pos : 0 < d := by dsimp only [d]; split_ifs <;> omega
  have hd_dvd : d ∣ m := by
    dsimp only [d]
    split_ifs with h
    · exact ⟨2, by omega⟩
    · exact dvd_refl m
  have hd_sf : Squarefree d := hm_sf.squarefree_of_dvd hd_dvd
  have hd_prod : ∏ l ∈ d.primeFactors, l = d := prod_primeFactors_of_squarefree hd_sf (by omega)
  set r8 : ℕ := if m % 8 = 6 then 5 else 1
  have hr8_odd : r8 % 2 = 1 := by dsimp only [r8]; split_ifs <;> decide
  have hpf_odd : ∀ l ∈ d.primeFactors, l.Prime ∧ l ≠ 2 := by
    intro l hl
    refine ⟨Nat.prime_of_mem_primeFactors hl, ?_⟩
    intro h2; subst h2
    have : 2 ∣ d := Nat.dvd_of_mem_primeFactors hl
    rw [Nat.odd_iff] at hd_odd; omega
  obtain ⟨r, hr_8, hr_pf⟩ := exists_crt_jacobi d.primeFactors hpf_odd r8 hr8_odd
  have hcop_r : r.Coprime (8 * d) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · have h1 : r % 2 = 1 := by omega
      have hcop2 : r.Coprime 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      have : (8 : ℕ) = 2 ^ 3 := by decide
      rw [this]; exact hcop2.pow_right 3
    · rw [← hd_prod]
      exact Nat.Coprime.prod_right fun l hl => (hr_pf l hl).1.symm
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max m 2) (by omega : 8 * d ≠ 0) hcop_r
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have hp_8 : p % 8 = r8 := by
    have h8 : p ≡ r [MOD 8] := hp_mod.of_dvd (dvd_mul_right 8 d)
    rw [Nat.ModEq] at h8
    dsimp only [r8] at hr_8 ⊢
    split_ifs at hr_8 ⊢ <;> omega
  have hp_4 : p % 4 = 1 := by dsimp only [r8] at hp_8; split_ifs at hp_8 <;> omega
  have hp_cop_m : p.Coprime m :=
    (hp_prime.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hm_pos (by omega))
  -- Step 1: find u : ℤ with (m : ℤ) ∣ u ^ 2 + p
  have hm_sq : ∀ l ∈ m.primeFactors, ∃ u : ℤ, (l : ℤ) ∣ u ^ 2 + (p : ℤ) := by
    intro l hl
    have hl_prime : l.Prime := Nat.prime_of_mem_primeFactors hl
    by_cases hl2 : l = 2
    · subst hl2
      refine ⟨1, ?_⟩
      obtain ⟨q, hq⟩ := hp_odd
      exact ⟨q + 1, by push_cast [hq]; ring⟩
    · have hl_dvd_d : l ∣ d := by
        have hlm : l ∣ m := Nat.dvd_of_mem_primeFactors hl
        dsimp only [d]
        split_ifs with hm2
        · have : m = 2 * (m / 2) := by omega
          rw [this] at hlm
          exact (hl_prime.dvd_mul.mp hlm).resolve_left fun h =>
            hl2 ((Nat.prime_dvd_prime_iff_eq hl_prime Nat.prime_two).mp h)
        · exact hlm
      have hl_mem : l ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hl_prime, hl_dvd_d, by omega⟩
      have hl_odd : Odd l := hl_prime.odd_of_ne_two hl2
      have hmod_l : p ≡ r [MOD l] := hp_mod.of_dvd (dvd_mul_of_dvd_right hl_dvd_d 8)
      have hmodZ : (p : ℤ) % l = (r : ℤ) % l := by exact_mod_cast hmod_l
      have hjp : jacobiSym (p : ℤ) l = jacobiSym (-1 : ℤ) l := by
        rw [jacobiSym.mod_left (p : ℤ) l, hmodZ, ← jacobiSym.mod_left (r : ℤ) l, (hr_pf l hl_mem).2]
      have hj_negp : jacobiSym (-(p : ℤ)) l = 1 := by
        rw [show -(p : ℤ) = (-1 : ℤ) * (p : ℤ) by ring, jacobiSym.mul_left, hjp]
        have h1 : jacobiSym (-1 : ℤ) l = 1 ∨ jacobiSym (-1 : ℤ) l = -1 := by
          rw [jacobiSym.at_neg_one hl_odd]
          have : l % 4 = 1 ∨ l % 4 = 3 := by
            obtain ⟨q, rfl⟩ := hl_odd; omega
          rcases this with h1 | h3
          · left; exact ZMod.χ₄_nat_one_mod_four h1
          · right; exact ZMod.χ₄_nat_three_mod_four h3
        rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
      have : Fact l.Prime := ⟨hl_prime⟩
      obtain ⟨w, hw⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj_negp
      refine ⟨(w.val : ℤ), ?_⟩
      have hzero' : ((((w.val : ℤ) ^ 2 + (p : ℤ)) : ℤ) : ZMod l) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, sq, ← hw]
        simp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp hzero'
  obtain ⟨u, hu⟩ := exists_crt_sq_mod m.primeFactors (fun l hl => Nat.prime_of_mem_primeFactors hl)
    (p : ℤ) hm_sq
  rw [prod_primeFactors_of_squarefree hm_sf (by omega)] at hu
  -- Bezout: p * p_inv + m * y = 1
  have hbez : (1 : ℤ) = (p : ℤ) * Int.gcdA (p : ℤ) (m : ℤ) + (m : ℤ) * Int.gcdB (p : ℤ) (m : ℤ) := by
    have hg := Int.gcd_eq_gcd_ab (p : ℤ) (m : ℤ)
    have hgcd1 : Int.gcd (p : ℤ) (m : ℤ) = 1 := by exact_mod_cast hp_cop_m
    rw [hgcd1, Nat.cast_one] at hg
    exact hg
  set p_inv := Int.gcdA (p : ℤ) (m : ℤ)
  set a := u * p_inv
  have hmt : (m : ℤ) ∣ (p : ℤ) * a ^ 2 + 1 := by
    obtain ⟨c, hc⟩ := hu
    refine ⟨(p : ℤ) * p_inv ^ 2 * c + Int.gcdB (p : ℤ) (m : ℤ) * (1 + (p : ℤ) * p_inv), ?_⟩
    dsimp only [a]
    linear_combination (p : ℤ) * p_inv ^ 2 * hc + (1 + (p : ℤ) * p_inv) * hbez
  obtain ⟨t, ht⟩ := hmt
  -- Step 2: compute jacobiSym (-m) p = 1
  have hj_pd : jacobiSym (p : ℤ) d = jacobiSym (-1 : ℤ) d := by
    have hprod_jac : ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime ∧ l ≠ 2) →
        (∀ l ∈ S, jacobiSym (p : ℤ) l = jacobiSym (-1 : ℤ) l) →
        jacobiSym (p : ℤ) (∏ l ∈ S, l) = jacobiSym (-1 : ℤ) (∏ l ∈ S, l) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert l S hln ihS =>
        intro hSp hSj
        have hl_ne0 : l ≠ 0 := (hSp l (Finset.mem_insert_self l S)).1.ne_zero
        have hS_ne0 : ∏ x ∈ S, x ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun q hq => (hSp q (Finset.mem_insert_of_mem hq)).1.ne_zero
        rw [Finset.prod_insert hln, jacobiSym.mul_right' _ hl_ne0 hS_ne0,
          jacobiSym.mul_right' _ hl_ne0 hS_ne0,
          hSj l (Finset.mem_insert_self l S),
          ihS (fun q hq => hSp q (Finset.mem_insert_of_mem hq))
              (fun q hq => hSj q (Finset.mem_insert_of_mem hq))]
    rw [← hd_prod]
    refine hprod_jac d.primeFactors hpf_odd fun l hl => ?_
    have hmod_l : p ≡ r [MOD l] := hp_mod.of_dvd (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hl) 8)
    have hmodZ : (p : ℤ) % l = (r : ℤ) % l := by exact_mod_cast hmod_l
    rw [jacobiSym.mod_left (p : ℤ) l, hmodZ, ← jacobiSym.mod_left (r : ℤ) l, (hr_pf l hl).2]
  have hj_dp : jacobiSym (d : ℤ) p = jacobiSym (-1 : ℤ) d := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hd_odd hp_4, hj_pd]
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hj_negm : jacobiSym (-(m : ℤ)) p = 1 := by
    rw [jacobiSym.neg (m : ℤ) hp_odd, ZMod.χ₄_nat_one_mod_four hp_4, one_mul]
    rcases hm8 with hm2 | hm5 | hm6
    · have hmd : m = 2 * d := by dsimp only [d]; split_ifs <;> omega
      have hd4 : d % 4 = 1 := by dsimp only [d]; split_ifs <;> omega
      have hp8_1 : p % 8 = 1 := by dsimp only [r8] at hp_8; split_ifs at hp_8 <;> omega
      rw [hmd, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
        jacobiSym.at_two hp_odd, ZMod.χ₈_nat_eq_if_mod_eight, hj_dp,
        jacobiSym.at_neg_one hd_odd, ZMod.χ₄_nat_one_mod_four hd4]
      simp [hp8_1, hp_mod2]
    · have hmd : m = d := by dsimp only [d]; split_ifs <;> omega
      have hd4 : d % 4 = 1 := by dsimp only [d]; split_ifs <;> omega
      rw [hmd, hj_dp, jacobiSym.at_neg_one hd_odd, ZMod.χ₄_nat_one_mod_four hd4]
    · have hmd : m = 2 * d := by dsimp only [d]; split_ifs <;> omega
      have hd4 : d % 4 = 3 := by dsimp only [d]; split_ifs <;> omega
      have hp8_5 : p % 8 = 5 := by dsimp only [r8] at hp_8; split_ifs at hp_8; omega
      rw [hmd, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
        jacobiSym.at_two hp_odd, ZMod.χ₈_nat_eq_if_mod_eight, hj_dp,
        jacobiSym.at_neg_one hd_odd, ZMod.χ₄_nat_three_mod_four hd4]
      simp [hp8_5, hp_mod2]
  -- Step 3: jacobiSym (-t) p = 1
  have hj_negt : jacobiSym (-t) p = 1 := by
    have hm_sq_jac : jacobiSym ((m : ℤ) ^ 2) p = 1 := by
      rw [sq, jacobiSym.mul_left]
      have hnz : jacobiSym (m : ℤ) p ≠ 0 := by
        intro h0
        have hnc := (jacobiSym.eq_zero_iff_not_coprime).mp h0
        apply hnc
        exact_mod_cast hp_cop_m.symm
      rcases jacobiSym.trichotomy (m : ℤ) p with h0 | h1 | hneg1
      · exact absurd h0 hnz
      · rw [h1]; norm_num
      · rw [hneg1]; norm_num
    have hcongr : ((m : ℤ) ^ 2 * (-t)) % p = (-(m : ℤ)) % p := by
      have hdiff : (p : ℤ) ∣ (m : ℤ) ^ 2 * (-t) - (-(m : ℤ)) :=
        ⟨-(m : ℤ) * a ^ 2, by linear_combination (m : ℤ) * ht⟩
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiff)
    calc jacobiSym (-t) p = jacobiSym ((m : ℤ) ^ 2) p * jacobiSym (-t) p := by rw [hm_sq_jac, one_mul]
      _ = jacobiSym ((m : ℤ) ^ 2 * (-t)) p := (jacobiSym.mul_left _ _ _).symm
      _ = jacobiSym (-(m : ℤ)) p := by
        rw [jacobiSym.mod_left _ p, hcongr, ← jacobiSym.mod_left _ p]
      _ = 1 := hj_negm
  obtain ⟨w, hw⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj_negt
  have hpk : (p : ℤ) ∣ (w.val : ℤ) ^ 2 + t := by
    have hzero : ((((w.val : ℤ) ^ 2 + t) : ℤ) : ZMod p) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, sq, ← hw]; simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  obtain ⟨k, hk⟩ := hpk
  exact ⟨p, a, (w.val : ℤ), k, t, hp_pos, ht, hk.symm⟩

private lemma minkowski_unit_vector {m p : ℕ} {a b k t : ℤ}
    (hm : 0 < m) (hp : 0 < p)
    (ht : (p : ℤ) * a ^ 2 + 1 = (m : ℤ) * t)
    (hk : (p : ℤ) * k = b ^ 2 + t) :
    ∃ v : Fin 3 → ℤ,
      v 0 * ((m : ℤ) * v 0 + a * v 2) +
      v 1 * ((p : ℤ) * v 1 + b * v 2) +
      v 2 * (a * v 0 + b * v 1 + k * v 2) = 1 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpR
  set L : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sqrt m, 0, (a : ℝ) / Real.sqrt m;
       0, Real.sqrt p, (b : ℝ) / Real.sqrt p;
       0, 0, 1 / (Real.sqrt m * Real.sqrt p)]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [L, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  set Linv : Matrix (Fin 3) (Fin 3) ℝ := L.adjugate
  have hL_mul : L * Linv = 1 := by
    rw [Matrix.mul_adjugate, hL_det, one_smul]
  have hLinv_mul : Linv * L = 1 := by
    rw [Matrix.adjugate_mul, hL_det, one_smul]
  set eL : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' L) (Matrix.toLin' Linv)
      (by
        ext i j
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
          Matrix.mulVec_mulVec, hL_mul, Matrix.one_mulVec])
      (by
        ext i j
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
          Matrix.mulVec_mulVec, hLinv_mul, Matrix.one_mulVec])
  set bas : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := (Pi.basisFun ℝ (Fin 3)).map eL
  have hmat_bas : Matrix.of bas = Lᵀ := by
    ext i j
    simp only [Matrix.of_apply, bas, Module.Basis.map_apply, Pi.basisFun_apply,
      eL, LinearEquiv.coe_ofLinearMap, Matrix.toLin'_apply, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.transpose_apply]
  have hvol_F : MeasureTheory.volume (ZSpan.fundamentalDomain bas) = 1 := by
    rw [ZSpan.volume_fundamentalDomain bas, hmat_bas, Matrix.det_transpose, hL_det, abs_one,
      ENNReal.ofReal_one]
  set toLpE : (Fin 3 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
  set S : Set (Fin 3 → ℝ) := toLpE ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)
  have hS_symm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [S, Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_neg, norm_neg] at hx ⊢
    exact hx
  have hS_conv : Convex ℝ S :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)).linear_preimage toLpE.toLinearMap
  have hvol_S : MeasureTheory.volume S =
      ENNReal.ofReal (Real.sqrt 2) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have hpre : S = (WithLp.toLp 2) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2) := rfl
    rw [hpre, (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet,
      EuclideanSpace.volume_ball_fin_three]
  have hvol_lt :
      MeasureTheory.volume (ZSpan.fundamentalDomain bas) *
        2 ^ Module.finrank ℝ (Fin 3 → ℝ) < MeasureTheory.volume S := by
    rw [hvol_F, one_mul, Module.finrank_fin_fun, hvol_S]
    have h2 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h2, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg 2) 3)]
    refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq2_sq : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, sq, Real.mul_self_sqrt (by norm_num)]
    rw [hsq2_sq]
    nlinarith
  have hcnt : Countable (Submodule.span ℤ (Set.range bas)).toAddSubgroup := by
    refine Function.Surjective.countable
      (f := fun c : Fin 3 → ℤ => (⟨∑ i, c i • bas i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
          (Submodule.span ℤ (Set.range bas)).toAddSubgroup)) ?_
    rintro ⟨x, hx⟩
    have hx' : x ∈ Submodule.span ℤ (Set.range bas) := hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨c, hc⟩ := hx'
    exact ⟨c, Subtype.ext hc⟩
  obtain ⟨⟨x, hx_mem⟩, hx_ne, hx_S⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' bas MeasureTheory.volume) hS_symm hS_conv hvol_lt
  have hx_span : x ∈ Submodule.span ℤ (Set.range bas) := hx_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
  obtain ⟨v, hv⟩ := hx_span
  have hx_eq : x = L.mulVec (fun i => (v i : ℝ)) := by
    rw [← hv]
    ext j
    simp only [Finset.sum_apply, zsmul_eq_mul, bas, Module.Basis.map_apply,
      Pi.basisFun_apply, eL, LinearEquiv.coe_ofLinearMap, Matrix.toLin'_apply, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hx_ne
    apply Subtype.ext
    simp only [AddSubgroup.coe_zero]
    rw [hx_eq, h0]
    ext j; simp [Matrix.mulVec, dotProduct]
  have hnorm_lt : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 2 := by
    have hball : ‖WithLp.toLp 2 x‖ < Real.sqrt 2 := by
      simpa [S, toLpE, Metric.mem_ball, dist_zero_right] using hx_S
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 < 2 := by
      have h1 : ‖WithLp.toLp 2 x‖ ^ 2 < (Real.sqrt 2) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (WithLp.toLp 2 x), Real.sqrt_nonneg 2]) hball
      rwa [Real.sq_sqrt (by norm_num)] at h1
    have hsum_sq : ‖WithLp.toLp 2 x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    linarith
  have hquad_eq :
      ((v 0 * ((m : ℤ) * v 0 + a * v 2) +
        v 1 * ((p : ℤ) * v 1 + b * v 2) +
        v 2 * (a * v 0 + b * v 1 + k * v 2) : ℤ) : ℝ) =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    have hx0 : x 0 = Real.sqrt m * (v 0 : ℝ) + ((a : ℝ) / Real.sqrt m) * (v 2 : ℝ) := by
      rw [hx_eq]; simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hx1 : x 1 = Real.sqrt p * (v 1 : ℝ) + ((b : ℝ) / Real.sqrt p) * (v 2 : ℝ) := by
      rw [hx_eq]; simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hx2 : x 2 = (1 / (Real.sqrt m * Real.sqrt p)) * (v 2 : ℝ) := by
      rw [hx_eq]; simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have htR : (p : ℝ) * (a : ℝ) ^ 2 + 1 = (m : ℝ) * (t : ℝ) := by exact_mod_cast ht
    have hkR : (p : ℝ) * (k : ℝ) = (b : ℝ) ^ 2 + (t : ℝ) := by exact_mod_cast hk
    have hm_sq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hmR)
    have hp_sq : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt (le_of_lt hpR)
    rw [hx0, hx1, hx2]
    push_cast
    have hsm_ne : Real.sqrt m ≠ 0 := ne_of_gt hsm
    have hsp_ne : Real.sqrt p ≠ 0 := ne_of_gt hsp
    have hmul_eq :
        ((v 0 : ℝ) * ((m : ℝ) * (v 0 : ℝ) + (a : ℝ) * (v 2 : ℝ)) +
         (v 1 : ℝ) * ((p : ℝ) * (v 1 : ℝ) + (b : ℝ) * (v 2 : ℝ)) +
         (v 2 : ℝ) * ((a : ℝ) * (v 0 : ℝ) + (b : ℝ) * (v 1 : ℝ) + (k : ℝ) * (v 2 : ℝ))) *
         ((m : ℝ) * (p : ℝ)) =
        (Real.sqrt m * (v 0 : ℝ) + (a : ℝ) / Real.sqrt m * (v 2 : ℝ)) ^ 2 * ((m : ℝ) * (p : ℝ)) +
        (Real.sqrt p * (v 1 : ℝ) + (b : ℝ) / Real.sqrt p * (v 2 : ℝ)) ^ 2 * ((m : ℝ) * (p : ℝ)) +
        (1 / (Real.sqrt m * Real.sqrt p) * (v 2 : ℝ)) ^ 2 * ((m : ℝ) * (p : ℝ)) := by
      have hterm1 : (Real.sqrt m * (v 0 : ℝ) + (a : ℝ) / Real.sqrt m * (v 2 : ℝ)) ^ 2 *
          ((m : ℝ) * (p : ℝ)) = ((m : ℝ) * (v 0 : ℝ) + (a : ℝ) * (v 2 : ℝ)) ^ 2 * (p : ℝ) := by
        field_simp
        rw [show Real.sqrt m ^ 2 = (m : ℝ) from hm_sq]
        ring
      have hterm2 : (Real.sqrt p * (v 1 : ℝ) + (b : ℝ) / Real.sqrt p * (v 2 : ℝ)) ^ 2 *
          ((m : ℝ) * (p : ℝ)) = ((p : ℝ) * (v 1 : ℝ) + (b : ℝ) * (v 2 : ℝ)) ^ 2 * (m : ℝ) := by
        field_simp
        rw [show Real.sqrt p ^ 2 = (p : ℝ) from hp_sq]
        ring
      have hterm3 : (1 / (Real.sqrt m * Real.sqrt p) * (v 2 : ℝ)) ^ 2 *
          ((m : ℝ) * (p : ℝ)) = (v 2 : ℝ) ^ 2 := by
        field_simp
        rw [show Real.sqrt m ^ 2 = (m : ℝ) from hm_sq, show Real.sqrt p ^ 2 = (p : ℝ) from hp_sq]
        ring
      rw [hterm1, hterm2, hterm3]
      linear_combination (v 2 : ℝ) ^ 2 * ((m : ℝ) * hkR - htR)
    have hmp_ne : (m : ℝ) * (p : ℝ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hmp_ne
    rw [← add_mul, ← add_mul] at hmul_eq
    exact hmul_eq
  have hpos_real : (0 : ℝ) < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    have hge : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
    refine lt_of_le_of_ne hge fun h0 => ?_
    have hx0 : x 0 = 0 := by
      have : x 0 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      exact sq_eq_zero_iff.mp this
    have hx1 : x 1 = 0 := by
      have : x 1 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      exact sq_eq_zero_iff.mp this
    have hx2 : x 2 = 0 := by
      have : x 2 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      exact sq_eq_zero_iff.mp this
    apply hx_ne
    apply Subtype.ext
    ext i; fin_cases i <;> assumption
  set val : ℤ := v 0 * ((m : ℤ) * v 0 + a * v 2) +
    v 1 * ((p : ℤ) * v 1 + b * v 2) +
    v 2 * (a * v 0 + b * v 1 + k * v 2)
  have hval_pos : (0 : ℤ) < val := by
    have : (0 : ℝ) < (val : ℝ) := by linarith
    exact_mod_cast this
  have hval_lt : val < 2 := by
    have : (val : ℝ) < (2 : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨v, by omega⟩

private lemma exists_unimodular_first_col (u v w : ℤ)
    (hcop : Int.gcd u (Int.gcd v w : ℤ) = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det = 1 ∧ P 0 0 = u ∧ P 1 0 = v ∧ P 2 0 = w := by
  set g : ℕ := Int.gcd v w
  by_cases hg0 : g = 0
  · have hv0 : v = 0 := by
      have : Int.gcd v w = 0 := hg0
      exact (Int.gcd_eq_zero_iff.mp this).1
    have hw0 : w = 0 := by
      have : Int.gcd v w = 0 := hg0
      exact (Int.gcd_eq_zero_iff.mp this).2
    have hu1 : u = 1 ∨ u = -1 := by
      have : u.natAbs = 1 := by simpa [g, hg0] using hcop
      omega
    refine ⟨!![u, 0, 0; 0, u, 0; 0, 0, 1], ?_, by simp, by simp [hv0], by simp [hw0]⟩
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rcases hu1 with rfl | rfl <;> norm_num
  · have hg_pos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hg0
    have hgv : (g : ℤ) ∣ v := Int.gcd_dvd_left v w
    have hgw : (g : ℤ) ∣ w := Int.gcd_dvd_right v w
    obtain ⟨v', hv'⟩ := hgv
    obtain ⟨w', hw'⟩ := hgw
    have hbez1 : (g : ℤ) = v * Int.gcdA v w + w * Int.gcdB v w := Int.gcd_eq_gcd_ab v w
    set α := Int.gcdA v w
    set β := Int.gcdB v w
    have hαβ : α * v' + β * w' = 1 := by
      have hmul : (g : ℤ) * (α * v' + β * w') = (g : ℤ) * 1 := by
        linear_combination -hbez1 - α * hv' - β * hw'
      exact mul_left_cancel₀ (ne_of_gt hg_pos) hmul
    have hbez2 : (1 : ℤ) = u * Int.gcdA u (g : ℤ) + (g : ℤ) * Int.gcdB u (g : ℤ) := by
      have hg2 := Int.gcd_eq_gcd_ab u (g : ℤ)
      rw [show (Int.gcd u (g : ℤ) : ℤ) = 1 by exact_mod_cast hcop] at hg2
      exact hg2
    set γ := Int.gcdA u (g : ℤ)
    set δ := Int.gcdB u (g : ℤ)
    refine ⟨!![u, -δ, 0; v, γ * v', -β; w, γ * w', α], ?_,
      by simp, by simp, by simp⟩
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (u * γ + δ * (g : ℤ)) * hαβ - hbez2 + δ * α * hv' + δ * β * hw'

private lemma exists_unimodular_two_eq_one :
    ∀ n : ℕ, ∀ α β γ : ℤ, α = n → 0 < α → α * γ - β ^ 2 = 1 →
      ∃ R : Matrix (Fin 2) (Fin 2) ℤ, R.det = 1 ∧
        Rᵀ * !![α, β; β, γ] * R = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α β γ hαn hα_pos hdet
    by_cases hα1 : α = 1
    · subst hα1
      refine ⟨!![1, -β; 0, 1], by rw [Matrix.det_fin_two]; simp, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      linear_combination hdet
    · have hα2 : 2 ≤ α := by omega
      set q : ℤ := -((β + α / 2) / α)
      set β' : ℤ := β + α * q
      set γ' : ℤ := α * q ^ 2 + 2 * β * q + γ
      have hβ'_bound : 2 * |β'| ≤ α := by
        have hdiv := Int.emod_add_mul_ediv (β + α / 2) α
        have hr0 : 0 ≤ (β + α / 2) % α := Int.emod_nonneg _ (ne_of_gt hα_pos)
        have hr1 : (β + α / 2) % α < α := Int.emod_lt_of_pos _ hα_pos
        have hβ'eq : β' = (β + α / 2) % α - α / 2 := by
          dsimp only [β', q]; linarith
        rw [hβ'eq]
        rcases le_or_gt 0 ((β + α / 2) % α - α / 2) with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      have hdet' : α * γ' - β' ^ 2 = 1 := by
        dsimp only [β', γ']; linear_combination hdet
      have hγ'_pos : 0 < γ' := by
        have h1 : 0 < α * γ' := by nlinarith [sq_nonneg β']
        nlinarith
      have hγ'_lt : γ' < α := by
        have hsq : (2 * β') ^ 2 ≤ α ^ 2 := by
          have : (2 * |β'|) ^ 2 ≤ α ^ 2 := by nlinarith [abs_nonneg β']
          have habs : (2 * |β'|) ^ 2 = (2 * β') ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]
          linarith
        nlinarith
      have hn' : γ'.toNat < n := by omega
      obtain ⟨R₁, hR₁_det, hR₁_eq⟩ := ih γ'.toNat hn' γ' (-β') α (by omega) hγ'_pos (by linarith)
      set S : Matrix (Fin 2) (Fin 2) ℤ := !![q, -1; 1, 0]
      have hS_det : S.det = 1 := by rw [Matrix.det_fin_two]; simp [S]
      have hS_conj : Sᵀ * !![α, β; β, γ] * S = !![γ', -β'; -β', α] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [S, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, β', γ'] <;>
          ring
      refine ⟨S * R₁, by rw [Matrix.det_mul, hS_det, hR₁_det, mul_one], ?_⟩
      calc (S * R₁)ᵀ * !![α, β; β, γ] * (S * R₁)
          = R₁ᵀ * (Sᵀ * !![α, β; β, γ] * S) * R₁ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = R₁ᵀ * !![γ', -β'; -β', α] * R₁ := by rw [hS_conj]
        _ = 1 := hR₁_eq

private lemma mat3_clear_first_row (M : Matrix (Fin 3) (Fin 3) ℤ)
    (h00 : M 0 0 = 1) (h10 : M 1 0 = M 0 1) (h20 : M 2 0 = M 0 2) (h21 : M 2 1 = M 1 2) :
    let Q : Matrix (Fin 3) (Fin 3) ℤ := !![1, -(M 0 1), -(M 0 2); 0, 1, 0; 0, 0, 1]
    let α := M 1 1 - M 0 1 * M 0 1
    let β := M 1 2 - M 0 1 * M 0 2
    let γ := M 2 2 - M 0 2 * M 0 2
    Q.det = 1 ∧ Qᵀ * M * Q = !![1, 0, 0; 0, α, β; 0, β, γ] := by
  intro Q α β γ
  refine ⟨by rw [Matrix.det_fin_three]; simp [Q], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, α, β, γ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      h00, h10, h20, h21] <;>
    ring

private lemma mat3_block_diag_conj (α β γ : ℤ) (R₂ : Matrix (Fin 2) (Fin 2) ℤ)
    (hR₂_det : R₂.det = 1) (hR₂_eq : R₂ᵀ * !![α, β; β, γ] * R₂ = 1) :
    let R : Matrix (Fin 3) (Fin 3) ℤ :=
      !![1, 0, 0; 0, R₂ 0 0, R₂ 0 1; 0, R₂ 1 0, R₂ 1 1]
    R.det = 1 ∧ Rᵀ * !![1, 0, 0; 0, α, β; 0, β, γ] * R = 1 := by
  intro R
  have hd2 : R₂ 0 0 * R₂ 1 1 - R₂ 0 1 * R₂ 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hR₂_det
  have h00 := congr_fun (congr_fun hR₂_eq 0) 0
  have h01 := congr_fun (congr_fun hR₂_eq 0) 1
  have h10 := congr_fun (congr_fun hR₂_eq 1) 0
  have h11 := congr_fun (congr_fun hR₂_eq 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp only [R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hd2
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    · linear_combination h00
    · linear_combination h01
    · linear_combination h10
    · linear_combination h11

private lemma legendre_three_squares_of_squarefree {m : ℕ} (hm_sf : Squarefree m) (hm_pos : 0 < m)
    (hm8 : m % 8 = 2 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  obtain ⟨p, a, b, k, t, hp_pos, ht, hk⟩ := ankeny_parameters hm_sf hm_pos hm8
  obtain ⟨v, hv⟩ := minkowski_unit_vector hm_pos hp_pos ht hk
  set A : Matrix (Fin 3) (Fin 3) ℤ := !![(m : ℤ), 0, a; 0, (p : ℤ), b; a, b, k]
  have hA_symm : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA_det : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (m : ℤ) * hk - ht
  have hA_posdef : ∀ w : Fin 3 → ℤ, w ≠ 0 → 0 < dotProduct w (A.mulVec w) := by
    intro w hw
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
    have hquad : ((dotProduct w (A.mulVec w) : ℤ) : ℝ) =
        (m : ℝ) * ((w 0 : ℝ) + (a : ℝ) / (m : ℝ) * (w 2 : ℝ)) ^ 2 +
        (p : ℝ) * ((w 1 : ℝ) + (b : ℝ) / (p : ℝ) * (w 2 : ℝ)) ^ 2 +
        (1 / ((m : ℝ) * (p : ℝ))) * (w 2 : ℝ) ^ 2 := by
      have htR : (p : ℝ) * (a : ℝ) ^ 2 + 1 = (m : ℝ) * (t : ℝ) := by exact_mod_cast ht
      have hkR : (p : ℝ) * (k : ℝ) = (b : ℝ) ^ 2 + (t : ℝ) := by exact_mod_cast hk
      simp only [A, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      push_cast
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hmR
      have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hpR
      field_simp
      linear_combination (w 2 : ℝ) ^ 2 * ((m : ℝ) * hkR - htR)
    have hgt : (0 : ℝ) < ((dotProduct w (A.mulVec w) : ℤ) : ℝ) := by
      rw [hquad]
      have h1nn : 0 ≤ (m : ℝ) * ((w 0 : ℝ) + (a : ℝ) / (m : ℝ) * (w 2 : ℝ)) ^ 2 := by positivity
      have h2nn : 0 ≤ (p : ℝ) * ((w 1 : ℝ) + (b : ℝ) / (p : ℝ) * (w 2 : ℝ)) ^ 2 := by positivity
      have h3nn : 0 ≤ (1 / ((m : ℝ) * (p : ℝ))) * (w 2 : ℝ) ^ 2 := by positivity
      refine lt_of_le_of_ne (by linarith) fun h0 => ?_
      have hz3 : (1 / ((m : ℝ) * (p : ℝ))) * (w 2 : ℝ) ^ 2 = 0 := by linarith
      have hw2 : (w 2 : ℝ) = 0 := by
        have hc : (1 / ((m : ℝ) * (p : ℝ))) ≠ 0 := by positivity
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left hc)
      have hz1 : (m : ℝ) * ((w 0 : ℝ) + (a : ℝ) / (m : ℝ) * (w 2 : ℝ)) ^ 2 = 0 := by linarith
      have hw0 : (w 0 : ℝ) = 0 := by
        rw [hw2, mul_zero, add_zero] at hz1
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left (ne_of_gt hmR))
      have hz2 : (p : ℝ) * ((w 1 : ℝ) + (b : ℝ) / (p : ℝ) * (w 2 : ℝ)) ^ 2 = 0 := by linarith
      have hw1 : (w 1 : ℝ) = 0 := by
        rw [hw2, mul_zero, add_zero] at hz2
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left (ne_of_gt hpR))
      apply hw
      ext i; fin_cases i
      · exact_mod_cast hw0
      · exact_mod_cast hw1
      · exact_mod_cast hw2
    exact_mod_cast hgt
  have hv_quad : dotProduct v (A.mulVec v) = 1 := by
    simp only [A, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination hv
  have hcop : Int.gcd (v 0) (Int.gcd (v 1) (v 2) : ℤ) = 1 := by
    set g := Int.gcd (v 0) (Int.gcd (v 1) (v 2) : ℤ)
    have hg0 : (g : ℤ) ∣ v 0 := Int.gcd_dvd_left (v 0) (Int.gcd (v 1) (v 2) : ℤ)
    have hg12 : (g : ℤ) ∣ (Int.gcd (v 1) (v 2) : ℤ) :=
      Int.gcd_dvd_right (v 0) (Int.gcd (v 1) (v 2) : ℤ)
    have hg1 : (g : ℤ) ∣ v 1 := hg12.trans (Int.gcd_dvd_left (v 1) (v 2))
    have hg2 : (g : ℤ) ∣ v 2 := hg12.trans (Int.gcd_dvd_right (v 1) (v 2))
    obtain ⟨c₀, hc₀⟩ := hg0
    obtain ⟨c₁, hc₁⟩ := hg1
    obtain ⟨c₂, hc₂⟩ := hg2
    have hgdvd : (g : ℤ) ∣ 1 := by
      rw [← hv, hc₀, hc₁, hc₂]
      refine ⟨c₀ * ((m : ℤ) * ((g : ℤ) * c₀) + a * ((g : ℤ) * c₂)) +
        c₁ * ((p : ℤ) * ((g : ℤ) * c₁) + b * ((g : ℤ) * c₂)) +
        c₂ * (a * ((g : ℤ) * c₀) + b * ((g : ℤ) * c₁) + k * ((g : ℤ) * c₂)), ?_⟩
      ring
    have hg_le : g ∣ 1 := by exact_mod_cast hgdvd
    exact Nat.dvd_one.mp hg_le
  obtain ⟨P, hP_det, hP0, hP1, hP2⟩ := exists_unimodular_first_col (v 0) (v 1) (v 2) hcop
  set A₁ := Pᵀ * A * P
  have hA₁_symm : A₁ᵀ = A₁ := by
    dsimp only [A₁]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA_symm, Matrix.mul_assoc]
  have hA₁_det : A₁.det = 1 := by
    dsimp only [A₁]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP_det, hA_det]; norm_num
  have hA₁_00 : A₁ 0 0 = 1 := by
    have hcol : ∀ i : Fin 3, P i 0 = v i := by
      intro i; fin_cases i <;> assumption
    have : A₁ 0 0 = dotProduct v (A.mulVec v) := by
      simp only [A₁, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Fin.sum_univ_three, hcol]
      ring
    rw [this, hv_quad]
  have hA₁_10 : A₁ 1 0 = A₁ 0 1 := by
    have := congr_fun (congr_fun hA₁_symm 0) 1; simpa [Matrix.transpose_apply] using this
  have hA₁_20 : A₁ 2 0 = A₁ 0 2 := by
    have := congr_fun (congr_fun hA₁_symm 0) 2; simpa [Matrix.transpose_apply] using this
  have hA₁_21 : A₁ 2 1 = A₁ 1 2 := by
    have := congr_fun (congr_fun hA₁_symm 1) 2; simpa [Matrix.transpose_apply] using this
  obtain ⟨hQ_det, hA₂_form⟩ := mat3_clear_first_row A₁ hA₁_00 hA₁_10 hA₁_20 hA₁_21
  set Q : Matrix (Fin 3) (Fin 3) ℤ := !![1, -(A₁ 0 1), -(A₁ 0 2); 0, 1, 0; 0, 0, 1]
  set α := A₁ 1 1 - A₁ 0 1 * A₁ 0 1
  set β := A₁ 1 2 - A₁ 0 1 * A₁ 0 2
  set γ := A₁ 2 2 - A₁ 0 2 * A₁ 0 2
  set A₂ := Qᵀ * A₁ * Q
  have hA₂_det : A₂.det = 1 := by
    dsimp only [A₂]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQ_det, hA₁_det]; norm_num
  have hdet2 : α * γ - β ^ 2 = 1 := by
    have hd := hA₂_det
    rw [show A₂ = !![1, 0, 0; 0, α, β; 0, β, γ] from hA₂_form, Matrix.det_fin_three] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hd
    linear_combination hd
  have hα_pos : 0 < α := by
    set w := (P * Q).mulVec ![0, 1, 0]
    have hw_ne : w ≠ 0 := by
      intro h0
      have hPQ_det : (P * Q).det = 1 := by rw [Matrix.det_mul, hP_det, hQ_det, mul_one]
      have h1 : (P * Q).adjugate.mulVec w = ![0, 1, 0] := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hPQ_det, one_smul, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at h1
      have := congr_fun h1 1
      norm_num at this
    have hα_eq : α = dotProduct w (A.mulVec w) := by
      have hA2_eq : A₂ = (P * Q)ᵀ * A * (P * Q) := by
        dsimp only [A₂, A₁]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have : dotProduct ![0, 1, 0] (A₂.mulVec ![0, 1, 0]) = α := by
        rw [show A₂ = !![1, 0, 0; 0, α, β; 0, β, γ] from hA₂_form]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      rw [← this, hA2_eq]
      dsimp only [w]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hα_eq]
    exact hA_posdef w hw_ne
  obtain ⟨R₂, hR₂_det, hR₂_eq⟩ := exists_unimodular_two_eq_one α.toNat α β γ (by omega) hα_pos hdet2
  obtain ⟨hR_det, hR_conj'⟩ := mat3_block_diag_conj α β γ R₂ hR₂_det hR₂_eq
  set R : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0; 0, R₂ 0 0, R₂ 0 1; 0, R₂ 1 0, R₂ 1 1]
  have hR_conj : Rᵀ * A₂ * R = 1 := by
    rw [show A₂ = !![1, 0, 0; 0, α, β; 0, β, γ] from hA₂_form]
    exact hR_conj'
  set W := P * Q * R
  have hW_det : W.det = 1 := by
    dsimp only [W]; rw [Matrix.det_mul, Matrix.det_mul, hP_det, hQ_det, hR_det]; norm_num
  have hW_conj : Wᵀ * A * W = 1 := by
    have : Wᵀ * A * W = Rᵀ * A₂ * R := by
      dsimp only [W, A₂, A₁]
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [this, hR_conj]
  set U := W.adjugate
  have hWU : W * U = 1 := by rw [Matrix.mul_adjugate, hW_det, one_smul]
  have hA_eq : A = Uᵀ * U := by
    calc A = 1 * A * 1 := by simp
      _ = (W * U)ᵀ * A * (W * U) := by rw [hWU, Matrix.transpose_one]
      _ = Uᵀ * (Wᵀ * A * W) * U := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hW_conj, Matrix.mul_one]
  have h00 := congr_fun (congr_fun hA_eq 0) 0
  simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero] at h00
  refine ⟨(U 0 0).natAbs, (U 1 0).natAbs, (U 2 0).natAbs, ?_⟩
  zify
  rw [sq_abs, sq_abs, sq_abs]
  linear_combination -h00

private lemma legendre_three_squares_mod8 {m : ℕ} (hm8 : m % 8 = 2 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hm_pos : 0 < m := by omega
  obtain ⟨s, m₀, hsf, hm₀_pos, heq⟩ := exists_sq_mul_squarefree m hm_pos
  have hs_odd : s % 2 = 1 := by
    by_contra heven
    have h4 : 4 ∣ s ^ 2 := by
      refine ⟨(s / 2) ^ 2, ?_⟩
      have hs1 : s = 2 * (s / 2) := by omega
      calc s ^ 2 = (2 * (s / 2)) ^ 2 := by rw [← hs1]
        _ = 4 * (s / 2) ^ 2 := by ring
    have h4m : 4 ∣ m := by rw [← heq]; exact dvd_mul_of_dvd_left h4 m₀
    omega
  have hs_sq8 : s ^ 2 % 8 = 1 := by
    have hlt := Nat.mod_lt s (by decide : 0 < 8)
    rw [Nat.pow_mod]
    have : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  have hm₀8 : m₀ % 8 = 2 ∨ m₀ % 8 = 5 ∨ m₀ % 8 = 6 := by
    have hmod : m % 8 = (s ^ 2 % 8 * (m₀ % 8)) % 8 := by rw [← heq, Nat.mul_mod]
    rw [hs_sq8, one_mul, Nat.mod_mod] at hmod
    omega
  obtain ⟨x, y, z, hxyz⟩ := legendre_three_squares_of_squarefree hsf hm₀_pos hm₀8
  refine ⟨s * x, s * y, s * z, ?_⟩
  calc (s * x) ^ 2 + (s * y) ^ 2 + (s * z) ^ 2 = s ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by ring
    _ = s ^ 2 * m₀ := by rw [hxyz]
    _ = m := heq

private lemma three_distinct_squares_of_mod16 {m : ℕ}
    (hm : m % 8 = 5 ∨ m % 16 = 10 ∨ m % 16 = 14) :
    ∃ x y z : ℕ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hm8 : m % 8 = 2 ∨ m % 8 = 5 ∨ m % 8 = 6 := by omega
  obtain ⟨x, y, z, hxyz⟩ := legendre_three_squares_mod8 hm8
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz⟩
  · intro h; subst h; exact ne_of_two_sq_add_sq_mod16 (a := x) (b := z) (by linarith) hm
  · intro h; subst h; exact ne_of_two_sq_add_sq_mod16 (a := x) (b := y) (by linarith) hm
  · intro h; subst h; exact ne_of_two_sq_add_sq_mod16 (a := y) (b := x) (by linarith) hm

private lemma exists_in_mod_eight (s r : ℕ) (hr : r < 8) (hs : 8 ≤ s) :
    ∃ e : ℕ, s - 8 < e ∧ e ≤ s ∧ e % 8 = r := by
  set d := (s % 8 + 8 - r) % 8
  refine ⟨s - d, ?_, ?_, ?_⟩ <;> omega

private lemma rep_five_of_three_distinct {m : ℕ}
    (hm : m % 8 = 5 ∨ m % 16 = 10 ∨ m % 16 = 14) :
    HasRep (Set.range fun k : ℕ => k ^ 2) 5 m := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hsum⟩ := three_distinct_squares_of_mod16 hm
  have h1 : x ^ 2 ≠ y ^ 2 := fun h => hxy (Nat.pow_left_injective (by decide : 2 ≠ 0) h)
  have h2 : x ^ 2 ≠ z ^ 2 := fun h => hxz (Nat.pow_left_injective (by decide : 2 ≠ 0) h)
  have h3 : y ^ 2 ≠ z ^ 2 := fun h => hyz (Nat.pow_left_injective (by decide : 2 ≠ 0) h)
  have hx_not : x ^ 2 ∉ ({y ^ 2, z ^ 2} : Finset ℕ) := by
    rw [Finset.mem_insert, Finset.mem_singleton]; exact not_or.mpr ⟨h1, h2⟩
  refine ⟨{x ^ 2, y ^ 2, z ^ 2}, ?_, ?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
    · exact ⟨z, rfl⟩
  · rw [Finset.card_insert_of_notMem hx_not, Finset.card_pair h3]; decide
  · rw [Finset.sum_insert hx_not, Finset.sum_pair h3, ← add_assoc, hsum]

private lemma rep_five_of_one_sq {n r : ℕ} (hn : 1000 ≤ n) (hr : r < 8)
    (hmod : (n + 16 - r ^ 2 % 16) % 8 = 5 ∨
      (n + 16 - r ^ 2 % 16) % 16 = 10 ∨ (n + 16 - r ^ 2 % 16) % 16 = 14) :
    HasRep (Set.range fun k : ℕ => k ^ 2) 5 n := by
  set s := Nat.sqrt n
  have hs_ge : 31 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_le : s ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hs_lt : n < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  obtain ⟨e, he_gt, he_le, he_mod⟩ := exists_in_mod_eight s r hr (by omega)
  have he_ge : 24 ≤ e := by omega
  have he2_le : e ^ 2 ≤ n := le_trans (Nat.pow_le_pow_left he_le 2) hs_le
  have he2_mod : e ^ 2 % 16 = r ^ 2 % 16 := by
    have he8 : e % 8 = r := he_mod
    have : (e - r) % 8 = 0 := by omega
    obtain ⟨q, hq⟩ : 8 ∣ (e - r) := Nat.dvd_of_mod_eq_zero this
    have heq : e = r + 8 * q := by omega
    have hsq : e ^ 2 = r ^ 2 + 16 * (q * r + 4 * q ^ 2) := by rw [heq]; ring
    rw [hsq, Nat.add_mul_mod_self_left]
  set m := n - e ^ 2
  have hm_mod : m % 8 = 5 ∨ m % 16 = 10 ∨ m % 16 = 14 := by omega
  have hm_lt : m < e ^ 2 := by
    have h1 : (s + 1) ^ 2 ≤ (e + 8) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (e + 8) ^ 2 < 2 * e ^ 2 := by clear * - he_ge; nlinarith
    omega
  obtain ⟨x, y, z, hxy, hxz, hyz, hsum⟩ := three_distinct_squares_of_mod16 hm_mod
  have h1 : x ^ 2 ≠ y ^ 2 := fun h => hxy (Nat.pow_left_injective (by decide : 2 ≠ 0) h)
  have h2 : x ^ 2 ≠ z ^ 2 := fun h => hxz (Nat.pow_left_injective (by decide : 2 ≠ 0) h)
  have h3 : y ^ 2 ≠ z ^ 2 := fun h => hyz (Nat.pow_left_injective (by decide : 2 ≠ 0) h)
  have hx_not : x ^ 2 ∉ ({y ^ 2, z ^ 2} : Finset ℕ) := by
    rw [Finset.mem_insert, Finset.mem_singleton]; exact not_or.mpr ⟨h1, h2⟩
  have he_not : e ^ 2 ∉ ({x ^ 2, y ^ 2, z ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> omega
  refine ⟨insert (e ^ 2) {x ^ 2, y ^ 2, z ^ 2}, ?_, ?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨e, rfl⟩
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
    · exact ⟨z, rfl⟩
  · rw [Finset.card_insert_of_notMem he_not, Finset.card_insert_of_notMem hx_not,
      Finset.card_pair h3]; decide
  · rw [Finset.sum_insert he_not, Finset.sum_insert hx_not, Finset.sum_pair h3]
    omega

private lemma rep_five_of_two_sq {n r₁ r₂ : ℕ} (hn : 6000 ≤ n) (hr₁ : r₁ < 8) (hr₂ : r₂ < 8)
    (hmod : (n + 32 - r₁ ^ 2 % 16 - r₂ ^ 2 % 16) % 8 = 5 ∨
      (n + 32 - r₁ ^ 2 % 16 - r₂ ^ 2 % 16) % 16 = 10 ∨
      (n + 32 - r₁ ^ 2 % 16 - r₂ ^ 2 % 16) % 16 = 14) :
    HasRep (Set.range fun k : ℕ => k ^ 2) 5 n := by
  set s₁ := Nat.sqrt (2 * n / 3)
  have hs₁_ge : 63 ≤ s₁ := Nat.le_sqrt.mpr (by omega)
  have hs₁_le : s₁ ^ 2 ≤ 2 * n / 3 := by simpa [sq] using Nat.sqrt_le (2 * n / 3)
  have hs₁_lt : 2 * n / 3 < (s₁ + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (2 * n / 3)
  obtain ⟨e, he_gt, he_le, he_mod⟩ := exists_in_mod_eight s₁ r₁ hr₁ (by omega)
  have he_ge : 56 ≤ e := by omega
  have he2_le : e ^ 2 ≤ 2 * n / 3 := le_trans (Nat.pow_le_pow_left he_le 2) hs₁_le
  have hn_lt_2e2 : n < 2 * e ^ 2 := by
    have h1 : (s₁ + 1) ^ 2 ≤ (e + 8) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : 3 * (e + 8) ^ 2 < 4 * e ^ 2 := by clear * - he_ge; nlinarith
    omega
  set rem := n - e ^ 2
  have hrem_ge : 2000 ≤ rem := by omega
  have hrem_lt_e2 : rem < e ^ 2 := by omega
  set s₂ := Nat.sqrt rem
  have hs₂_ge : 44 ≤ s₂ := Nat.le_sqrt.mpr (by omega)
  have hs₂_le : s₂ ^ 2 ≤ rem := by simpa [sq] using Nat.sqrt_le rem
  have hs₂_lt : rem < (s₂ + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt rem
  obtain ⟨d, hd_gt, hd_le, hd_mod⟩ := exists_in_mod_eight s₂ r₂ hr₂ (by omega)
  have hd_ge : 37 ≤ d := by omega
  have hd2_le : d ^ 2 ≤ rem := le_trans (Nat.pow_le_pow_left hd_le 2) hs₂_le
  have hd2_lt_e2 : d ^ 2 < e ^ 2 := by omega
  have he2_mod : e ^ 2 % 16 = r₁ ^ 2 % 16 := by
    have : (e - r₁) % 8 = 0 := by omega
    obtain ⟨q, hq⟩ : 8 ∣ (e - r₁) := Nat.dvd_of_mod_eq_zero this
    have heq : e = r₁ + 8 * q := by omega
    have hsq : e ^ 2 = r₁ ^ 2 + 16 * (q * r₁ + 4 * q ^ 2) := by rw [heq]; ring
    rw [hsq, Nat.add_mul_mod_self_left]
  have hd2_mod : d ^ 2 % 16 = r₂ ^ 2 % 16 := by
    have : (d - r₂) % 8 = 0 := by omega
    obtain ⟨q, hq⟩ : 8 ∣ (d - r₂) := Nat.dvd_of_mod_eq_zero this
    have heq : d = r₂ + 8 * q := by omega
    have hsq : d ^ 2 = r₂ ^ 2 + 16 * (q * r₂ + 4 * q ^ 2) := by rw [heq]; ring
    rw [hsq, Nat.add_mul_mod_self_left]
  set m := rem - d ^ 2
  have hm_mod : m % 8 = 5 ∨ m % 16 = 10 ∨ m % 16 = 14 := by omega
  have hm_lt_d2 : m < d ^ 2 := by
    have h1 : (s₂ + 1) ^ 2 ≤ (d + 8) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (d + 8) ^ 2 < 2 * d ^ 2 := by clear * - hd_ge; nlinarith
    omega
  obtain ⟨x, y, z, hxy, hxz, hyz, hsum⟩ := three_distinct_squares_of_mod16 hm_mod
  have h1 : x ^ 2 ≠ y ^ 2 := fun h => hxy (Nat.pow_left_injective (by decide : 2 ≠ 0) h)
  have h2 : x ^ 2 ≠ z ^ 2 := fun h => hxz (Nat.pow_left_injective (by decide : 2 ≠ 0) h)
  have h3 : y ^ 2 ≠ z ^ 2 := fun h => hyz (Nat.pow_left_injective (by decide : 2 ≠ 0) h)
  have hx_not : x ^ 2 ∉ ({y ^ 2, z ^ 2} : Finset ℕ) := by
    rw [Finset.mem_insert, Finset.mem_singleton]; exact not_or.mpr ⟨h1, h2⟩
  have hd_not : d ^ 2 ∉ ({x ^ 2, y ^ 2, z ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> omega
  have he_not : e ^ 2 ∉ insert (d ^ 2) ({x ^ 2, y ^ 2, z ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;> omega
  refine ⟨insert (e ^ 2) (insert (d ^ 2) {x ^ 2, y ^ 2, z ^ 2}), ?_, ?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact ⟨e, rfl⟩
    · exact ⟨d, rfl⟩
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
    · exact ⟨z, rfl⟩
  · rw [Finset.card_insert_of_notMem he_not, Finset.card_insert_of_notMem hd_not,
      Finset.card_insert_of_notMem hx_not, Finset.card_pair h3]
  · rw [Finset.sum_insert he_not, Finset.sum_insert hd_not, Finset.sum_insert hx_not,
      Finset.sum_pair h3]
    omega

theorem erdos_338.variants.squares :
    basisOrder (Set.range fun k : ℕ ↦ k ^ 2) = 4 ∧
      restrictedOrder (Set.range fun k : ℕ ↦ k ^ 2) = 5 := by
  set Sq : Set ℕ := Set.range fun k : ℕ ↦ k ^ 2
  refine ⟨basisOrder_eq_of (k := 4) ?_ ?_, restrictedOrder_eq_of (k := 5) ?_ ?_⟩
  · -- HasOrder Sq 4
    rw [HasOrder, Filter.eventually_atTop]
    refine ⟨0, fun n _ => ?_⟩
    obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
    refine ⟨a ^ 2 ::ₘ b ^ 2 ::ₘ c ^ 2 ::ₘ {d ^ 2}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
      · exact ⟨c, rfl⟩
      · exact ⟨d, rfl⟩
    · simp
    · simp only [Multiset.sum_cons, Multiset.sum_singleton]
      linarith
  · -- ∀ h < 4, ¬ HasOrder Sq h
    intro h hh hord
    rw [HasOrder, Filter.eventually_atTop] at hord
    obtain ⟨N, hN⟩ := hord
    let m := 8 * N + 7
    have hm : N ≤ m := by dsimp only [m]; omega
    obtain ⟨S, hS, hcard, hsum⟩ := hN m hm
    obtain ⟨a, b, c, habc⟩ := multiset_card_le_three_sq hS (by omega)
    have ha := sq_mod_eight a
    have hb := sq_mod_eight b
    have hc := sq_mod_eight c
    dsimp only [m] at hsum
    omega
  · -- HasRestrictedOrder Sq 5
    rw [HasRestrictedOrder, Filter.eventually_atTop]
    refine ⟨6000, fun n hn => ?_⟩
    have hlt16 : n % 16 < 16 := Nat.mod_lt n (by decide)
    interval_cases h : n % 16
    · exact rep_five_of_two_sq hn (r₁ := 1) (r₂ := 1) (by decide) (by decide) (by omega)
    · exact rep_five_of_one_sq (by omega) (r := 2) (by decide) (by omega)
    · exact rep_five_of_two_sq hn (r₁ := 1) (r₂ := 2) (by decide) (by decide) (by omega)
    · exact rep_five_of_one_sq (by omega) (r := 3) (by decide) (by omega)
    · exact rep_five_of_two_sq hn (r₁ := 1) (r₂ := 3) (by decide) (by decide) (by omega)
    · exact rep_five_of_three_distinct (by omega)
    · exact rep_five_of_one_sq (by omega) (r := 1) (by decide) (by omega)
    · exact rep_five_of_two_sq hn (r₁ := 1) (r₂ := 1) (by decide) (by decide) (by omega)
    · exact rep_five_of_two_sq hn (r₁ := 1) (r₂ := 3) (by decide) (by decide) (by omega)
    · exact rep_five_of_one_sq (by omega) (r := 2) (by decide) (by omega)
    · exact rep_five_of_three_distinct (by omega)
    · exact rep_five_of_one_sq (by omega) (r := 1) (by decide) (by omega)
    · exact rep_five_of_two_sq hn (r₁ := 1) (r₂ := 1) (by decide) (by decide) (by omega)
    · exact rep_five_of_three_distinct (by omega)
    · exact rep_five_of_three_distinct (by omega)
    · exact rep_five_of_two_sq hn (r₁ := 1) (r₂ := 1) (by decide) (by decide) (by omega)
  · -- ∀ t < 5, ¬ HasRestrictedOrder Sq t
    intro t ht hord
    rw [HasRestrictedOrder, Filter.eventually_atTop] at hord
    obtain ⟨N, hN⟩ := hord
    have hle : N ≤ 2 * 4 ^ N := by
      clear hN
      induction N with
      | zero => decide
      | succ k ih =>
        have h4 : 2 * 4 ^ (k + 1) = 4 * (2 * 4 ^ k) := by ring
        have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
        omega
    obtain ⟨S, hS, hcard, hsum⟩ := hN (2 * 4 ^ N) hle
    exact not_four_distinct_squares_two_mul_four_pow N ⟨S, hS, by omega, hsum⟩

end Helpers

end Erdos338
