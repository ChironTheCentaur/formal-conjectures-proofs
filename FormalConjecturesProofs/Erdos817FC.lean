module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section

section APDefs

variable {α : Type*} [AddCommMonoid α]

/--
A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$
if $S = \{a, a + d, ..., a + (l - 1)d\}$, if $l$ if finite, else $S = \{a, a + d, a + 2d, ...\}.
This can be written as `s.IsAPOfLengthWith l a d`, where `l : ℕ∞` may take the infinite
value `⊤`.
-/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/--
The predicate that a set `s` is an arithmetic progression of length `l` (possibly infinite).
This predicate does not assert a specific value for the first term or the difference of the
arithmetic progression.
-/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- We say that a set `s` is free of arithmetic progressions of length `l` if `s` contains no
non-trivial arithmetic progressions of length `l`. Written as `Set.IsAPOfLengthFree s l`. --/
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

end APDefs

open Filter

namespace Erdos817

/-- Define $g_k(n)$ to be the minimal $N$ such that $\{1, ..., N\}$ contains some $A$ of
size $|A| = n$ such that
$$
  \langle A\rangle = \left\{\sum_{a \in A} \epsilon_a a : \epsilon_a \in\{0, 1\}\right\}
$$
contains no non-trivial $k$-term arithmetic progression. -/
noncomputable
def g (k : ℕ) (n : ℕ) : ℕ := sInf { N | ∃ A ⊆ Finset.Icc 1 N, A.card = n ∧
    ∀ s, s ⊆ { ∑ a ∈ B, a | B ∈ A.powerset } → s.IsAPOfLengthFree k}

private lemma isAPOfLength_three_of_pos {a d : ℕ} (hd : 0 < d) :
    ({a, a + d, a + 2 * d} : Set ℕ).IsAPOfLength (3 : ℕ) := by
  refine ⟨a, d, ?_, ?_⟩
  · have hcoe : ({a, a + d, a + 2 * d} : Set ℕ) =
        (({a, a + d, a + 2 * d} : Finset ℕ) : Set ℕ) := by
      simp
    rw [hcoe, ENat.card_coe_set_eq]
    norm_cast
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp⟩
      · exact ⟨2, by norm_num, by simp⟩
    · rintro ⟨m, hm, rfl⟩
      have hm' : m < 3 := by exact_mod_cast hm
      interval_cases m <;> simp

private lemma eq_of_add_eq_two_mul_of_isAPOfLengthFree_three {S : Set ℕ}
    (hS : S.IsAPOfLengthFree (3 : ℕ)) {x y z : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (h : x + z = 2 * y) :
    x = y ∧ z = y := by
  by_cases hxz : x = z
  · omega
  · exfalso
    rcases lt_or_gt_of_ne hxz with hlt | hgt
    · have hd : 0 < y - x := by omega
      have hy' : y = x + (y - x) := by omega
      have hz' : z = x + 2 * (y - x) := by omega
      have hsub : ({x, x + (y - x), x + 2 * (y - x)} : Set ℕ) ⊆ S := by
        intro w hw
        rcases hw with rfl | rfl | rfl
        · exact hx
        · rwa [← hy']
        · rwa [← hz']
      have hle : ((3 : ℕ) : ℕ∞) ≤ 1 := hS _ hsub (isAPOfLength_three_of_pos hd)
      exact absurd hle (by decide)
    · have hd : 0 < y - z := by omega
      have hy' : y = z + (y - z) := by omega
      have hx' : x = z + 2 * (y - z) := by omega
      have hsub : ({z, z + (y - z), z + 2 * (y - z)} : Set ℕ) ⊆ S := by
        intro w hw
        rcases hw with rfl | rfl | rfl
        · exact hz
        · rwa [← hy']
        · rwa [← hx']
      have hle : ((3 : ℕ) : ℕ∞) ≤ 1 := hS _ hsub (isAPOfLength_three_of_pos hd)
      exact absurd hle (by decide)

private lemma sum_pow_three_succ {n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.range (n + 1)) :
    ∑ i ∈ I, 3 ^ i =
      (if 0 ∈ I then 1 else 0) +
        3 * ∑ i ∈ (Finset.range n).filter (fun i => i + 1 ∈ I), 3 ^ i := by
  have hfilter : (Finset.range (n + 1)).filter (· ∈ I) = I := by
    ext i
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hi => hI hi
  conv_lhs => rw [← hfilter, Finset.sum_filter, Finset.sum_range_succ']
  simp only [pow_zero]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [pow_succ']
  · simp

private lemma pow_three_subset_sums_no_3ap :
    ∀ n : ℕ, ∀ I J K : Finset ℕ,
      I ⊆ Finset.range n → J ⊆ Finset.range n → K ⊆ Finset.range n →
      (∑ i ∈ I, 3 ^ i) + (∑ k ∈ K, 3 ^ k) = 2 * (∑ j ∈ J, 3 ^ j) →
      ∑ i ∈ I, 3 ^ i = ∑ j ∈ J, 3 ^ j
  | 0, I, J, K, hI, hJ, _, _ => by
    rw [Finset.range_zero, Finset.subset_empty] at hI hJ
    simp [hI, hJ]
  | n + 1, I, J, K, hI, hJ, hK, heq => by
    rw [sum_pow_three_succ hI, sum_pow_three_succ hJ, sum_pow_three_succ hK] at heq
    rw [sum_pow_three_succ hI, sum_pow_three_succ hJ]
    by_cases h0I : 0 ∈ I <;> by_cases h0J : 0 ∈ J <;> by_cases h0K : 0 ∈ K <;>
      simp only [h0I, h0J, h0K, ↓reduceIte] at heq ⊢
    all_goals
      try omega
    · have hs :
          (∑ i ∈ (Finset.range n).filter (fun i => i + 1 ∈ I), 3 ^ i) +
            (∑ k ∈ (Finset.range n).filter (fun k => k + 1 ∈ K), 3 ^ k) =
          2 * (∑ j ∈ (Finset.range n).filter (fun j => j + 1 ∈ J), 3 ^ j) := by
        omega
      rw [pow_three_subset_sums_no_3ap n _ _ _
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _) hs]
    · have hs :
          (∑ i ∈ (Finset.range n).filter (fun i => i + 1 ∈ I), 3 ^ i) +
            (∑ k ∈ (Finset.range n).filter (fun k => k + 1 ∈ K), 3 ^ k) =
          2 * (∑ j ∈ (Finset.range n).filter (fun j => j + 1 ∈ J), 3 ^ j) := by
        omega
      rw [pow_three_subset_sums_no_3ap n _ _ _
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _) hs]

private lemma g_set_nonempty (n : ℕ) :
    { N | ∃ A ⊆ Finset.Icc 1 N, A.card = n ∧
      ∀ s, s ⊆ { ∑ a ∈ B, a | B ∈ A.powerset } → s.IsAPOfLengthFree (3 : ℕ) }.Nonempty := by
  refine ⟨3 ^ n, (Finset.range n).image (3 ^ ·), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    simp only [Finset.mem_Icc]
    exact ⟨Nat.one_le_pow i 3 (by norm_num), Nat.pow_le_pow_right (by norm_num) (le_of_lt hi)⟩
  · rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num)),
      Finset.card_range]
  · intro s hs t ht hAP
    rcases hAP with ⟨a, d, hcard, heq⟩
    have hmem : ∀ m < 3, ∃ I ⊆ Finset.range n, a + m * d = ∑ i ∈ I, 3 ^ i := by
      intro m hm
      have hmt : a + m * d ∈ t := by
        rw [heq]
        exact ⟨m, by exact_mod_cast hm, by simp⟩
      have hms : a + m * d ∈ { ∑ x ∈ B, x | B ∈ ((Finset.range n).image (3 ^ ·)).powerset } :=
        hs (ht hmt)
      rcases hms with ⟨B, hB, hBsum⟩
      rw [Finset.mem_powerset] at hB
      refine ⟨(Finset.range n).filter (fun i => 3 ^ i ∈ B), Finset.filter_subset _ _, ?_⟩
      rw [← hBsum]
      have hBimg : ((Finset.range n).filter (fun i => 3 ^ i ∈ B)).image (3 ^ ·) = B := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨i, ⟨_, hiB⟩, rfl⟩
          exact hiB
        · intro hxB
          have hxA := hB hxB
          simp only [Finset.mem_image, Finset.mem_range] at hxA
          rcases hxA with ⟨i, hi, rfl⟩
          exact ⟨i, ⟨hi, hxB⟩, rfl⟩
      conv_lhs => rw [← hBimg]
      exact Finset.sum_image (fun x _ y _ hxy => Nat.pow_right_injective (by norm_num) hxy)
    obtain ⟨I0, hI0, h0⟩ := hmem 0 (by norm_num)
    obtain ⟨I1, hI1, h1⟩ := hmem 1 (by norm_num)
    obtain ⟨I2, hI2, h2⟩ := hmem 2 (by norm_num)
    have hsum : (∑ i ∈ I0, 3 ^ i) + (∑ k ∈ I2, 3 ^ k) = 2 * (∑ j ∈ I1, 3 ^ j) := by
      rw [← h0, ← h1, ← h2]
      ring
    have heq01 := pow_three_subset_sums_no_3ap n I0 I1 I2 hI0 hI1 hI2 hsum
    have hd0 : d = 0 := by
      rw [← h0, ← h1] at heq01
      omega
    have ht_sub : t ⊆ ({a} : Set ℕ) := by
      intro x hx
      rw [heq] at hx
      rcases hx with ⟨m, _, rfl⟩
      simp [hd0]
    calc
      ((3 : ℕ) : ℕ∞) = ENat.card t := hcard.symm
      _ ≤ ENat.card ({a} : Set ℕ) :=
          ENat.card_le_card_of_injective (Set.inclusion_injective ht_sub)
      _ = 1 := by simp

private lemma card_le_of_ap_free {N n : ℕ} {A : Finset ℕ}
    (hAsub : A ⊆ Finset.Icc 1 N) (hAcard : A.card = n)
    (hAap : ∀ s, s ⊆ { ∑ a ∈ B, a | B ∈ A.powerset } → s.IsAPOfLengthFree (3 : ℕ)) :
    3 ^ n ≤ 2 * n * N + 1 := by
  let S : Set ℕ := { ∑ a ∈ B, a | B ∈ A.powerset }
  have hS : S.IsAPOfLengthFree (3 : ℕ) := hAap S Set.Subset.rfl
  have hmem : ∀ T : Finset A, (∑ a ∈ T, (a : ℕ)) ∈ S := by
    intro T
    refine ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro x hx
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
      rcases hx with ⟨a, _, rfl⟩
      exact a.2
    · rw [Finset.sum_map]
      rfl
  let f : (A → Fin 3) → ℕ := fun c => ∑ a : A, (c a : ℕ) * (a : ℕ)
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ hfc
    by_contra hne
    let P2 : Finset A := Finset.univ.filter (fun a : A => (c₁ a : ℕ) = (c₂ a : ℕ) + 2)
    let P1 : Finset A := Finset.univ.filter (fun a : A => (c₁ a : ℕ) = (c₂ a : ℕ) + 1)
    let N1 : Finset A := Finset.univ.filter (fun a : A => (c₂ a : ℕ) = (c₁ a : ℕ) + 1)
    let N2 : Finset A := Finset.univ.filter (fun a : A => (c₂ a : ℕ) = (c₁ a : ℕ) + 2)
    let p2 : ℕ := ∑ a ∈ P2, (a : ℕ)
    let p1 : ℕ := ∑ a ∈ P1, (a : ℕ)
    let n1 : ℕ := ∑ a ∈ N1, (a : ℕ)
    let n2 : ℕ := ∑ a ∈ N2, (a : ℕ)
    have hpt : ∀ a : A,
        (c₁ a : ℕ) * (a : ℕ) +
          (if (c₂ a : ℕ) = (c₁ a : ℕ) + 1 then (a : ℕ) else 0) +
          2 * (if (c₂ a : ℕ) = (c₁ a : ℕ) + 2 then (a : ℕ) else 0) =
        (c₂ a : ℕ) * (a : ℕ) +
          2 * (if (c₁ a : ℕ) = (c₂ a : ℕ) + 2 then (a : ℕ) else 0) +
          (if (c₁ a : ℕ) = (c₂ a : ℕ) + 1 then (a : ℕ) else 0) := by
      intro a
      rcases c₁ a with ⟨u, hu⟩
      rcases c₂ a with ⟨v, hv⟩
      dsimp only
      interval_cases u <;> interval_cases v <;> simp <;> ring
    have hsum_eq := Finset.sum_congr (s₁ := (Finset.univ : Finset A)) rfl (fun a _ => hpt a)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at hsum_eq
    have hbal : 2 * p2 + p1 = n1 + 2 * n2 := by
      change f c₁ + n1 + 2 * n2 = f c₂ + 2 * p2 + p1 at hsum_eq
      omega
    have hP2P1 : Disjoint P2 P1 := Finset.disjoint_filter.2 (fun _ _ h1 h2 => by omega)
    have hN1N2 : Disjoint N1 N2 := Finset.disjoint_filter.2 (fun _ _ h1 h2 => by omega)
    have hP2N1 : Disjoint P2 N1 := Finset.disjoint_filter.2 (fun _ _ h1 h2 => by omega)
    have hP2N2 : Disjoint P2 N2 := Finset.disjoint_filter.2 (fun _ _ h1 h2 => by omega)
    have hP1N1 : Disjoint P1 N1 := Finset.disjoint_filter.2 (fun _ _ h1 h2 => by omega)
    have hxS : p2 + p1 ∈ S := by
      have h := hmem (P2 ∪ P1)
      rwa [Finset.sum_union hP2P1] at h
    have hyS : n1 + n2 ∈ S := by
      have h := hmem (N1 ∪ N2)
      rwa [Finset.sum_union hN1N2] at h
    have hzS : p2 + n1 ∈ S := by
      have h := hmem (P2 ∪ N1)
      rwa [Finset.sum_union hP2N1] at h
    have hxyz : (p2 + p1) + (p2 + n1) = 2 * (n1 + n2) := by omega
    have hstep1 := eq_of_add_eq_two_mul_of_isAPOfLengthFree_three hS hxS hyS hzS hxyz
    have hp2 : p2 = n2 := by omega
    have hp1 : p1 = n1 := by omega
    have hex : ∃ a₀ : A, c₁ a₀ ≠ c₂ a₀ := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨a₀, ha₀⟩ := hex
    have ha₀_val : (c₁ a₀ : ℕ) ≠ (c₂ a₀ : ℕ) := fun h => ha₀ (Fin.ext h)
    have ha₀_pos : 0 < (a₀ : ℕ) := by
      have := (Finset.mem_Icc.1 (hAsub a₀.2)).1
      omega
    have h0S : (0 : ℕ) ∈ S := by
      simpa using hmem ∅
    have hu := (c₁ a₀).isLt
    have hv := (c₂ a₀).isLt
    have hcases : a₀ ∈ P2 ∨ a₀ ∈ N2 ∨ a₀ ∈ P1 ∨ a₀ ∈ N1 := by
      simp only [P2, P1, N1, N2, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rcases hcases with hmem2 | hmem2 | hmem1 | hmem1
    · have hp2_pos : 0 < p2 :=
        lt_of_lt_of_le ha₀_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem2)
      have hp2S : p2 ∈ S := hmem P2
      have hp2n2S : p2 + n2 ∈ S := by
        have h := hmem (P2 ∪ N2)
        rwa [Finset.sum_union hP2N2] at h
      have h0eq := eq_of_add_eq_two_mul_of_isAPOfLengthFree_three hS h0S hp2S hp2n2S (by omega)
      omega
    · have hn2_pos : 0 < n2 :=
        lt_of_lt_of_le ha₀_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem2)
      have hp2S : p2 ∈ S := hmem P2
      have hp2n2S : p2 + n2 ∈ S := by
        have h := hmem (P2 ∪ N2)
        rwa [Finset.sum_union hP2N2] at h
      have h0eq := eq_of_add_eq_two_mul_of_isAPOfLengthFree_three hS h0S hp2S hp2n2S (by omega)
      omega
    · have hp1_pos : 0 < p1 :=
        lt_of_lt_of_le ha₀_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem1)
      have hp1S : p1 ∈ S := hmem P1
      have hp1n1S : p1 + n1 ∈ S := by
        have h := hmem (P1 ∪ N1)
        rwa [Finset.sum_union hP1N1] at h
      have h0eq := eq_of_add_eq_two_mul_of_isAPOfLengthFree_three hS h0S hp1S hp1n1S (by omega)
      omega
    · have hn1_pos : 0 < n1 :=
        lt_of_lt_of_le ha₀_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem1)
      have hp1S : p1 ∈ S := hmem P1
      have hp1n1S : p1 + n1 ∈ S := by
        have h := hmem (P1 ∪ N1)
        rwa [Finset.sum_union hP1N1] at h
      have h0eq := eq_of_add_eq_two_mul_of_isAPOfLengthFree_three hS h0S hp1S hp1n1S (by omega)
      omega
  have hf_sub : Finset.univ.image f ⊆ Finset.range (2 * n * N + 1) := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨c, rfl⟩
    rw [Finset.mem_range]
    have hle : f c ≤ ∑ _a : A, 2 * N := by
      refine Finset.sum_le_sum fun a _ => ?_
      have hc : (c a : ℕ) ≤ 2 := Nat.le_of_lt_succ (c a).isLt
      have ha : (a : ℕ) ≤ N := (Finset.mem_Icc.1 (hAsub a.2)).2
      exact Nat.mul_le_mul hc ha
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hAcard, smul_eq_mul] at hle
    have : n * (2 * N) = 2 * n * N := by ring
    omega
  have hcard_le := Finset.card_le_card hf_sub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, hAcard, Finset.card_range] at hcard_le
  exact hcard_le

/-- A problem of Erdős and Sárközy who proved
$$
  g_3(n) \gg \frac{3^n}{n^{O(1)}}.
$$ -/
theorem erdos_817.variants.bdd_power : ∃ O > (0 : ℝ),
    (fun (n : ℕ) => (3 ^ n : ℝ) / n ^ O) =O[atTop] fun n => (g 3 n : ℝ) := by
  refine ⟨1, by norm_num, Asymptotics.IsBigO.of_bound 4 ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨A, hAsub, hAcard, hAap⟩ := Nat.sInf_mem (g_set_nonempty n)
  have hle : 3 ^ n ≤ 2 * n * g 3 n + 1 := card_le_of_ap_free hAsub hAcard hAap
  have h3 : 2 ≤ 3 ^ n := by
    have : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hmul : 2 * (2 * n * g 3 n) = 4 * n * g 3 n := by ring
  have hnat : 3 ^ n ≤ 4 * n * g 3 n := by omega
  have hreal : (3 ^ n : ℝ) ≤ 4 * (n : ℝ) * (g 3 n : ℝ) := by exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.rpow_one, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_le_iff₀ hn_pos]
  linarith

end Erdos817
