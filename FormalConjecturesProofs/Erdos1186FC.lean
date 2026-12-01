module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Filter Asymptotics

namespace Erdos1186

def monoCount (k n : ℕ) (c : ℕ → Bool) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ =>
    p.1 + (k - 1) * p.2 ≤ n ∧ ∀ i < k, c (p.1 + i * p.2) = c p.1).card

noncomputable def minMonoCount (k n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ c : ℕ → Bool, monoCount k n c = m}

noncomputable def δ (k : ℕ) : ℝ :=
  atTop.liminf (fun n : ℕ ↦ (minMonoCount k n : ℝ) / (n : ℝ) ^ 2)

/-! ### Elementary bounds for `minMonoCount` and `liminf` -/

private lemma monoCount_le_sq (k n : ℕ) (c : ℕ → Bool) : monoCount k n c ≤ n ^ 2 := by
  unfold monoCount
  calc
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter _).card
      ≤ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = (Finset.Icc 1 n).card * (Finset.Icc 1 n).card := Finset.card_product _ _
    _ = n * n := by simp
    _ = n ^ 2 := (sq n).symm

private lemma minMonoCount_le (k n : ℕ) (c : ℕ → Bool) :
    minMonoCount k n ≤ monoCount k n c :=
  Nat.sInf_le ⟨c, rfl⟩

private lemma exists_minMonoCount (k n : ℕ) :
    ∃ c : ℕ → Bool, monoCount k n c = minMonoCount k n :=
  Nat.sInf_mem (s := {m : ℕ | ∃ c : ℕ → Bool, monoCount k n c = m})
    ⟨monoCount k n (fun _ => false), fun _ => false, rfl⟩

private lemma ratio_nonneg (k n : ℕ) :
    0 ≤ (minMonoCount k n : ℝ) / (n : ℝ) ^ 2 := by
  positivity

private lemma ratio_le_one (k n : ℕ) :
    (minMonoCount k n : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [div_le_one hpos]
    have hnat : minMonoCount k n ≤ n ^ 2 :=
      (minMonoCount_le k n (fun _ => false)).trans (monoCount_le_sq k n _)
    exact_mod_cast hnat

private lemma ratio_isBoundedUnder_ge (k : ℕ) :
    atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦ (minMonoCount k n : ℝ) / (n : ℝ) ^ 2) :=
  ⟨0, Filter.eventually_map.mpr (Eventually.of_forall (ratio_nonneg k))⟩

private lemma ratio_isCoboundedUnder_ge (k : ℕ) :
    atTop.IsCoboundedUnder (· ≥ ·) (fun n : ℕ ↦ (minMonoCount k n : ℝ) / (n : ℝ) ^ 2) :=
  Filter.IsBoundedUnder.isCoboundedUnder_ge
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall (ratio_le_one k))⟩

/-! ### Part 1: Probabilistic upper bound -/

private def allAP (k n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ => p.1 + (k - 1) * p.2 ≤ n

private def extFun (n : ℕ) (f : Fin n → Bool) (m : ℕ) : Bool :=
  if h : 1 ≤ m ∧ m ≤ n then f ⟨m - 1, by omega⟩ else false

private lemma card_const_on_finset (n : ℕ) (S : Finset (Fin n)) (b : Bool) :
    (Finset.univ.filter fun f : Fin n → Bool => ∀ x ∈ S, f x = b).card = 2 ^ (n - S.card) := by
  have hbij :
      (Finset.univ.filter fun f : Fin n → Bool => ∀ x ∈ S, f x = b).card =
        (Finset.univ : Finset ({x : Fin n // x ∉ S} → Bool)).card := by
    refine Finset.card_bij
      (fun (f : Fin n → Bool) _ (x : {x : Fin n // x ∉ S}) => f x.1)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      funext x
      by_cases hx : x ∈ S
      · rw [hf₁ x hx, hf₂ x hx]
      · exact congrFun heq ⟨x, hx⟩
    · intro g _
      refine ⟨fun x => if hx : x ∈ S then b else g ⟨x, hx⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro x hx
        simp [hx]
      · funext x
        simp [x.2]
  rw [hbij, Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ]
  have hcard : Fintype.card {x : Fin n // x ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [hcard]

private lemma card_mono_on_finset (n : ℕ) (S : Finset (Fin n)) (hS : S.Nonempty) :
    (Finset.univ.filter fun f : Fin n → Bool => ∃ b : Bool, ∀ x ∈ S, f x = b).card =
      2 * 2 ^ (n - S.card) := by
  set F0 := Finset.univ.filter fun f : Fin n → Bool => ∀ x ∈ S, f x = false
  set F1 := Finset.univ.filter fun f : Fin n → Bool => ∀ x ∈ S, f x = true
  have hunion :
      (Finset.univ.filter fun f : Fin n → Bool => ∃ b : Bool, ∀ x ∈ S, f x = b) = F0 ∪ F1 := by
    ext f
    simp only [F0, F1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Bool.exists_bool]
  have hdisj : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]
    intro f hf0 hf1
    simp only [F0, F1, Finset.mem_filter, Finset.mem_univ, true_and] at hf0 hf1
    obtain ⟨x, hx⟩ := hS
    have h0 := hf0 x hx
    have h1 := hf1 x hx
    rw [h0] at h1
    exact Bool.false_ne_true h1
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_const_on_finset, card_const_on_finset,
    two_mul]

private lemma sum_monoCount_eq (k n : ℕ) (hk : 2 ≤ k) :
    ∑ f : Fin n → Bool, monoCount k n (extFun n f) =
      (allAP k n).card * (2 * 2 ^ (n - k)) := by
  have hmono_eq : ∀ f : Fin n → Bool,
      monoCount k n (extFun n f) =
        ∑ p ∈ allAP k n, if (∀ i < k, extFun n f (p.1 + i * p.2) = extFun n f p.1) then 1 else 0 := by
    intro f
    unfold monoCount allAP
    rw [← Finset.filter_filter, Finset.card_filter]
  simp_rw [hmono_eq]
  rw [Finset.sum_comm]
  have hterm : ∀ p ∈ allAP k n,
      (∑ f : Fin n → Bool,
        if (∀ i < k, extFun n f (p.1 + i * p.2) = extFun n f p.1) then 1 else 0) =
        2 * 2 ^ (n - k) := by
    intro p hp
    simp only [allAP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨ha1, han⟩, ⟨hd1, _⟩⟩, hlen⟩ := hp
    let idx : Fin k → Fin n := fun i =>
      ⟨p.1 + i.1 * p.2 - 1, by
        have hi : i.1 ≤ k - 1 := by omega
        have hmul : i.1 * p.2 ≤ (k - 1) * p.2 := Nat.mul_le_mul_right p.2 hi
        omega⟩
    have hidx_inj : Function.Injective idx := by
      intro i j hij
      have hval : p.1 + i.1 * p.2 - 1 = p.1 + j.1 * p.2 - 1 := congrArg Fin.val hij
      have hmul : i.1 * p.2 = j.1 * p.2 := by omega
      have : i.1 = j.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p.2) hmul
      exact Fin.ext this
    let S : Finset (Fin n) := Finset.univ.image idx
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h, Finset.card_empty] at hScard
      omega
    rw [← Finset.card_filter]
    have hfilt :
        (Finset.univ.filter fun f : Fin n → Bool =>
          ∀ i < k, extFun n f (p.1 + i * p.2) = extFun n f p.1) =
        (Finset.univ.filter fun f : Fin n → Bool => ∃ b : Bool, ∀ x ∈ S, f x = b) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hf
        refine ⟨f ⟨p.1 - 1, by omega⟩, ?_⟩
        intro x hx
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨i, rfl⟩ := hx
        have hi_le : p.1 + i.1 * p.2 ≤ n := by
          have : i.1 * p.2 ≤ (k - 1) * p.2 := Nat.mul_le_mul_right p.2 (by omega)
          omega
        have h1 : 1 ≤ p.1 + i.1 * p.2 ∧ p.1 + i.1 * p.2 ≤ n := ⟨by omega, hi_le⟩
        have h0 : 1 ≤ p.1 ∧ p.1 ≤ n := ⟨ha1, han⟩
        have hfi := hf i.1 i.2
        simp only [extFun, h1, h0] at hfi
        exact hfi
      · rintro ⟨b, hb⟩ i hi
        have hi_le : p.1 + i * p.2 ≤ n := by
          have : i * p.2 ≤ (k - 1) * p.2 := Nat.mul_le_mul_right p.2 (by omega)
          omega
        have h1 : 1 ≤ p.1 + i * p.2 ∧ p.1 + i * p.2 ≤ n := ⟨by omega, hi_le⟩
        have h0 : 1 ≤ p.1 ∧ p.1 ≤ n := ⟨ha1, han⟩
        simp only [extFun, h1, h0]
        have hx1 : idx ⟨i, hi⟩ ∈ S := Finset.mem_image_of_mem idx (Finset.mem_univ _)
        have hx0 : idx ⟨0, by omega⟩ ∈ S := Finset.mem_image_of_mem idx (Finset.mem_univ _)
        have hb1 := hb _ hx1
        have hb0 := hb _ hx0
        simpa [idx] using hb1.trans hb0.symm
    rw [hfilt, card_mono_on_finset n S hSne, hScard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

private lemma two_mul_sum_Icc (M : ℕ) : 2 * ∑ d ∈ Finset.Icc 1 M, d = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hins, Finset.sum_insert hnotmem]
    linarith

private lemma card_allAP_eq_sum (k n : ℕ) (hk : 2 ≤ k) :
    (allAP k n).card = ∑ d ∈ Finset.Icc 1 (n / (k - 1)), (n - (k - 1) * d) := by
  unfold allAP
  rw [Finset.card_filter, Finset.sum_product_right]
  have hinner : ∀ d ∈ Finset.Icc 1 n,
      (∑ a ∈ Finset.Icc 1 n, if a + (k - 1) * d ≤ n then 1 else 0) = n - (k - 1) * d := by
    intro d hd
    rw [← Finset.card_filter]
    have hset :
        (Finset.Icc 1 n).filter (fun a => a + (k - 1) * d ≤ n) =
          Finset.Icc 1 (n - (k - 1) * d) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hset, Nat.card_Icc]
    omega
  rw [Finset.sum_congr rfl hinner]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    simp only [Finset.mem_Icc] at hd ⊢
    exact ⟨hd.1, hd.2.trans (Nat.div_le_self n (k - 1))⟩
  · intro d hd hnM
    simp only [Finset.mem_Icc] at hd hnM
    have hgt : n / (k - 1) < d := by omega
    have hmul : n < (k - 1) * d := by
      calc
        n < (k - 1) * (n / (k - 1) + 1) := Nat.lt_mul_div_succ n (by omega : 0 < k - 1)
        _ ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hgt
    omega

private lemma two_mul_card_allAP_le (k n : ℕ) (hk : 2 ≤ k) :
    2 * (k - 1) * (allAP k n).card ≤ n ^ 2 := by
  set M := n / (k - 1)
  have hsum_add :
      (∑ d ∈ Finset.Icc 1 M, (n - (k - 1) * d)) + (∑ d ∈ Finset.Icc 1 M, (k - 1) * d) =
        M * n := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ d ∈ Finset.Icc 1 M, (n - (k - 1) * d) + (k - 1) * d = n := by
      intro d hd
      simp only [Finset.mem_Icc] at hd
      have hle : (k - 1) * d ≤ n := by
        calc
          (k - 1) * d ≤ (k - 1) * M := Nat.mul_le_mul_left (k - 1) hd.2
          _ ≤ n := Nat.mul_div_le n (k - 1)
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
      Nat.add_sub_cancel]
  rw [← card_allAP_eq_sum k n hk, ← Finset.mul_sum] at hsum_add
  have h2 : 2 * (allAP k n).card + (k - 1) * (M * (M + 1)) = 2 * M * n := by
    have := two_mul_sum_Icc M
    nlinarith
  have h2z :
      2 * ((allAP k n).card : ℤ) + ((k - 1 : ℕ) : ℤ) * ((M : ℤ) * ((M : ℤ) + 1)) =
        2 * (M : ℤ) * (n : ℤ) := by
    exact_mod_cast h2
  have hle_z : 2 * ((k - 1 : ℕ) : ℤ) * ((allAP k n).card : ℤ) ≤ (n : ℤ) ^ 2 := by
    have hk0 : (0 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM0 : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg _
    have hsq : (0 : ℤ) ≤ ((n : ℤ) - ((k - 1 : ℕ) : ℤ) * (M : ℤ)) ^ 2 := sq_nonneg _
    have hnonneg : (0 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) ^ 2 * (M : ℤ) := by positivity
    nlinarith
  exact_mod_cast hle_z

private lemma prob_nat_bound (k n : ℕ) (hk : 2 ≤ k) (hn : k ≤ n) :
    (k - 1) * 2 ^ k * minMonoCount k n ≤ n ^ 2 := by
  have hsum_le :
      2 ^ n * minMonoCount k n ≤ (allAP k n).card * (2 * 2 ^ (n - k)) := by
    calc
      2 ^ n * minMonoCount k n
        = ∑ _f : Fin n → Bool, minMonoCount k n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
            simp
      _ ≤ ∑ f : Fin n → Bool, monoCount k n (extFun n f) :=
            Finset.sum_le_sum fun f _ => minMonoCount_le k n (extFun n f)
      _ = (allAP k n).card * (2 * 2 ^ (n - k)) := sum_monoCount_eq k n hk
  have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hcancel : 2 ^ k * minMonoCount k n ≤ 2 * (allAP k n).card := by
    have hpos : 0 < 2 ^ (n - k) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc
      2 ^ k * minMonoCount k n * 2 ^ (n - k)
        = (2 ^ k * 2 ^ (n - k)) * minMonoCount k n := by ring
      _ = 2 ^ n * minMonoCount k n := by rw [← hpow]
      _ ≤ (allAP k n).card * (2 * 2 ^ (n - k)) := hsum_le
      _ = 2 * (allAP k n).card * 2 ^ (n - k) := by ring
  calc
    (k - 1) * 2 ^ k * minMonoCount k n
      = (k - 1) * (2 ^ k * minMonoCount k n) := by ring
    _ ≤ (k - 1) * (2 * (allAP k n).card) := Nat.mul_le_mul_left (k - 1) hcancel
    _ = 2 * (k - 1) * (allAP k n).card := by ring
    _ ≤ n ^ 2 := two_mul_card_allAP_le k n hk

theorem erdos_1186.variants.probabilistic (k : ℕ) (hk : 2 ≤ k) :
    δ k ≤ 1 / (((k : ℝ) - 1) * 2 ^ k) := by
  unfold δ
  have hev : ∀ᶠ n : ℕ in atTop,
      (minMonoCount k n : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (((k : ℝ) - 1) * 2 ^ k) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    have hnat := prob_nat_bound k n hk hn
    have hreal : (((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) * (minMonoCount k n : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast hnat
    have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hkcast] at hreal
    have hkpos : (0 : ℝ) < ((k : ℝ) - 1) * 2 ^ k := by
      have : (1 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      positivity
    have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := by omega
        exact_mod_cast this
      positivity
    rw [div_le_div_iff₀ hnpos hkpos]
    linarith
  exact Filter.liminf_le_of_frequently_le hev.frequently (ratio_isBoundedUnder_ge k)

/-! ### Part 2: Van der Waerden's Theorem + Varnavides lower bound -/

private def HasMonoAP (k N r : ℕ) (c : ℕ → Fin r) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i < k, c (a + i * d) = c a

private def VdW (k r : ℕ) : Prop :=
  ∃ W : ℕ, 0 < W ∧ ∀ c : ℕ → Fin r, HasMonoAP k W r c

private def HasFan (k' r m N : ℕ) (c : ℕ → Fin r) : Prop :=
  HasMonoAP (k' + 1) N r c ∨
    ∃ (a : ℕ) (d : Fin m → ℕ) (col : Fin m → Fin r),
      Function.Injective col ∧
      (∀ s : Fin m, 0 < d s) ∧
      (∀ s : Fin m, k' * d s ≤ a) ∧
      a < N ∧
      (∀ s : Fin m, ∀ t : ℕ, 1 ≤ t → t ≤ k' → c (a - t * d s) = col s)

private lemma vdw_two (r : ℕ) (hr : 0 < r) : VdW 2 r := by
  refine ⟨r + 1, by omega, fun c => ?_⟩
  have hnotinj : ¬ Function.Injective (fun x : Fin (r + 1) => c x.1) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hceq, hij⟩ := hnotinj
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt_ij | hgt_ij
  · refine ⟨i.1, j.1 - i.1, by omega, by omega, fun t ht => ?_⟩
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · have : i.1 + 1 * (j.1 - i.1) = j.1 := by omega
      rw [this, hceq]
  · refine ⟨j.1, i.1 - j.1, by omega, by omega, fun t ht => ?_⟩
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · have : j.1 + 1 * (i.1 - j.1) = i.1 := by omega
      rw [this, ← hceq]

private lemma hasFan_exists (k' r : ℕ) (hk' : 2 ≤ k') (hr : 0 < r)
    (ih : ∀ R : ℕ, 0 < R → VdW k' R) :
    ∀ m : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ → Fin r, HasFan k' r m N c := by
  intro m
  induction m with
  | zero =>
    refine ⟨1, by omega, fun c => Or.inr ⟨0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, by omega, ?_⟩⟩
    · intro s; exact s.elim0
    · intro s; exact s.elim0
    · intro s; exact s.elim0
    · intro s; exact s.elim0
  | succ m ihm =>
    obtain ⟨M, hMpos, hM⟩ := ihm
    let R := r ^ M
    have hRpos : 0 < R := Nat.pos_of_ne_zero (pow_ne_zero M (by omega))
    obtain ⟨L, hLpos, hL⟩ := ih R hRpos
    have hcard_eq : Fintype.card (Fin M → Fin r) = R := by
      rw [Fintype.card_pi]
      simp [R]
    let e : (Fin M → Fin r) ≃ Fin R :=
      (Fintype.equivFin (Fin M → Fin r)).trans (finCongr hcard_eq)
    refine ⟨2 * L * M, by positivity, fun c => ?_⟩
    let C : ℕ → Fin R := fun b => e (fun x : Fin M => c (b * M + x.1))
    obtain ⟨b₀, step, hstep, hb₀, hC⟩ := hL C
    have hblock : ∀ j < k', ∀ x < M, c ((b₀ + j * step) * M + x) = c (b₀ * M + x) := by
      intro j hj x hx
      have heq : (fun y : Fin M => c ((b₀ + j * step) * M + y.1)) =
          (fun y : Fin M => c (b₀ * M + y.1)) := e.injective (hC j hj)
      exact congrFun heq ⟨x, hx⟩
    have hstep_lt : step < L := by
      have : 1 * step ≤ (k' - 1) * step := Nat.mul_le_mul_right step (by omega)
      omega
    have hb_bound : b₀ + k' * step < 2 * L := by
      have hk_split : k' * step = (k' - 1) * step + step := by
        cases k' with
        | zero => omega
        | succ n => simp [Nat.add_mul]
      omega
    have hb0_lt : b₀ < L := by omega
    rcases hM (fun x => c (b₀ * M + x)) with hmono | ⟨a₀, d, col, hcol_inj, hd_pos, hd_le, ha₀, hspoke⟩
    · left
      obtain ⟨a₁, d₁, hd₁, hlen₁, hcol₁⟩ := hmono
      refine ⟨b₀ * M + a₁, d₁, hd₁, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel] at hlen₁ ⊢
        have h1 : b₀ * M + (a₁ + k' * d₁) < (b₀ + 1) * M := by
          rw [Nat.add_mul, one_mul]
          omega
        have h2 : (b₀ + 1) * M ≤ 2 * L * M := Nat.mul_le_mul_right M (by omega)
        omega
      · intro i hi
        have := hcol₁ i hi
        rwa [Nat.add_assoc]
    · set a_base := b₀ * M + a₀
      set D := step * M
      by_cases hhit : ∃ s : Fin m, c a_base = col s
      · left
        obtain ⟨s, hs⟩ := hhit
        refine ⟨b₀ * M + (a₀ - k' * d s), d s, hd_pos s, ?_, ?_⟩
        · simp only [Nat.add_sub_cancel]
          have h1 : b₀ * M + (a₀ - k' * d s) + k' * d s = b₀ * M + a₀ := by
            have := hd_le s
            omega
          have h2 : b₀ * M + a₀ < (b₀ + 1) * M := by
            rw [Nat.add_mul, one_mul]
            omega
          have h3 : (b₀ + 1) * M ≤ 2 * L * M := Nat.mul_le_mul_right M (by omega)
          omega
        · intro i hi
          have hval : ∀ j ≤ k', c (b₀ * M + (a₀ - k' * d s) + j * d s) = col s := by
            intro j hj
            by_cases hjk : j = k'
            · rw [hjk]
              have : b₀ * M + (a₀ - k' * d s) + k' * d s = a_base := by
                have := hd_le s
                omega
              rw [this, hs]
            · have hjlt : j < k' := by omega
              have hsub_eq : b₀ * M + (a₀ - k' * d s) + j * d s = b₀ * M + (a₀ - (k' - j) * d s) := by
                have hkle := hd_le s
                have hjle : j * d s ≤ k' * d s := Nat.mul_le_mul_right (d s) hj
                have hsplit : (k' - j) * d s + j * d s = k' * d s := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel hj]
                omega
              rw [hsub_eq]
              exact hspoke s (k' - j) (by omega) (by omega)
          have h0 := hval 0 (by omega)
          simp only [Nat.zero_mul, Nat.add_zero] at h0
          rw [hval i (by omega), h0]
      · right
        push Not at hhit
        let a' := a_base + k' * D
        let d' : Fin (m + 1) → ℕ := Fin.lastCases D (fun s => D + d s)
        let col' : Fin (m + 1) → Fin r := Fin.lastCases (c a_base) col
        refine ⟨a', d', col', ?_, ?_, ?_, ?_, ?_⟩
        · intro s₁ s₂
          revert s₂
          refine Fin.lastCases ?_ (fun i₁ => ?_) s₁
          · refine Fin.lastCases ?_ (fun i₂ => ?_)
            · intro _
              rfl
            · intro heq
              exfalso
              simp only [col', Fin.lastCases_last, Fin.lastCases_castSucc] at heq
              exact hhit i₂ heq
          · refine Fin.lastCases ?_ (fun i₂ => ?_)
            · intro heq
              exfalso
              simp only [col', Fin.lastCases_last, Fin.lastCases_castSucc] at heq
              exact hhit i₁ heq.symm
            · intro heq
              simp only [col', Fin.lastCases_castSucc] at heq
              exact congrArg Fin.castSucc (hcol_inj heq)
        · intro s
          refine Fin.lastCases ?_ (fun s₀ => ?_) s
          · simp only [d', Fin.lastCases_last]
            exact Nat.mul_pos hstep hMpos
          · simp only [d', Fin.lastCases_castSucc]
            have := hd_pos s₀
            omega
        · intro s
          refine Fin.lastCases ?_ (fun s₀ => ?_) s
          · simp only [d', Fin.lastCases_last, a']
            omega
          · simp only [d', Fin.lastCases_castSucc, a', a_base]
            have := hd_le s₀
            rw [Nat.mul_add]
            omega
        · change b₀ * M + a₀ + k' * (step * M) < 2 * L * M
          have h1 : b₀ * M + a₀ + k' * (step * M) = (b₀ + k' * step) * M + a₀ := by ring
          rw [h1]
          have h2 : (b₀ + k' * step) * M + a₀ < (b₀ + k' * step + 1) * M := by nlinarith
          have h3 : (b₀ + k' * step + 1) * M ≤ 2 * L * M :=
            Nat.mul_le_mul_right M (by omega)
          omega
        · intro s t ht1 htk
          have hj_lt : k' - t < k' := by omega
          refine Fin.lastCases ?_ (fun s₀ => ?_) s
          · simp only [d', col', Fin.lastCases_last]
            have heq_idx : a' - t * D = (b₀ + (k' - t) * step) * M + a₀ := by
              refine Nat.sub_eq_of_eq_add ?_
              change b₀ * M + a₀ + k' * (step * M) =
                (b₀ + (k' - t) * step) * M + a₀ + t * (step * M)
              have hkt : (k' - t) + t = k' := Nat.sub_add_cancel htk
              calc
                b₀ * M + a₀ + k' * (step * M)
                  = b₀ * M + a₀ + ((k' - t) + t) * (step * M) := by rw [hkt]
                _ = (b₀ + (k' - t) * step) * M + a₀ + t * (step * M) := by ring
            rw [heq_idx, hblock (k' - t) hj_lt a₀ ha₀]
          · simp only [d', col', Fin.lastCases_castSucc]
            have ht_le_a0 : t * d s₀ ≤ a₀ :=
              (Nat.mul_le_mul_right (d s₀) htk).trans (hd_le s₀)
            have heq_idx : a' - t * (D + d s₀) = (b₀ + (k' - t) * step) * M + (a₀ - t * d s₀) := by
              refine Nat.sub_eq_of_eq_add ?_
              change b₀ * M + a₀ + k' * (step * M) =
                (b₀ + (k' - t) * step) * M + (a₀ - t * d s₀) + t * (step * M + d s₀)
              have hkt : (k' - t) + t = k' := Nat.sub_add_cancel htk
              have hadd_a0 : (a₀ - t * d s₀) + t * d s₀ = a₀ := Nat.sub_add_cancel ht_le_a0
              calc
                b₀ * M + a₀ + k' * (step * M)
                  = b₀ * M + ((a₀ - t * d s₀) + t * d s₀) + ((k' - t) + t) * (step * M) := by
                      rw [hadd_a0, hkt]
                _ = (b₀ + (k' - t) * step) * M + (a₀ - t * d s₀) + t * (step * M + d s₀) := by
                      ring
            rw [heq_idx, hblock (k' - t) hj_lt (a₀ - t * d s₀) (by omega)]
            exact hspoke s₀ t ht1 htk

private lemma vdw_succ (k' r : ℕ) (hk' : 2 ≤ k') (hr : 0 < r)
    (ih : ∀ R : ℕ, 0 < R → VdW k' R) : VdW (k' + 1) r := by
  obtain ⟨N, hNpos, hN⟩ := hasFan_exists k' r hk' hr ih (r + 1)
  refine ⟨N, hNpos, fun c => ?_⟩
  rcases hN c with hmono | ⟨_, _, col, hcol_inj, _⟩
  · exact hmono
  · exfalso
    have hcard := Fintype.card_le_of_injective col hcol_inj
    simp only [Fintype.card_fin] at hcard
    omega

private lemma vdw_theorem (k : ℕ) (hk : 2 ≤ k) : ∀ r : ℕ, 0 < r → VdW k r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    intro r hr
    exact vdw_two r hr
  | succ m ih =>
    intro r hr
    exact vdw_succ (2 + m) r (by omega) hr ih

private lemma vdw_bool (k : ℕ) (hk : 2 ≤ k) :
    ∃ W : ℕ, 1 ≤ W ∧ ∀ c : ℕ → Bool,
      ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (k - 1) * d ≤ W ∧
        ∀ i < k, c (a + i * d) = c a := by
  obtain ⟨W, hWpos, hW⟩ := vdw_theorem k hk 2 (by omega)
  refine ⟨W, by omega, fun c => ?_⟩
  let c' : ℕ → Fin 2 := fun t => if c (t + 1) then 1 else 0
  obtain ⟨a, d, hd, hlen, hmono⟩ := hW c'
  refine ⟨a + 1, d, by omega, hd, by omega, fun i hi => ?_⟩
  have hci := hmono i hi
  have hidx : a + 1 + i * d = a + i * d + 1 := by omega
  rw [hidx]
  simp only [c'] at hci
  cases h1 : c (a + i * d + 1) <;> cases h2 : c (a + 1) <;> simp_all

private lemma varnavides_bound (k W n : ℕ) (hk : 2 ≤ k) (hW1 : 1 ≤ W)
    (hW : ∀ c : ℕ → Bool,
      ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (k - 1) * d ≤ W ∧
        ∀ i < k, c (a + i * d) = c a)
    (hn : 4 * W ≤ n) (c : ℕ → Bool) :
    n ^ 2 ≤ 16 * W ^ 3 * monoCount k n c := by
  let BigAP : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun q : ℕ × ℕ => q.1 + (W - 1) * q.2 ≤ n
  let MonoAP : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ =>
      p.1 + (k - 1) * p.2 ≤ n ∧ ∀ i < k, c (p.1 + i * p.2) = c p.1
  have hMono_card : MonoAP.card = monoCount k n c := rfl
  let choose_a (q : ℕ × ℕ) : ℕ :=
    Classical.choose (hW (fun t => c (q.1 + (t - 1) * q.2)))
  let choose_d (q : ℕ × ℕ) : ℕ :=
    Classical.choose (Classical.choose_spec (hW (fun t => c (q.1 + (t - 1) * q.2))))
  have hchoose : ∀ q : ℕ × ℕ,
      1 ≤ choose_a q ∧ 1 ≤ choose_d q ∧ choose_a q + (k - 1) * choose_d q ≤ W ∧
        ∀ i < k, c (q.1 + ((choose_a q + i * choose_d q) - 1) * q.2) =
          c (q.1 + (choose_a q - 1) * q.2) :=
    fun q => Classical.choose_spec (Classical.choose_spec (hW (fun t => c (q.1 + (t - 1) * q.2))))
  let Φ (q : ℕ × ℕ) : ℕ × ℕ := (q.1 + (choose_a q - 1) * q.2, choose_d q * q.2)
  have hΦ_mem : ∀ q ∈ BigAP, Φ q ∈ MonoAP := by
    intro q hq
    simp only [BigAP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    obtain ⟨⟨⟨hA1, _⟩, ⟨hD1, _⟩⟩, hAD⟩ := hq
    obtain ⟨ha1, hd1, hadW, hcol⟩ := hchoose q
    simp only [MonoAP, Φ, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have ha_le : choose_a q - 1 ≤ W - 1 := by omega
    have hd_le : choose_d q ≤ W - 1 := by
      have : 1 * choose_d q ≤ (k - 1) * choose_d q := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsum_le : (choose_a q - 1) + (k - 1) * choose_d q ≤ W - 1 := by omega
    refine ⟨⟨⟨by omega, ?_⟩, ⟨Nat.mul_pos hd1 hD1, ?_⟩⟩, ?_, ?_⟩
    · calc
        q.1 + (choose_a q - 1) * q.2 ≤ q.1 + (W - 1) * q.2 :=
          Nat.add_le_add_left (Nat.mul_le_mul_right q.2 ha_le) q.1
        _ ≤ n := hAD
    · calc
        choose_d q * q.2 ≤ (W - 1) * q.2 := Nat.mul_le_mul_right q.2 hd_le
        _ ≤ q.1 + (W - 1) * q.2 := Nat.le_add_left _ _
        _ ≤ n := hAD
    · calc
        q.1 + (choose_a q - 1) * q.2 + (k - 1) * (choose_d q * q.2)
          = q.1 + ((choose_a q - 1) + (k - 1) * choose_d q) * q.2 := by ring
        _ ≤ q.1 + (W - 1) * q.2 := Nat.add_le_add_left (Nat.mul_le_mul_right q.2 hsum_le) q.1
        _ ≤ n := hAD
    · intro i hi
      have hidx : q.1 + (choose_a q - 1) * q.2 + i * (choose_d q * q.2) =
          q.1 + ((choose_a q + i * choose_d q) - 1) * q.2 := by
        have hsub : (choose_a q + i * choose_d q) - 1 = (choose_a q - 1) + i * choose_d q := by
          omega
        rw [hsub]
        ring
      rw [hidx]
      exact hcol i hi
  have hfiber_le : ∀ p ∈ MonoAP, (BigAP.filter fun q => Φ q = p).card ≤ W ^ 2 := by
    intro p _
    have hle :
        (BigAP.filter fun q => Φ q = p).card ≤ (Finset.Icc 1 W ×ˢ Finset.Icc 1 W).card := by
      refine Finset.card_le_card_of_injOn (fun q => (choose_a q, choose_d q)) ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
        obtain ⟨ha1, hd1, hadW, _⟩ := hchoose q
        have h1 : 1 * choose_d q ≤ (k - 1) * choose_d q := Nat.mul_le_mul_right _ (by omega)
        exact ⟨⟨ha1, by omega⟩, ⟨hd1, by omega⟩⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
        have ha_eq : choose_a q₁ = choose_a q₂ := congrArg Prod.fst heq
        have hd_eq : choose_d q₁ = choose_d q₂ := congrArg Prod.snd heq
        have hΦeq : Φ q₁ = Φ q₂ := hq₁.2.trans hq₂.2.symm
        have h2eq : choose_d q₁ * q₁.2 = choose_d q₂ * q₂.2 := congrArg Prod.snd hΦeq
        rw [hd_eq] at h2eq
        have hd2_pos : 0 < choose_d q₂ := (hchoose q₂).2.1
        have hq2_eq : q₁.2 = q₂.2 := Nat.eq_of_mul_eq_mul_left hd2_pos h2eq
        have h1eq : q₁.1 + (choose_a q₁ - 1) * q₁.2 = q₂.1 + (choose_a q₂ - 1) * q₂.2 :=
          congrArg Prod.fst hΦeq
        rw [ha_eq, hq2_eq] at h1eq
        have hq1_eq : q₁.1 = q₂.1 := Nat.add_right_cancel h1eq
        exact Prod.ext hq1_eq hq2_eq
    calc
      (BigAP.filter fun q => Φ q = p).card
        ≤ (Finset.Icc 1 W ×ˢ Finset.Icc 1 W).card := hle
      _ = (Finset.Icc 1 W).card * (Finset.Icc 1 W).card := Finset.card_product _ _
      _ = W * W := by simp
      _ = W ^ 2 := (sq W).symm
  have hBig_le : BigAP.card ≤ W ^ 2 * monoCount k n c := by
    rw [Finset.card_eq_sum_card_fiberwise hΦ_mem]
    calc
      ∑ p ∈ MonoAP, (BigAP.filter fun q => Φ q = p).card
        ≤ ∑ _p ∈ MonoAP, W ^ 2 := Finset.sum_le_sum hfiber_le
      _ = MonoAP.card * W ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = W ^ 2 * monoCount k n c := by rw [hMono_card, mul_comm]
  have hBig_ge : (n / 2) * (n / (2 * W)) ≤ BigAP.card := by
    have hsub : Finset.Icc 1 (n / 2) ×ˢ Finset.Icc 1 (n / (2 * W)) ⊆ BigAP := by
      intro q hq
      simp only [BigAP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
      obtain ⟨⟨hA1, hA2⟩, ⟨hD1, hD2⟩⟩ := hq
      have hD_le_n : q.2 ≤ n := hD2.trans (Nat.div_le_self n (2 * W))
      have hWD : W * q.2 ≤ n / 2 := by
        have h2WD : 2 * (W * q.2) ≤ n := by
          calc
            2 * (W * q.2) = (2 * W) * q.2 := by ring
            _ ≤ (2 * W) * (n / (2 * W)) := Nat.mul_le_mul_left (2 * W) hD2
            _ ≤ n := Nat.mul_div_le n (2 * W)
        omega
      have hW1D : (W - 1) * q.2 ≤ W * q.2 := Nat.mul_le_mul_right q.2 (by omega)
      exact ⟨⟨⟨hA1, by omega⟩, ⟨hD1, hD_le_n⟩⟩, by omega⟩
    calc
      (n / 2) * (n / (2 * W))
        = (Finset.Icc 1 (n / 2) ×ˢ Finset.Icc 1 (n / (2 * W))).card := by
            rw [Finset.card_product]
            simp
      _ ≤ BigAP.card := Finset.card_le_card hsub
  have hn1 : n ≤ 4 * (n / 2) := by omega
  have hn2 : n ≤ 4 * W * (n / (2 * W)) := by
    have hdiv := Nat.div_add_mod n (2 * W)
    have hmod : n % (2 * W) < 2 * W := Nat.mod_lt n (by omega)
    have hmul : 4 * W * (n / (2 * W)) = 2 * (2 * W * (n / (2 * W))) := by ring
    omega
  calc
    n ^ 2 = n * n := sq n
    _ ≤ (4 * (n / 2)) * (4 * W * (n / (2 * W))) := Nat.mul_le_mul hn1 hn2
    _ = 16 * W * ((n / 2) * (n / (2 * W))) := by ring
    _ ≤ 16 * W * BigAP.card := Nat.mul_le_mul_left (16 * W) hBig_ge
    _ ≤ 16 * W * (W ^ 2 * monoCount k n c) := Nat.mul_le_mul_left (16 * W) hBig_le
    _ = 16 * W ^ 3 * monoCount k n c := by ring

theorem erdos_1186.variants.van_der_waerden (k : ℕ) (hk : 2 ≤ k) : 0 < δ k := by
  obtain ⟨W, hW1, hW⟩ := vdw_bool k hk
  have hc_pos : (0 : ℝ) < 1 / (16 * (W : ℝ) ^ 3) := by positivity
  refine lt_of_lt_of_le hc_pos ?_
  unfold δ
  refine Filter.le_liminf_of_le (ratio_isCoboundedUnder_ge k) ?_
  filter_upwards [eventually_ge_atTop (4 * W)] with n hn
  obtain ⟨c, hc⟩ := exists_minMonoCount k n
  have hnat : n ^ 2 ≤ 16 * W ^ 3 * minMonoCount k n := by
    rw [← hc]
    exact varnavides_bound k W n hk hW1 hW hn c
  have hreal : (n : ℝ) ^ 2 ≤ 16 * (W : ℝ) ^ 3 * (minMonoCount k n : ℝ) := by
    exact_mod_cast hnat
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : 0 < n := by omega
    positivity
  have hWpos : (0 : ℝ) < 16 * (W : ℝ) ^ 3 := by positivity
  rw [div_le_div_iff₀ hWpos hnpos]
  linarith

end Erdos1186

