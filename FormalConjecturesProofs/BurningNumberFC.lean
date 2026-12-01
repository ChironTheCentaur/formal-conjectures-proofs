module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace BurningNumberConjecture

variable {V : Type*}

def IsBurningSequence (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) : Prop :=
  ∀ v, ∃ i, G.Reachable (x i) v ∧ G.dist (x i) v + (i : ℕ) < k

noncomputable def burningNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ x : Fin k → V, IsBurningSequence G x}

private lemma pathGraph_walk_length_ge {n : ℕ} {u v : Fin n}
    (w : (SimpleGraph.pathGraph n).Walk u v) :
    Int.natAbs ((u.val : ℤ) - v.val) ≤ w.length := by
  induction w with
  | nil => simp
  | cons hadj _ ih =>
    rw [SimpleGraph.pathGraph_adj] at hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma pathGraph_exists_walk_of_le (n : ℕ) :
    ∀ (d : ℕ) (u v : Fin n), u.val + d = v.val →
      ∃ w : (SimpleGraph.pathGraph n).Walk u v, w.length = d
  | 0, u, v, h => by
    have huv : u = v := Fin.ext (by omega)
    subst huv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | d + 1, u, v, h => by
    let u' : Fin n := ⟨u.val + 1, by omega⟩
    have hadj : (SimpleGraph.pathGraph n).Adj u u' :=
      SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    obtain ⟨w, hw⟩ := pathGraph_exists_walk_of_le n d u' v (by dsimp [u']; omega)
    exact ⟨SimpleGraph.Walk.cons hadj w, by simp [hw]⟩

private lemma pathGraph_dist (n : ℕ) (u v : Fin n) :
    (SimpleGraph.pathGraph n).dist u v = Int.natAbs ((u.val : ℤ) - v.val) := by
  apply le_antisymm
  · by_cases h : u.val ≤ v.val
    · obtain ⟨w, hw⟩ := pathGraph_exists_walk_of_le n (v.val - u.val) u v (by omega)
      calc (SimpleGraph.pathGraph n).dist u v
          ≤ w.length := SimpleGraph.dist_le w
        _ = v.val - u.val := hw
        _ = Int.natAbs ((u.val : ℤ) - v.val) := by omega
    · obtain ⟨w, hw⟩ := pathGraph_exists_walk_of_le n (u.val - v.val) v u (by omega)
      calc (SimpleGraph.pathGraph n).dist u v
          = (SimpleGraph.pathGraph n).dist v u := SimpleGraph.dist_comm
        _ ≤ w.length := SimpleGraph.dist_le w
        _ = u.val - v.val := hw
        _ = Int.natAbs ((u.val : ℤ) - v.val) := by omega
  · obtain ⟨w, hw⟩ := (SimpleGraph.preconnected_pathGraph n u v).exists_walk_length_eq_dist
    rw [← hw]
    exact pathGraph_walk_length_ge w

private lemma sum_odd_rev (k : ℕ) :
    ∑ i : Fin k, (2 * (k - 1 - i.val) + 1) = k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have hcongr : ∑ i : Fin k, (2 * (k + 1 - 1 - i.succ.val) + 1) =
        ∑ i : Fin k, (2 * (k - 1 - i.val) + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ]
      omega
    rw [hcongr, ih]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
    ring

private lemma exists_burning_sequence_pathGraph (n : ℕ) (hn : 1 ≤ n) :
    ∃ x : Fin ⌈Real.sqrt n⌉₊ → Fin n, IsBurningSequence (SimpleGraph.pathGraph n) x := by
  set k : ℕ := ⌈Real.sqrt n⌉₊
  have hnk : n ≤ k ^ 2 := by
    have h1 : Real.sqrt (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ (k : ℝ) ^ 2 := by
      calc (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
        _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    exact_mod_cast h2
  have hk_pos : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0] at hnk
    omega
  let c : Fin k → ℕ := fun i => k ^ 2 - (k - i.val) ^ 2 + (k - 1 - i.val)
  let x : Fin k → Fin n := fun i => ⟨min (c i) (n - 1), by omega⟩
  refine ⟨x, fun v => ?_⟩
  let m : ℕ := Nat.sqrt (k ^ 2 - 1 - v.val)
  have hm_sq : m * m ≤ k ^ 2 - 1 - v.val := Nat.sqrt_le _
  have hm_lt_sq : k ^ 2 - 1 - v.val < (m + 1) * (m + 1) := Nat.lt_succ_sqrt _
  have hv_lt : v.val < k ^ 2 := lt_of_lt_of_le v.isLt hnk
  have hm_lt : m < k := by
    by_contra h
    have hkm : k * k ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    have hksq : k ^ 2 = k * k := sq k
    omega
  let i : Fin k := ⟨k - 1 - m, by omega⟩
  refine ⟨i, SimpleGraph.preconnected_pathGraph n (x i) v, ?_⟩
  rw [pathGraph_dist]
  have hm1_sq_le : (m + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hm1_eq : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
  have hm1_mul : (m + 1) * (m + 1) = (m + 1) ^ 2 := (sq (m + 1)).symm
  have hci : c i = k ^ 2 - (m + 1) ^ 2 + m := by
    dsimp [c, i]
    have hki : k - (k - 1 - m) = m + 1 := by omega
    have hki1 : k - 1 - (k - 1 - m) = m := by omega
    rw [hki, hki1]
  have hxi : (x i).val = min (c i) (n - 1) := rfl
  have hv_le : v.val ≤ n - 1 := by omega
  have hi_val : i.val = k - 1 - m := rfl
  omega

theorem burning_number_conjecture.variants.path (n : ℕ) (hn : 1 ≤ n) :
    burningNumber (SimpleGraph.pathGraph n) = ⌈Real.sqrt n⌉₊ := by
  apply le_antisymm
  · exact Nat.sInf_le (exists_burning_sequence_pathGraph n hn)
  · refine le_csInf ⟨⌈Real.sqrt n⌉₊, exists_burning_sequence_pathGraph n hn⟩ ?_
    rintro k ⟨x, hx⟩
    rw [Nat.ceil_le, Real.sqrt_le_iff]
    refine ⟨Nat.cast_nonneg k, ?_⟩
    suffices hnk : n ≤ k ^ 2 by exact_mod_cast hnk
    let B : Fin k → Finset (Fin n) := fun i =>
      Finset.univ.filter (fun v : Fin n =>
        Int.natAbs (((x i).val : ℤ) - v.val) ≤ k - 1 - i.val)
    have hcover : (Finset.univ : Finset (Fin n)) ⊆ Finset.univ.biUnion B := by
      intro v _
      obtain ⟨i, _, hdist⟩ := hx v
      rw [pathGraph_dist] at hdist
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hcard_B : ∀ i : Fin k, (B i).card ≤ 2 * (k - 1 - i.val) + 1 := by
      intro i
      let r : ℕ := k - 1 - i.val
      let f : Fin n → ℕ := fun v => v.val + r - (x i).val
      have hmaps : Set.MapsTo f (B i : Set (Fin n)) (Finset.range (2 * r + 1) : Set ℕ) := by
        intro v hv
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Finset.mem_coe, Finset.mem_range, f, r]
        omega
      have hinj : Set.InjOn f (B i : Set (Fin n)) := by
        intro v₁ hv₁ v₂ hv₂ hfeq
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        dsimp [f, r] at hfeq
        exact Fin.ext (by omega)
      calc (B i).card
          ≤ (Finset.range (2 * r + 1)).card := Finset.card_le_card_of_injOn f hmaps hinj
        _ = 2 * r + 1 := Finset.card_range _
    calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
      _ ≤ (Finset.univ.biUnion B).card := Finset.card_le_card hcover
      _ ≤ ∑ i : Fin k, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin k, (2 * (k - 1 - i.val) + 1) := Finset.sum_le_sum fun i _ => hcard_B i
      _ = k ^ 2 := sum_odd_rev k

end BurningNumberConjecture

