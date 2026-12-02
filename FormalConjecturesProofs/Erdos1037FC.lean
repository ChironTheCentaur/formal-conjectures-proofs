module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace SimpleGraph

def IsHomogeneous {V : Type*} (G : SimpleGraph V) (s : Set V) : Prop :=
  G.IsClique s ∨ G.IsIndepSet s

end SimpleGraph

open Filter

namespace Erdos1037

open scoped Classical

/-! ### Finite counting over edge labelings `α → Fin 10` -/

private lemma card_filter_forall_mem {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (B : Finset (Fin 10)) :
    ((Finset.univ : Finset (α → Fin 10)).filter (fun f => ∀ e ∈ S, f e ∈ B)).card *
      10 ^ S.card = B.card ^ S.card * Fintype.card (α → Fin 10) := by
  let P : α → Finset (Fin 10) := fun e => if e ∈ S then B else Finset.univ
  have hset :
      (Finset.univ : Finset (α → Fin 10)).filter (fun f => ∀ e ∈ S, f e ∈ B) =
        Fintype.piFinset P := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, P]
    constructor
    · intro hf e
      split_ifs with he
      · exact hf e he
      · exact Finset.mem_univ _
    · intro hf e he
      simpa [he] using hf e
  rw [hset, Fintype.card_piFinset]
  have hprod : (∏ e : α, (P e).card) = B.card ^ S.card * 10 ^ Sᶜ.card := by
    have hP : ∀ e : α, (P e).card = if e ∈ S then B.card else 10 := by
      intro e
      dsimp only [P]
      split_ifs <;> simp
    simp_rw [hP, Finset.prod_ite, Finset.prod_const]
    have h1 : (Finset.univ : Finset α).filter (fun e => e ∈ S) = S := by
      ext e; simp
    have h2 : (Finset.univ : Finset α).filter (fun e => e ∉ S) = Sᶜ := by
      ext e; simp
    rw [h1, h2]
  rw [hprod, Fintype.card_fun, Fintype.card_fin]
  have hcard : Sᶜ.card + S.card = Fintype.card α := by
    simp [add_comm]
  calc
    B.card ^ S.card * 10 ^ Sᶜ.card * 10 ^ S.card
        = B.card ^ S.card * (10 ^ Sᶜ.card * 10 ^ S.card) := by ring
    _ = B.card ^ S.card * 10 ^ (Sᶜ.card + S.card) := by rw [← pow_add]
    _ = B.card ^ S.card * 10 ^ Fintype.card α := by rw [hcard]

private lemma sum_fin10_ite : (∑ c : Fin 10, if c = 0 then (2 : ℕ) else 1) = 11 := by
  decide

private lemma sum_two_pow_count_zero {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    (∑ f : α → Fin 10, 2 ^ (S.filter (fun e => f e = 0)).card) * 10 ^ S.card =
      11 ^ S.card * Fintype.card (α → Fin 10) := by
  let w : α → Fin 10 → ℕ := fun e c => if e ∈ S then (if c = 0 then 2 else 1) else 1
  have hterm : ∀ f : α → Fin 10,
      2 ^ (S.filter (fun e => f e = 0)).card = ∏ e : α, w e (f e) := by
    intro f
    have h1 : (∏ e : α, w e (f e)) = ∏ e ∈ S, (if f e = 0 then (2 : ℕ) else 1) := by
      dsimp only [w]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      have hS : (Finset.univ : Finset α).filter (fun e => e ∈ S) = S := by
        ext e; simp
      rw [hS]
    rw [h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hsum : ∀ e : α, (∑ c : Fin 10, w e c) = if e ∈ S then 11 else 10 := by
    intro e
    dsimp only [w]
    split_ifs with he
    · exact sum_fin10_ite
    · simp
  simp_rw [hsum, Finset.prod_ite, Finset.prod_const]
  have h1 : (Finset.univ : Finset α).filter (fun e => e ∈ S) = S := by
    ext e; simp
  have h2 : (Finset.univ : Finset α).filter (fun e => e ∉ S) = Sᶜ := by
    ext e; simp
  rw [h1, h2, Fintype.card_fun, Fintype.card_fin]
  have hcard : Sᶜ.card + S.card = Fintype.card α := by
    simp [add_comm]
  calc
    11 ^ S.card * 10 ^ Sᶜ.card * 10 ^ S.card
        = 11 ^ S.card * (10 ^ Sᶜ.card * 10 ^ S.card) := by ring
    _ = 11 ^ S.card * 10 ^ (Sᶜ.card + S.card) := by rw [← pow_add]
    _ = 11 ^ S.card * 10 ^ Fintype.card α := by rw [hcard]

private lemma card_filter_count_zero_ge {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (t : ℕ) :
    ((Finset.univ : Finset (α → Fin 10)).filter
        (fun f => t ≤ (S.filter (fun e => f e = 0)).card)).card *
      (2 ^ t * 10 ^ S.card) ≤ 11 ^ S.card * Fintype.card (α → Fin 10) := by
  let A := (Finset.univ : Finset (α → Fin 10)).filter
    (fun f => t ≤ (S.filter (fun e => f e = 0)).card)
  have hmarkov : A.card * 2 ^ t ≤ ∑ f : α → Fin 10, 2 ^ (S.filter (fun e => f e = 0)).card := by
    calc
      A.card * 2 ^ t = ∑ _f ∈ A, 2 ^ t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ f ∈ A, 2 ^ (S.filter (fun e => f e = 0)).card := by
        refine Finset.sum_le_sum fun f hf => ?_
        have htf : t ≤ (S.filter (fun e => f e = 0)).card := (Finset.mem_filter.mp hf).2
        exact Nat.pow_le_pow_right (by omega) htf
      _ ≤ ∑ f : α → Fin 10, 2 ^ (S.filter (fun e => f e = 0)).card := by
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  calc
    A.card * (2 ^ t * 10 ^ S.card) = (A.card * 2 ^ t) * 10 ^ S.card := by ring
    _ ≤ (∑ f : α → Fin 10, 2 ^ (S.filter (fun e => f e = 0)).card) * 10 ^ S.card :=
      Nat.mul_le_mul_right _ hmarkov
    _ = 11 ^ S.card * Fintype.card (α → Fin 10) := sum_two_pow_count_zero S

/-! ### Graph model on `Fin m` via `EdgeIdx m → Fin 10` -/

private abbrev EdgeIdx (m : ℕ) := { p : Fin m × Fin m // p.1 < p.2 }

private def graphOf {m : ℕ} (f : EdgeIdx m → Fin 10) : SimpleGraph (Fin m) where
  Adj u v :=
    if h : u < v then f ⟨(u, v), h⟩ = 0
    else if h' : v < u then f ⟨(v, u), h'⟩ = 0
    else False
  symm := ⟨fun u v huv => by
    by_cases h : u < v
    · have hnv : ¬ v < u := not_lt.mpr (le_of_lt h)
      simp only [h, ↓reduceDIte] at huv
      simp only [hnv, ↓reduceDIte, h, huv]
    · by_cases h' : v < u
      · simp only [h, ↓reduceDIte, h'] at huv
        simp only [h', ↓reduceDIte, huv]
      · simp [h, h'] at huv⟩
  loopless := ⟨fun u h => by simp at h⟩

private def edgesOf {m : ℕ} (T : Finset (Fin m)) : Finset (EdgeIdx m) :=
  Finset.univ.filter (fun e => e.1.1 ∈ T ∧ e.1.2 ∈ T)

private lemma card_edgesOf {m : ℕ} (T : Finset (Fin m)) :
    (edgesOf T).card = T.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 T]
  refine Finset.card_bij (fun e _ => ({e.1.1, e.1.2} : Finset (Fin m))) ?_ ?_ ?_
  · intro e he
    simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (ne_of_lt e.2)⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact he.1
    · exact he.2
  · intro e₁ _ e₂ _ heq
    have h1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin m)) := by
      rw [← heq]; simp
    have h2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin m)) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have he1 := e₁.2
    have he2 := e₂.2
    ext <;> omega
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
    have ha : a ∈ T := hs.1 (by simp)
    have hb : b ∈ T := hs.1 (by simp)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨⟨(a, b), hlt⟩, ?_, rfl⟩
      simp [edgesOf, ha, hb]
    · refine ⟨⟨(b, a), hgt⟩, ?_, Finset.pair_comm b a⟩
      simp [edgesOf, ha, hb]

private lemma isClique_iff_edgesOf {m : ℕ} (f : EdgeIdx m → Fin 10) (T : Finset (Fin m)) :
    (graphOf f).IsClique (T : Set (Fin m)) ↔ ∀ e ∈ edgesOf T, f e = 0 := by
  constructor
  · intro hT e he
    simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hadj := hT he.1 he.2 (ne_of_lt e.2)
    simpa [graphOf, e.2] using hadj
  · intro hf u hu v hv huv
    have huT : u ∈ T := Finset.mem_coe.mp hu
    have hvT : v ∈ T := Finset.mem_coe.mp hv
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hmem : (⟨(u, v), hlt⟩ : EdgeIdx m) ∈ edgesOf T := by
        simp [edgesOf, huT, hvT]
      simpa [graphOf, hlt] using hf _ hmem
    · have hmem : (⟨(v, u), hgt⟩ : EdgeIdx m) ∈ edgesOf T := by
        simp [edgesOf, huT, hvT]
      have hnl : ¬ u < v := not_lt.mpr (le_of_lt hgt)
      simpa [graphOf, hnl, hgt] using hf _ hmem

private lemma isIndepSet_iff_edgesOf {m : ℕ} (f : EdgeIdx m → Fin 10) (T : Finset (Fin m)) :
    (graphOf f).IsIndepSet (T : Set (Fin m)) ↔ ∀ e ∈ edgesOf T, f e ≠ 0 := by
  constructor
  · intro hT e he
    simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hnadj := hT he.1 he.2 (ne_of_lt e.2)
    simpa [graphOf, e.2] using hnadj
  · intro hf u hu v hv huv
    have huT : u ∈ T := Finset.mem_coe.mp hu
    have hvT : v ∈ T := Finset.mem_coe.mp hv
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hmem : (⟨(u, v), hlt⟩ : EdgeIdx m) ∈ edgesOf T := by
        simp [edgesOf, huT, hvT]
      simpa [graphOf, hlt] using hf _ hmem
    · have hmem : (⟨(v, u), hgt⟩ : EdgeIdx m) ∈ edgesOf T := by
        simp [edgesOf, huT, hvT]
      have hnl : ¬ u < v := not_lt.mpr (le_of_lt hgt)
      simpa [graphOf, hnl, hgt] using hf _ hmem

private def incEdges {m : ℕ} (v : Fin m) : Finset (EdgeIdx m) :=
  Finset.univ.filter (fun e => e.1.1 = v ∨ e.1.2 = v)

private def pairWith {m : ℕ} (v u : Fin m) (hu : u ≠ v) : EdgeIdx m :=
  if h : u < v then ⟨(u, v), h⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt h) hu.symm⟩

private lemma pairWith_mem_incEdges {m : ℕ} (v u : Fin m) (hu : u ≠ v) :
    pairWith v u hu ∈ incEdges v := by
  unfold pairWith incEdges
  split_ifs <;> simp

private lemma pairWith_injective {m : ℕ} (v u₁ u₂ : Fin m) (hu₁ : u₁ ≠ v) (hu₂ : u₂ ≠ v)
    (heq : pairWith v u₁ hu₁ = pairWith v u₂ hu₂) : u₁ = u₂ := by
  unfold pairWith at heq
  split_ifs at heq with h1 h2 h2
  · exact congrArg (fun e => e.1.1) heq
  · exfalso
    have : u₁ = v := congrArg (fun e => e.1.1) heq
    exact hu₁ this
  · exfalso
    have : v = u₂ := congrArg (fun e => e.1.1) heq
    exact hu₂ this.symm
  · exact congrArg (fun e => e.1.2) heq

private lemma graphOf_adj_iff_pairWith {m : ℕ} (f : EdgeIdx m → Fin 10) (v u : Fin m)
    (hu : u ≠ v) : (graphOf f).Adj v u ↔ f (pairWith v u hu) = 0 := by
  unfold pairWith graphOf
  by_cases h : u < v
  · have hnv : ¬ v < u := not_lt.mpr (le_of_lt h)
    simp [h, hnv]
  · have hvu : v < u := lt_of_le_of_ne (le_of_not_gt h) hu.symm
    simp [h, hvu]

private lemma card_incEdges {m : ℕ} (v : Fin m) : (incEdges v).card = m - 1 := by
  have h1 : (Finset.univ.erase v : Finset (Fin m)).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  rw [← h1]
  symm
  refine Finset.card_bij
    (fun u hu => pairWith v u (Finset.mem_erase.mp hu).1) ?_ ?_ ?_
  · intro u hu
    exact pairWith_mem_incEdges v u (Finset.mem_erase.mp hu).1
  · intro u₁ hu₁ u₂ hu₂ heq
    exact pairWith_injective v u₁ u₂ (Finset.mem_erase.mp hu₁).1 (Finset.mem_erase.mp hu₂).1 heq
  · intro e he
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with h1 | h2
    · have hne : e.1.2 ≠ v := by rw [← h1]; exact ne_of_gt e.2
      refine ⟨e.1.2, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
      have hnl : ¬ e.1.2 < v := by rw [← h1]; exact not_lt.mpr (le_of_lt e.2)
      ext
      · simp [pairWith, hnl, h1]
      · simp [pairWith, hnl]
    · have hne : e.1.1 ≠ v := by rw [← h2]; exact ne_of_lt e.2
      refine ⟨e.1.1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
      have hlt : e.1.1 < v := by rw [← h2]; exact e.2
      ext
      · simp [pairWith, hlt]
      · simp [pairWith, hlt, h2]

private lemma ncard_neighborSet_graphOf {m : ℕ} (f : EdgeIdx m → Fin 10) (v : Fin m) :
    ((graphOf f).neighborSet v).ncard = ((incEdges v).filter (fun e => f e = 0)).card := by
  have hset : (graphOf f).neighborSet v =
      ((Finset.univ : Finset (Fin m)).filter (fun u => (graphOf f).Adj v u) : Set (Fin m)) := by
    ext u
    simp [SimpleGraph.mem_neighborSet]
  rw [hset, Set.ncard_coe_finset]
  refine Finset.card_bij
    (fun u hu => pairWith v u ((graphOf f).ne_of_adj (Finset.mem_filter.mp hu).2).symm) ?_ ?_ ?_
  · intro u hu
    have hadj : (graphOf f).Adj v u := (Finset.mem_filter.mp hu).2
    have hne : u ≠ v := ((graphOf f).ne_of_adj hadj).symm
    rw [Finset.mem_filter]
    exact ⟨pairWith_mem_incEdges v u hne, (graphOf_adj_iff_pairWith f v u hne).mp hadj⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    exact pairWith_injective v u₁ u₂ _ _ heq
  · intro e he
    rw [Finset.mem_filter] at he
    rcases he with ⟨heinc, hfe⟩
    have hinc := (Finset.mem_filter.mp heinc).2
    rcases hinc with h1 | h2
    · have hne : e.1.2 ≠ v := by rw [← h1]; exact ne_of_gt e.2
      have hnl : ¬ e.1.2 < v := by rw [← h1]; exact not_lt.mpr (le_of_lt e.2)
      have hpw : pairWith v e.1.2 hne = e := by
        ext
        · simp [pairWith, hnl, h1]
        · simp [pairWith, hnl]
      have hadj : (graphOf f).Adj v e.1.2 :=
        (graphOf_adj_iff_pairWith f v e.1.2 hne).mpr (by rw [hpw]; exact hfe)
      exact ⟨e.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hpw⟩
    · have hne : e.1.1 ≠ v := by rw [← h2]; exact ne_of_lt e.2
      have hlt : e.1.1 < v := by rw [← h2]; exact e.2
      have hpw : pairWith v e.1.1 hne = e := by
        ext
        · simp [pairWith, hlt]
        · simp [pairWith, hlt, h2]
      have hadj : (graphOf f).Adj v e.1.1 :=
        (graphOf_adj_iff_pairWith f v e.1.1 hne).mpr (by rw [hpw]; exact hfe)
      exact ⟨e.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hpw⟩

/-! ### Elementary arithmetic bounds for `m ≥ 250` -/

private lemma deg_ineq_aux (k : ℕ) (hk : 50 ≤ k) :
    5324 * (5 * k + 4) * 5 ^ k < 1000 * 6 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 5 * (5 * (k + 1) + 4) ≤ 6 * (5 * k + 4) := by omega
    calc
      5324 * (5 * (k + 1) + 4) * 5 ^ (k + 1)
          = 5324 * (5 * (5 * (k + 1) + 4)) * 5 ^ k := by ring
      _ ≤ 5324 * (6 * (5 * k + 4)) * 5 ^ k := by gcongr
      _ = 6 * (5324 * (5 * k + 4) * 5 ^ k) := by ring
      _ < 6 * (1000 * 6 ^ k) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 1000 * 6 ^ (k + 1) := by ring

private lemma deg_bound_ineq {m : ℕ} (hm : 250 ≤ m) :
    4 * m * 11 ^ (m - 1) < 2 ^ (m / 5) * 10 ^ (m - 1) := by
  set k := m / 5
  have hk : 50 ≤ k := by omega
  have hm_le : m ≤ 5 * k + 4 := by omega
  have hm1_le : m - 1 ≤ 5 * k + 3 := by omega
  set d := (5 * k + 3) - (m - 1)
  have hd : m - 1 + d = 5 * k + 3 := by omega
  have hpos : 0 < 10 ^ d * 6 ^ k := by positivity
  refine Nat.lt_of_mul_lt_mul_right (a := 10 ^ d * 6 ^ k) ?_
  have hpow_le : 11 ^ (m - 1) * 10 ^ d ≤ 11 ^ (5 * k + 3) := by
    calc
      11 ^ (m - 1) * 10 ^ d ≤ 11 ^ (m - 1) * 11 ^ d := by gcongr; omega
      _ = 11 ^ (m - 1 + d) := by rw [← pow_add]
      _ = 11 ^ (5 * k + 3) := by rw [hd]
  have hbase : 6 * 11 ^ 5 ≤ 5 * (2 * 10 ^ 5) := by norm_num
  have haux := deg_ineq_aux k hk
  calc
    4 * m * 11 ^ (m - 1) * (10 ^ d * 6 ^ k)
        = 4 * m * (11 ^ (m - 1) * 10 ^ d) * 6 ^ k := by ring
    _ ≤ 4 * (5 * k + 4) * 11 ^ (5 * k + 3) * 6 ^ k := by gcongr
    _ = 4 * (5 * k + 4) * 1331 * (6 * 11 ^ 5) ^ k := by
      have h11 : 11 ^ (5 * k + 3) * 6 ^ k = 1331 * (6 * 11 ^ 5) ^ k := by
        rw [pow_add, pow_mul, mul_pow]
        ring
      rw [mul_assoc (4 * (5 * k + 4)), h11]
      ring
    _ ≤ 4 * (5 * k + 4) * 1331 * (5 * (2 * 10 ^ 5)) ^ k := by gcongr
    _ = (5324 * (5 * k + 4) * 5 ^ k) * (2 ^ k * 10 ^ (5 * k)) := by
      rw [mul_pow, mul_pow, ← pow_mul]
      ring
    _ < (1000 * 6 ^ k) * (2 ^ k * 10 ^ (5 * k)) :=
      Nat.mul_lt_mul_of_pos_right haux (by positivity)
    _ = 2 ^ k * 10 ^ (5 * k + 3) * 6 ^ k := by
      rw [pow_add]
      ring
    _ = 2 ^ k * 10 ^ (m - 1 + d) * 6 ^ k := by rw [hd]
    _ = 2 ^ k * 10 ^ (m - 1) * (10 ^ d * 6 ^ k) := by
      rw [pow_add]
      ring

private lemma choose_le_pow (m r : ℕ) : m.choose r ≤ m ^ r := by
  have h1 : m.choose r ≤ r.factorial * m.choose r :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.descFactorial_le_pow m r)

private lemma one_le_log_of_ge_250 {m : ℕ} (hm : 250 ≤ m) :
    (1 : ℝ) ≤ Real.log (m : ℝ) := by
  have hexp : Real.exp 1 ≤ (m : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
    linarith
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp

private lemma ramsey_bound_ineq {m : ℕ} (hm : 250 ≤ m) :
    let r := Nat.floor (25 * Real.log (m : ℝ)) + 1
    4 * m.choose r * 9 ^ (r.choose 2) < 10 ^ (r.choose 2) := by
  intro r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_ge_250 hm
  have hr_gt : 25 * Real.log (m : ℝ) < (r : ℝ) := by
    dsimp only [r]
    exact_mod_cast Nat.lt_floor_add_one (25 * Real.log (m : ℝ))
  have hr_ge : 26 ≤ r := by
    have h25 : (25 : ℝ) ≤ 25 * Real.log (m : ℝ) := by linarith
    have hf : 25 ≤ Nat.floor (25 * Real.log (m : ℝ)) :=
      (Nat.le_floor_iff (by linarith)).mpr h25
    omega
  have hr_real : (26 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
  have hchoose2 : (r.choose 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
    have h2 : 2 * r.choose 2 = r * (r - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
    have h2R : (2 : ℝ) * (r.choose 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
      have hr1 : 1 ≤ r := by omega
      have hcast : ((2 * r.choose 2 : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast [Nat.cast_sub hr1] at hcast
      exact hcast
    linarith
  have hexp_neg : 2 + (r : ℝ) * Real.log (m : ℝ) - (r.choose 2 : ℝ) / 10 < 0 := by
    rw [hchoose2]
    nlinarith
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h910 : (9 / 10 : ℝ) ^ (r.choose 2) ≤ Real.exp (-((r.choose 2 : ℝ) / 10)) := by
    have h1 : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) := by
      have := Real.add_one_le_exp (-1 / 10 : ℝ)
      linarith
    calc
      (9 / 10 : ℝ) ^ (r.choose 2) ≤ (Real.exp (-1 / 10)) ^ (r.choose 2) := by
        gcongr
      _ = Real.exp ((r.choose 2 : ℝ) * (-1 / 10)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-((r.choose 2 : ℝ) / 10)) := by ring_nf
  have hmr : (m : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log (m : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hm_pos]
  have hreal_lt : 4 * (m : ℝ) ^ r * (9 / 10 : ℝ) ^ (r.choose 2) < 1 := by
    calc
      4 * (m : ℝ) ^ r * (9 / 10 : ℝ) ^ (r.choose 2)
          ≤ Real.exp 2 * Real.exp ((r : ℝ) * Real.log (m : ℝ)) *
              Real.exp (-((r.choose 2 : ℝ) / 10)) := by
        rw [hmr]
        gcongr
      _ = Real.exp (2 + (r : ℝ) * Real.log (m : ℝ) - (r.choose 2 : ℝ) / 10) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  have hpow_lt : 4 * m ^ r * 9 ^ (r.choose 2) < 10 ^ (r.choose 2) := by
    have h10pos : (0 : ℝ) < (10 : ℝ) ^ (r.choose 2) := by positivity
    have hR : (4 * (m : ℝ) ^ r * (9 : ℝ) ^ (r.choose 2)) < (10 : ℝ) ^ (r.choose 2) := by
      have hmul := mul_lt_mul_of_pos_right hreal_lt h10pos
      rw [one_mul, div_pow] at hmul
      have hcancel :
          4 * (m : ℝ) ^ r * ((9 : ℝ) ^ (r.choose 2) / (10 : ℝ) ^ (r.choose 2)) *
            (10 : ℝ) ^ (r.choose 2) = 4 * (m : ℝ) ^ r * (9 : ℝ) ^ (r.choose 2) := by
        field_simp [ne_of_gt h10pos]
      linarith
    exact_mod_cast hR
  calc
    4 * m.choose r * 9 ^ (r.choose 2) ≤ 4 * m ^ r * 9 ^ (r.choose 2) := by
      gcongr
      exact choose_le_pow m r
    _ < 10 ^ (r.choose 2) := hpow_lt

/-! ### Existence of sparse Ramsey graph on `Fin m` -/

private lemma exists_sparse_ramsey_graph {m : ℕ} (hm : 250 ≤ m) :
    ∃ G : SimpleGraph (Fin m),
      (∀ v : Fin m, (G.neighborSet v).ncard < m / 5) ∧
      (∀ s : Set (Fin m), G.IsHomogeneous s → (s.ncard : ℝ) ≤ 25 * Real.log (m : ℝ)) := by
  let Ω := EdgeIdx m → Fin 10
  let r := Nat.floor (25 * Real.log (m : ℝ)) + 1
  let badClique : Finset Ω := Finset.univ.filter fun f =>
    ∃ T ∈ (Finset.univ : Finset (Fin m)).powersetCard r, (graphOf f).IsClique (T : Set (Fin m))
  let badIndep : Finset Ω := Finset.univ.filter fun f =>
    ∃ T ∈ (Finset.univ : Finset (Fin m)).powersetCard r, (graphOf f).IsIndepSet (T : Set (Fin m))
  let badDeg : Finset Ω := Finset.univ.filter fun f =>
    ∃ v : Fin m, m / 5 ≤ ((graphOf f).neighborSet v).ncard
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [Fintype.card_fun, Fintype.card_fin]
    positivity
  have hram := ramsey_bound_ineq hm
  have hdeg := deg_bound_ineq hm
  -- Bound `badClique`
  have hcard_clique : 4 * badClique.card < Fintype.card Ω := by
    have hsub : badClique ⊆ ((Finset.univ : Finset (Fin m)).powersetCard r).biUnion fun T =>
        (Finset.univ : Finset Ω).filter (fun f => ∀ e ∈ edgesOf T, f e ∈ ({0} : Finset (Fin 10))) := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨T, hT, hcl⟩
      refine Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro e he
      rw [Finset.mem_singleton]
      exact (isClique_iff_edgesOf f T).mp hcl e he
    have hle1 : badClique.card * 10 ^ (r.choose 2) ≤ m.choose r * Fintype.card Ω := by
      calc
        badClique.card * 10 ^ (r.choose 2)
            ≤ (∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
                ((Finset.univ : Finset Ω).filter
                  (fun f => ∀ e ∈ edgesOf T, f e ∈ ({0} : Finset (Fin 10)))).card) *
                10 ^ (r.choose 2) := by
          exact Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
        _ = ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
              ((Finset.univ : Finset Ω).filter
                (fun f => ∀ e ∈ edgesOf T, f e ∈ ({0} : Finset (Fin 10)))).card *
              10 ^ (r.choose 2) := by rw [Finset.sum_mul]
        _ = ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard r, Fintype.card Ω := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTc : (edgesOf T).card = r.choose 2 := by
            rw [card_edgesOf, (Finset.mem_powersetCard.mp hT).2]
          rw [← hTc, card_filter_forall_mem]
          simp only [Finset.card_singleton, one_pow, one_mul]
          rfl
        _ = m.choose r * Fintype.card Ω := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]
    have h4c : 4 * m.choose r < 10 ^ (r.choose 2) := by
      have h9pos : 1 ≤ 9 ^ (r.choose 2) := Nat.one_le_pow _ _ (by omega)
      calc
        4 * m.choose r = 4 * m.choose r * 1 := (mul_one _).symm
        _ ≤ 4 * m.choose r * 9 ^ (r.choose 2) := Nat.mul_le_mul_left _ h9pos
        _ < 10 ^ (r.choose 2) := hram
    refine Nat.lt_of_mul_lt_mul_right (a := 10 ^ (r.choose 2)) ?_
    calc
      4 * badClique.card * 10 ^ (r.choose 2) = 4 * (badClique.card * 10 ^ (r.choose 2)) := by ring
      _ ≤ 4 * (m.choose r * Fintype.card Ω) := Nat.mul_le_mul_left 4 hle1
      _ = (4 * m.choose r) * Fintype.card Ω := by ring
      _ < 10 ^ (r.choose 2) * Fintype.card Ω := Nat.mul_lt_mul_of_pos_right h4c hΩ_pos
      _ = Fintype.card Ω * 10 ^ (r.choose 2) := by ring
  -- Bound `badIndep`
  have hcard_indep : 4 * badIndep.card < Fintype.card Ω := by
    have hsub : badIndep ⊆ ((Finset.univ : Finset (Fin m)).powersetCard r).biUnion fun T =>
        (Finset.univ : Finset Ω).filter
          (fun f => ∀ e ∈ edgesOf T, f e ∈ (Finset.univ.erase (0 : Fin 10))) := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨T, hT, hind⟩
      refine Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro e he
      rw [Finset.mem_erase]
      exact ⟨(isIndepSet_iff_edgesOf f T).mp hind e he, Finset.mem_univ _⟩
    have h9 : (Finset.univ.erase (0 : Fin 10)).card = 9 := by decide
    have hle1 : badIndep.card * 10 ^ (r.choose 2) ≤
        m.choose r * 9 ^ (r.choose 2) * Fintype.card Ω := by
      calc
        badIndep.card * 10 ^ (r.choose 2)
            ≤ (∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
                ((Finset.univ : Finset Ω).filter
                  (fun f => ∀ e ∈ edgesOf T, f e ∈ (Finset.univ.erase (0 : Fin 10)))).card) *
                10 ^ (r.choose 2) := by
          exact Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
        _ = ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
              ((Finset.univ : Finset Ω).filter
                (fun f => ∀ e ∈ edgesOf T, f e ∈ (Finset.univ.erase (0 : Fin 10)))).card *
              10 ^ (r.choose 2) := by rw [Finset.sum_mul]
        _ = ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
              9 ^ (r.choose 2) * Fintype.card Ω := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTc : (edgesOf T).card = r.choose 2 := by
            rw [card_edgesOf, (Finset.mem_powersetCard.mp hT).2]
          rw [← hTc, card_filter_forall_mem, h9, hTc]
        _ = m.choose r * (9 ^ (r.choose 2) * Fintype.card Ω) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]
        _ = m.choose r * 9 ^ (r.choose 2) * Fintype.card Ω := by ring
    refine Nat.lt_of_mul_lt_mul_right (a := 10 ^ (r.choose 2)) ?_
    calc
      4 * badIndep.card * 10 ^ (r.choose 2) = 4 * (badIndep.card * 10 ^ (r.choose 2)) := by ring
      _ ≤ 4 * (m.choose r * 9 ^ (r.choose 2) * Fintype.card Ω) := Nat.mul_le_mul_left 4 hle1
      _ = (4 * m.choose r * 9 ^ (r.choose 2)) * Fintype.card Ω := by ring
      _ < 10 ^ (r.choose 2) * Fintype.card Ω := Nat.mul_lt_mul_of_pos_right hram hΩ_pos
      _ = Fintype.card Ω * 10 ^ (r.choose 2) := by ring
  -- Bound `badDeg`
  have hcard_deg : 4 * badDeg.card < Fintype.card Ω := by
    have hsub : badDeg ⊆ (Finset.univ : Finset (Fin m)).biUnion fun v =>
        (Finset.univ : Finset Ω).filter
          (fun f => m / 5 ≤ ((incEdges v).filter (fun e => f e = 0)).card) := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨v, hv⟩
      rw [ncard_neighborSet_graphOf] at hv
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hle1 : badDeg.card * (2 ^ (m / 5) * 10 ^ (m - 1)) ≤
        m * 11 ^ (m - 1) * Fintype.card Ω := by
      calc
        badDeg.card * (2 ^ (m / 5) * 10 ^ (m - 1))
            ≤ (∑ v : Fin m,
                ((Finset.univ : Finset Ω).filter
                  (fun f => m / 5 ≤ ((incEdges v).filter (fun e => f e = 0)).card)).card) *
                (2 ^ (m / 5) * 10 ^ (m - 1)) := by
          exact Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
        _ = ∑ v : Fin m,
              ((Finset.univ : Finset Ω).filter
                (fun f => m / 5 ≤ ((incEdges v).filter (fun e => f e = 0)).card)).card *
              (2 ^ (m / 5) * 10 ^ (m - 1)) := by rw [Finset.sum_mul]
        _ ≤ ∑ v : Fin m, 11 ^ (m - 1) * Fintype.card Ω := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hvc : (incEdges v).card = m - 1 := card_incEdges v
          rw [← hvc]
          exact card_filter_count_zero_ge (incEdges v) (m / 5)
        _ = m * 11 ^ (m - 1) * Fintype.card Ω := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_assoc]
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ (m / 5) * 10 ^ (m - 1)) ?_
    calc
      4 * badDeg.card * (2 ^ (m / 5) * 10 ^ (m - 1))
          = 4 * (badDeg.card * (2 ^ (m / 5) * 10 ^ (m - 1))) := by ring
      _ ≤ 4 * (m * 11 ^ (m - 1) * Fintype.card Ω) := Nat.mul_le_mul_left 4 hle1
      _ = (4 * m * 11 ^ (m - 1)) * Fintype.card Ω := by ring
      _ < (2 ^ (m / 5) * 10 ^ (m - 1)) * Fintype.card Ω :=
        Nat.mul_lt_mul_of_pos_right hdeg hΩ_pos
      _ = Fintype.card Ω * (2 ^ (m / 5) * 10 ^ (m - 1)) := by ring
  -- Union bound gives a good labeling `f`
  have hunion : (badClique ∪ badIndep ∪ badDeg).card < (Finset.univ : Finset Ω).card := by
    have h1 : (badClique ∪ badIndep ∪ badDeg).card ≤
        badClique.card + badIndep.card + badDeg.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    rw [Finset.card_univ]
    omega
  have hne : (Finset.univ \ (badClique ∪ badIndep ∪ badDeg)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset Ω) ⊆ badClique ∪ badIndep ∪ badDeg :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  rcases hne with ⟨f, hf⟩
  have hfnot : f ∉ badClique ∪ badIndep ∪ badDeg := (Finset.mem_sdiff.mp hf).2
  have hf_nc : f ∉ badClique := fun h => hfnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hf_ni : f ∉ badIndep := fun h => hfnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hf_nd : f ∉ badDeg := fun h => hfnot (Finset.mem_union_right _ h)
  refine ⟨graphOf f, ?_, ?_⟩
  · intro v
    by_contra hge
    push Not at hge
    exact hf_nd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hge⟩⟩)
  · intro s hs
    have hlt : s.ncard < r := by
      by_contra hge
      push Not at hge
      rw [Set.ncard_eq_toFinset_card'] at hge
      rcases Finset.exists_subset_card_eq hge with ⟨T, hTs, hTcard⟩
      have hTsub : (T : Set (Fin m)) ⊆ s := by
        intro x hx
        exact (Set.mem_toFinset.mp (hTs hx))
      have hTmem : T ∈ (Finset.univ : Finset (Fin m)).powersetCard r :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩
      rcases hs with hcl | hind
      · exact hf_nc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨T, hTmem, fun u hu v hv huv => hcl (hTsub hu) (hTsub hv) huv⟩⟩)
      · exact hf_ni (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨T, hTmem, fun u hu v hv huv => hind (hTsub hu) (hTsub hv) huv⟩⟩)
    have hle_fl : s.ncard ≤ Nat.floor (25 * Real.log (m : ℝ)) := by omega
    have hlog_nn : 0 ≤ 25 * Real.log (m : ℝ) := by
      have := one_le_log_of_ge_250 hm
      linarith
    exact (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le hlog_nn)

/-! ### Graph operations: complement, equivalence relabeling, and half-graph join -/

private lemma isHomogeneous_compl_iff {V : Type*} {G : SimpleGraph V} {s : Set V} :
    Gᶜ.IsHomogeneous s ↔ G.IsHomogeneous s := by
  have h1 : Gᶜ.IsClique s ↔ G.IsIndepSet s := by
    constructor <;> intro h u hu v hv huv
    · have := h hu hv huv
      exact this.2
    · exact ⟨huv, h hu hv huv⟩
  have h2 : Gᶜ.IsIndepSet s ↔ G.IsClique s := by
    constructor <;> intro h u hu v hv huv
    · have := h hu hv huv
      simp [SimpleGraph.compl_adj, huv] at this
      exact this
    · simp [SimpleGraph.compl_adj, huv, h hu hv huv]
  simp only [SimpleGraph.IsHomogeneous, h1, h2, or_comm]

private lemma ncard_neighborSet_compl {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    (Gᶜ.neighborSet v).ncard + (G.neighborSet v).ncard = Fintype.card V - 1 := by
  have hdisj : Disjoint (Gᶜ.neighborSet v) (G.neighborSet v) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    exact hu1.2 hu2
  have hunion : Gᶜ.neighborSet v ∪ G.neighborSet v = ({v}ᶜ : Set V) := by
    ext u
    simp only [Set.mem_union, SimpleGraph.mem_neighborSet, SimpleGraph.compl_adj,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hvu, _⟩ | hadj)
      · exact hvu.symm
      · exact (G.ne_of_adj hadj).symm
    · intro huv
      by_cases hadj : G.Adj v u
      · exact Or.inr hadj
      · exact Or.inl ⟨Ne.symm huv, hadj⟩
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
  have hcompl : ({v}ᶜ : Set V) = ((Finset.univ.erase v : Finset V) : Set V) := by
    ext u; simp
  rw [hcompl, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

private lemma ncard_neighborSet_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph W) (e : V ≃ W) (v : V) :
    ((G.comap e.toEmbedding).neighborSet v).ncard = (G.neighborSet (e v)).ncard := by
  have hset : (G.comap e.toEmbedding).neighborSet v = e.symm '' (G.neighborSet (e v)) := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Equiv.coe_toEmbedding,
      Set.mem_image]
    constructor
    · intro h
      exact ⟨e u, h, e.symm_apply_apply u⟩
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
  rw [hset, Set.ncard_image_of_injective _ e.symm.injective]

private lemma isHomogeneous_comap_equiv {V W : Type*} {G : SimpleGraph W} (e : V ≃ W)
    {s : Set V} (hs : (G.comap e.toEmbedding).IsHomogeneous s) :
    G.IsHomogeneous (e '' s) := by
  rcases hs with hcl | hind
  · left
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact hcl hu hv (fun h => huv (congrArg e h))
  · right
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact hind hu hv (fun h => huv (congrArg e h))

private def halfJoin {m m' : ℕ} (H_X : SimpleGraph (Fin m)) (H_Y : SimpleGraph (Fin m')) :
    SimpleGraph (Fin m ⊕ Fin m') where
  Adj u v :=
    match u, v with
    | Sum.inl i₁, Sum.inl i₂ => H_X.Adj i₁ i₂
    | Sum.inr j₁, Sum.inr j₂ => H_Y.Adj j₁ j₂
    | Sum.inl i, Sum.inr j => j.val ≤ i.val
    | Sum.inr j, Sum.inl i => j.val ≤ i.val
  symm := ⟨fun u v huv => by
    cases u <;> cases v
    · exact H_X.symm.symm _ _ huv
    · exact huv
    · exact huv
    · exact H_Y.symm.symm _ _ huv⟩
  loopless := ⟨fun u hu => by
    cases u with
    | inl i => exact H_X.loopless.irrefl i hu
    | inr j => exact H_Y.loopless.irrefl j hu⟩

private lemma ncard_neighborSet_halfJoin_inl {m m' : ℕ} (hm : m ≤ m')
    (H_X : SimpleGraph (Fin m)) (H_Y : SimpleGraph (Fin m')) (i : Fin m) :
    ((halfJoin H_X H_Y).neighborSet (Sum.inl i)).ncard =
      (H_X.neighborSet i).ncard + (i.val + 1) := by
  have hset : (halfJoin H_X H_Y).neighborSet (Sum.inl i) =
      (Sum.inl '' H_X.neighborSet i) ∪ (Sum.inr '' {j : Fin m' | j.val ≤ i.val}) := by
    ext w
    cases w with
    | inl i' => simp [halfJoin, SimpleGraph.mem_neighborSet]
    | inr j => simp [halfJoin, SimpleGraph.mem_neighborSet]
  have hdisj : Disjoint (Sum.inl '' H_X.neighborSet i)
      (Sum.inr '' {j : Fin m' | j.val ≤ i.val}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
    cases h
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  congr 1
  have hfin : {j : Fin m' | j.val ≤ i.val} =
      ((Finset.univ.filter (fun j : Fin m' => j.val ≤ i.val) : Finset (Fin m')) : Set (Fin m')) := by
    ext j; simp
  rw [hfin, Set.ncard_coe_finset, ← Finset.card_range (i.val + 1)]
  refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    omega
  · intro j₁ _ j₂ _ heq
    exact Fin.ext heq
  · intro t ht
    rw [Finset.mem_range] at ht
    refine ⟨⟨t, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

private lemma ncard_neighborSet_halfJoin_inr {m m' : ℕ} (hm' : m' ≤ m + 1)
    (H_X : SimpleGraph (Fin m)) (H_Y : SimpleGraph (Fin m')) (j : Fin m') :
    ((halfJoin H_X H_Y).neighborSet (Sum.inr j)).ncard =
      (H_Y.neighborSet j).ncard + (m - j.val) := by
  have hset : (halfJoin H_X H_Y).neighborSet (Sum.inr j) =
      (Sum.inr '' H_Y.neighborSet j) ∪ (Sum.inl '' {i : Fin m | j.val ≤ i.val}) := by
    ext w
    cases w with
    | inl i => simp [halfJoin, SimpleGraph.mem_neighborSet]
    | inr j' => simp [halfJoin, SimpleGraph.mem_neighborSet]
  have hdisj : Disjoint (Sum.inr '' H_Y.neighborSet j)
      (Sum.inl '' {i : Fin m | j.val ≤ i.val}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
    cases h
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inr_injective,
    Set.ncard_image_of_injective _ Sum.inl_injective]
  congr 1
  have hfin : {i : Fin m | j.val ≤ i.val} =
      ((Finset.univ.filter (fun i : Fin m => j.val ≤ i.val) : Finset (Fin m)) : Set (Fin m)) := by
    ext i; simp
  rw [hfin, Set.ncard_coe_finset, ← Finset.card_range (m - j.val)]
  refine Finset.card_bij (fun i _ => i.val - j.val) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_filter] at hi₁ hi₂
    exact Fin.ext (by omega)
  · intro t ht
    rw [Finset.mem_range] at ht
    refine ⟨⟨t + j.val, by omega⟩, ?_, by dsimp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

private lemma isHomogeneous_halfJoin_inl {m m' : ℕ}
    {H_X : SimpleGraph (Fin m)} {H_Y : SimpleGraph (Fin m')}
    {s : Set (Fin m ⊕ Fin m')} (hs : (halfJoin H_X H_Y).IsHomogeneous s) :
    H_X.IsHomogeneous (Sum.inl ⁻¹' s) := by
  rcases hs with hcl | hind
  · left
    intro i₁ hi₁ i₂ hi₂ hne
    exact hcl hi₁ hi₂ (fun h => hne (Sum.inl.inj h))
  · right
    intro i₁ hi₁ i₂ hi₂ hne
    exact hind hi₁ hi₂ (fun h => hne (Sum.inl.inj h))

private lemma isHomogeneous_halfJoin_inr {m m' : ℕ}
    {H_X : SimpleGraph (Fin m)} {H_Y : SimpleGraph (Fin m')}
    {s : Set (Fin m ⊕ Fin m')} (hs : (halfJoin H_X H_Y).IsHomogeneous s) :
    H_Y.IsHomogeneous (Sum.inr ⁻¹' s) := by
  rcases hs with hcl | hind
  · left
    intro j₁ hj₁ j₂ hj₂ hne
    exact hcl hj₁ hj₂ (fun h => hne (Sum.inr.inj h))
  · right
    intro j₁ hj₁ j₂ hj₂ hne
    exact hind hj₁ hj₂ (fun h => hne (Sum.inr.inj h))

/-! ### Main theorem -/

theorem erdos_1037.variants.cambie_chan_hunter :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (∀ d : ℕ, {v : Fin n | (G.neighborSet v).ncard = d}.ncard ≤ 2) ∧
      (3 / 4 * (n : ℝ) ≤
        ((Set.range fun v : Fin n => (G.neighborSet v).ncard).ncard : ℝ)) ∧
      ∀ s : Set (Fin n), G.IsHomogeneous s → ((s.ncard : ℝ) ≤ C * Real.log (n : ℝ)) := by
  refine ⟨50, Filter.eventually_atTop.mpr ⟨600, fun n hn => ?_⟩⟩
  set m := n / 2
  set m' := n - m
  have hm250 : 250 ≤ m := by omega
  have hm'250 : 250 ≤ m' := by omega
  have hmm' : m ≤ m' := by omega
  have hm'm : m' ≤ m + 1 := by omega
  have hsum : m + m' = n := by omega
  obtain ⟨R_X, hRX_deg, hRX_hom⟩ := exists_sparse_ramsey_graph hm250
  obtain ⟨R_Y, hRY_deg, hRY_hom⟩ := exists_sparse_ramsey_graph hm'250
  -- Relabel `R_X` so degrees are nondecreasing, and `R_Yᶜ` so degrees are nonincreasing
  let σ_X : Equiv.Perm (Fin m) := Tuple.sort (fun u : Fin m => (R_X.neighborSet u).ncard)
  let σ_Y : Equiv.Perm (Fin m') := Tuple.sort (fun v : Fin m' => (R_Y.neighborSet v).ncard)
  let H_X : SimpleGraph (Fin m) := R_X.comap σ_X.toEmbedding
  let H_Y : SimpleGraph (Fin m') := R_Yᶜ.comap σ_Y.toEmbedding
  have hHX_deg : ∀ i : Fin m, (H_X.neighborSet i).ncard < m / 5 := by
    intro i
    rw [ncard_neighborSet_comap_equiv]
    exact hRX_deg (σ_X i)
  have hHX_mono : Monotone (fun i : Fin m => (H_X.neighborSet i).ncard) := by
    intro i₁ i₂ hle
    simp only [H_X, ncard_neighborSet_comap_equiv]
    exact Tuple.monotone_sort (fun u : Fin m => (R_X.neighborSet u).ncard) hle
  have hHX_hom : ∀ s : Set (Fin m), H_X.IsHomogeneous s →
      (s.ncard : ℝ) ≤ 25 * Real.log (m : ℝ) := by
    intro s hs
    have h1 := hRX_hom (σ_X '' s) (isHomogeneous_comap_equiv σ_X hs)
    rwa [Set.ncard_image_of_injective _ σ_X.injective] at h1
  have hHY_deg_eq : ∀ j : Fin m',
      (H_Y.neighborSet j).ncard + (R_Y.neighborSet (σ_Y j)).ncard = m' - 1 := by
    intro j
    rw [ncard_neighborSet_comap_equiv]
    simpa [Fintype.card_fin] using ncard_neighborSet_compl R_Y (σ_Y j)
  have hHY_anti : Antitone (fun j : Fin m' => (H_Y.neighborSet j).ncard) := by
    intro j₁ j₂ hle
    dsimp only
    have hmono : (R_Y.neighborSet (σ_Y j₁)).ncard ≤ (R_Y.neighborSet (σ_Y j₂)).ncard :=
      Tuple.monotone_sort (fun v : Fin m' => (R_Y.neighborSet v).ncard) hle
    have heq1 := hHY_deg_eq j₁
    have heq2 := hHY_deg_eq j₂
    omega
  have hHY_deg_ge : ∀ j : Fin m', m' - m' / 5 ≤ (H_Y.neighborSet j).ncard := by
    intro j
    have heq := hHY_deg_eq j
    have hlt := hRY_deg (σ_Y j)
    omega
  have hHY_hom : ∀ s : Set (Fin m'), H_Y.IsHomogeneous s →
      (s.ncard : ℝ) ≤ 25 * Real.log (m' : ℝ) := by
    intro s hs
    have h1 : R_Yᶜ.IsHomogeneous (σ_Y '' s) := isHomogeneous_comap_equiv σ_Y hs
    have h2 : R_Y.IsHomogeneous (σ_Y '' s) := isHomogeneous_compl_iff.mp h1
    have h3 := hRY_hom (σ_Y '' s) h2
    rwa [Set.ncard_image_of_injective _ σ_Y.injective] at h3
  -- Combine via half-graph join and transport to `Fin n`
  let G_sum : SimpleGraph (Fin m ⊕ Fin m') := halfJoin H_X H_Y
  let e : Fin n ≃ Fin m ⊕ Fin m' := (finCongr hsum.symm).trans finSumFinEquiv.symm
  let G : SimpleGraph (Fin n) := G_sum.comap e.toEmbedding
  have hdeg_e : ∀ v : Fin n, (G.neighborSet v).ncard = (G_sum.neighborSet (e v)).ncard :=
    fun v => ncard_neighborSet_comap_equiv G_sum e v
  have hdeg_inl_strict : StrictMono (fun i : Fin m => (G_sum.neighborSet (Sum.inl i)).ncard) := by
    intro i₁ i₂ hlt
    dsimp only [G_sum]
    rw [ncard_neighborSet_halfJoin_inl hmm', ncard_neighborSet_halfJoin_inl hmm']
    have hm_le : (H_X.neighborSet i₁).ncard ≤ (H_X.neighborSet i₂).ncard := hHX_mono (le_of_lt hlt)
    have : i₁.val < i₂.val := hlt
    omega
  have hdeg_inr_strict : StrictAnti (fun j : Fin m' => (G_sum.neighborSet (Sum.inr j)).ncard) := by
    intro j₁ j₂ hlt
    dsimp only [G_sum]
    rw [ncard_neighborSet_halfJoin_inr hm'm, ncard_neighborSet_halfJoin_inr hm'm]
    have ha_le : (H_Y.neighborSet j₂).ncard ≤ (H_Y.neighborSet j₁).ncard := hHY_anti (le_of_lt hlt)
    have : j₁.val < j₂.val := hlt
    omega
  refine ⟨G, ?_, ?_, ?_⟩
  · -- Condition 1: every degree occurs at most twice
    intro d
    have hpre : {v : Fin n | (G.neighborSet v).ncard = d} =
        e.symm '' {w : Fin m ⊕ Fin m' | (G_sum.neighborSet w).ncard = d} := by
      ext v
      simp only [Set.mem_ofPred_eq, hdeg_e, Set.mem_image]
      constructor
      · intro hv
        exact ⟨e v, hv, e.symm_apply_apply v⟩
      · rintro ⟨w, hw, rfl⟩
        simpa using hw
    rw [hpre, Set.ncard_image_of_injective _ e.symm.injective]
    have hsplit : {w : Fin m ⊕ Fin m' | (G_sum.neighborSet w).ncard = d} =
        (Sum.inl '' {i : Fin m | (G_sum.neighborSet (Sum.inl i)).ncard = d}) ∪
        (Sum.inr '' {j : Fin m' | (G_sum.neighborSet (Sum.inr j)).ncard = d}) := by
      ext w
      cases w with
      | inl i => simp
      | inr j => simp
    rw [hsplit]
    have hle_inl : ((Sum.inl : Fin m → Fin m ⊕ Fin m') ''
        {i : Fin m | (G_sum.neighborSet (Sum.inl i)).ncard = d}).ncard ≤ 1 := by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_eq_toFinset_card', Finset.card_le_one]
      intro i₁ hi₁ i₂ hi₂
      exact hdeg_inl_strict.injective ((Set.mem_toFinset.mp hi₁).trans (Set.mem_toFinset.mp hi₂).symm)
    have hle_inr : ((Sum.inr : Fin m' → Fin m ⊕ Fin m') ''
        {j : Fin m' | (G_sum.neighborSet (Sum.inr j)).ncard = d}).ncard ≤ 1 := by
      rw [Set.ncard_image_of_injective _ Sum.inr_injective,
        Set.ncard_eq_toFinset_card', Finset.card_le_one]
      intro j₁ hj₁ j₂ hj₂
      exact hdeg_inr_strict.injective ((Set.mem_toFinset.mp hj₁).trans (Set.mem_toFinset.mp hj₂).symm)
    exact (Set.ncard_union_le _ _).trans (by omega)
  · -- Condition 2: at least `3 / 4 * n` distinct degrees
    have hrange : (Set.range fun v : Fin n => (G.neighborSet v).ncard) =
        Set.range (fun w : Fin m ⊕ Fin m' => (G_sum.neighborSet w).ncard) := by
      ext d
      simp only [Set.mem_range, hdeg_e]
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨e v, rfl⟩
      · rintro ⟨w, rfl⟩; exact ⟨e.symm w, by simp⟩
    rw [hrange]
    let D_Y : Set ℕ := Set.range (fun j : Fin m' => (G_sum.neighborSet (Sum.inr j)).ncard)
    let S_low : Set (Fin m) := {i : Fin m | i.val < 11 * m / 20}
    let D_X : Set ℕ := (fun i : Fin m => (G_sum.neighborSet (Sum.inl i)).ncard) '' S_low
    have hsub : D_X ∪ D_Y ⊆ Set.range (fun w : Fin m ⊕ Fin m' => (G_sum.neighborSet w).ncard) := by
      rintro d (⟨i, _, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
    have hdisj : Disjoint D_X D_Y := by
      rw [Set.disjoint_left]
      rintro d ⟨i, hi, rfl⟩ ⟨j, hj⟩
      dsimp only [G_sum] at hj
      rw [ncard_neighborSet_halfJoin_inl hmm'] at hj
      rw [ncard_neighborSet_halfJoin_inr hm'm] at hj
      have h1 : (H_X.neighborSet i).ncard < m / 5 := hHX_deg i
      have h2 : m' - m' / 5 ≤ (H_Y.neighborSet j).ncard := hHY_deg_ge j
      have h3 : i.val < 11 * m / 20 := hi
      omega
    have hcard_Y : D_Y.ncard = m' := by
      dsimp only [D_Y]
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hdeg_inr_strict.injective,
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcard_X : D_X.ncard = 11 * m / 20 := by
      dsimp only [D_X, S_low]
      rw [Set.ncard_image_of_injective _ hdeg_inl_strict.injective]
      have hfin : {i : Fin m | i.val < 11 * m / 20} =
          ((Finset.univ.filter (fun i : Fin m => i.val < 11 * m / 20) : Finset (Fin m)) :
            Set (Fin m)) := by
        ext i; simp
      rw [hfin, Set.ncard_coe_finset]
      calc
        (Finset.univ.filter (fun i : Fin m => i.val < 11 * m / 20)).card
            = (Finset.range (11 * m / 20)).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact Finset.mem_range.mpr hi.2
          · intro i₁ _ i₂ _ heq
            exact Fin.ext heq
          · intro t ht
            rw [Finset.mem_range] at ht
            refine ⟨⟨t, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ht
        _ = 11 * m / 20 := Finset.card_range _
    have hcard_ge : 11 * m / 20 + m' ≤
        (Set.range fun w : Fin m ⊕ Fin m' => (G_sum.neighborSet w).ncard).ncard := by
      calc
        11 * m / 20 + m' = D_X.ncard + D_Y.ncard := by rw [hcard_X, hcard_Y]
        _ = (D_X ∪ D_Y).ncard := (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).symm
        _ ≤ (Set.range fun w : Fin m ⊕ Fin m' => (G_sum.neighborSet w).ncard).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
    have hnat : 3 * n ≤ 4 * (11 * m / 20 + m') := by omega
    have hnat' : 3 * n ≤ 4 * (Set.range fun w : Fin m ⊕ Fin m' =>
        (G_sum.neighborSet w).ncard).ncard := le_trans hnat (Nat.mul_le_mul_left 4 hcard_ge)
    have hreal : (3 : ℝ) * (n : ℝ) ≤ 4 * ((Set.range fun w : Fin m ⊕ Fin m' =>
        (G_sum.neighborSet w).ncard).ncard : ℝ) := by exact_mod_cast hnat'
    linarith
  · -- Condition 3: every homogeneous set has size at most `50 * log n`
    intro s hs
    let s' : Set (Fin m ⊕ Fin m') := e '' s
    have hs' : G_sum.IsHomogeneous s' := isHomogeneous_comap_equiv e hs
    have hcard_s : s.ncard = s'.ncard :=
      (Set.ncard_image_of_injective s e.injective).symm
    rw [hcard_s]
    have hsplit : s' = (Sum.inl '' (Sum.inl ⁻¹' s')) ∪ (Sum.inr '' (Sum.inr ⁻¹' s')) := by
      ext w
      cases w with
      | inl i => simp
      | inr j => simp
    have hcard_le : s'.ncard ≤ (Sum.inl ⁻¹' s').ncard + (Sum.inr ⁻¹' s').ncard := by
      calc
        s'.ncard = ((Sum.inl '' (Sum.inl ⁻¹' s')) ∪ (Sum.inr '' (Sum.inr ⁻¹' s'))).ncard :=
          congrArg Set.ncard hsplit
        _ ≤ (Sum.inl '' (Sum.inl ⁻¹' s')).ncard + (Sum.inr '' (Sum.inr ⁻¹' s')).ncard :=
          Set.ncard_union_le _ _
        _ = (Sum.inl ⁻¹' s').ncard + (Sum.inr ⁻¹' s').ncard := by
          rw [Set.ncard_image_of_injective _ Sum.inl_injective,
            Set.ncard_image_of_injective _ Sum.inr_injective]
    have hX := hHX_hom (Sum.inl ⁻¹' s') (isHomogeneous_halfJoin_inl hs')
    have hY := hHY_hom (Sum.inr ⁻¹' s') (isHomogeneous_halfJoin_inr hs')
    have hlog_m : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m ≤ n))
    have hlog_m' : Real.log (m' : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m' ≤ n))
    have hcard_leR : (s'.ncard : ℝ) ≤ ((Sum.inl ⁻¹' s').ncard : ℝ) + ((Sum.inr ⁻¹' s').ncard : ℝ) := by
      exact_mod_cast hcard_le
    linarith

end Erdos1037
