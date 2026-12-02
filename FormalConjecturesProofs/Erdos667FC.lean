module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic

@[expose] public section

open SimpleGraph Filter

namespace Erdos667

def LocallyDense (p q : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s : Finset (Fin n), s.card = p → q ≤ (G.induce s).edgeSet.ncard

open Classical in
noncomputable def H (p q n : ℕ) : ℕ :=
  Nat.findGreatest
    (fun m => ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree m) n

noncomputable def c (p q : ℕ) : ℝ :=
  liminf (fun n : ℕ => Real.log (H p q n) / Real.log n) atTop

/-! ### Equivalence between `LocallyDense p 1 G` and `Gᶜ.CliqueFree p` -/

private lemma locallyDense_one_iff_compl_cliqueFree {p n : ℕ} (G : SimpleGraph (Fin n)) :
    LocallyDense p 1 G ↔ Gᶜ.CliqueFree p := by
  constructor
  · intro hld s hs
    have hcard : 1 ≤ (G.induce (s : Set (Fin n))).edgeSet.ncard := hld s hs.2
    have hpos : 0 < (G.induce (s : Set (Fin n))).edgeSet.ncard := by omega
    obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    refine Sym2.ind (fun u v huv => ?_) e he
    have hadj : G.Adj u.1 v.1 := huv
    have hne : u.1 ≠ v.1 := G.ne_of_adj hadj
    have hcadj : Gᶜ.Adj u.1 v.1 := hs.1 u.2 v.2 hne
    exact hcadj.2 hadj
  · intro hcf s hs
    have hne : (G.induce (s : Set (Fin n))).edgeSet.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      refine hcf s ⟨?_, hs⟩
      intro x hx y hy hxy
      refine ⟨hxy, fun hadj => ?_⟩
      have hmem : s((⟨x, hx⟩ : (s : Set (Fin n))), ⟨y, hy⟩) ∈
          (G.induce (s : Set (Fin n))).edgeSet := hadj
      rw [hempty] at hmem
      exact hmem
    have hpos : 0 < (G.induce (s : Set (Fin n))).edgeSet.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr hne
    omega

/-! ### Basic properties of `H` and `liminf` -/

private lemma H_spec_zero (p q n : ℕ) :
    ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree 0 := by
  intro G _ hcf
  exact hcf ∅ ⟨by simp, Finset.card_empty⟩

open Classical in
private lemma H_spec (p q n : ℕ) :
    ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree (H p q n) := by
  unfold H
  exact Nat.findGreatest_spec
    (P := fun m => ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree m)
    (Nat.zero_le n) (H_spec_zero p q n)

open Classical in
private lemma H_le (p q n : ℕ) : H p q n ≤ n := by
  unfold H
  exact Nat.findGreatest_le n

private lemma log_H_div_log_nonneg (p q n : ℕ) :
    0 ≤ Real.log (H p q n) / Real.log n := by
  rcases le_or_gt n 1 with hn | hn
  · interval_cases n <;> simp
  · have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hlogH : 0 ≤ Real.log (H p q n : ℝ) := by
      rcases Nat.eq_zero_or_pos (H p q n) with h0 | hpos
      · simp [h0]
      · exact Real.log_nonneg (by exact_mod_cast hpos)
    exact div_nonneg hlogH hlogn.le

private lemma log_H_div_log_le_one (p q n : ℕ) :
    Real.log (H p q n) / Real.log n ≤ 1 := by
  rcases le_or_gt n 1 with hn | hn
  · interval_cases n <;> simp
  · have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    rw [div_le_one hlogn]
    rcases Nat.eq_zero_or_pos (H p q n) with h0 | hpos
    · simp [h0, hlogn.le]
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast H_le p q n)

private lemma isBoundedUnder_ge_of_eventually_ge {f : ℕ → ℝ} {m : ℝ}
    (h : ∀ᶠ n in atTop, m ≤ f n) :
    atTop.IsBoundedUnder (fun x1 x2 => x2 ≤ x1) f :=
  ⟨m, h⟩

private lemma isCoboundedUnder_ge_of_eventually_le {f : ℕ → ℝ} {M : ℝ}
    (h : ∀ᶠ n in atTop, f n ≤ M) :
    atTop.IsCoboundedUnder (fun x1 x2 => x2 ≤ x1) f :=
  ⟨M, fun a ha => by
    have ha' : ∀ᶠ n in atTop, a ≤ f n := Filter.eventually_map.mp ha
    obtain ⟨n, hn1, hn2⟩ := (ha'.and h).exists
    exact le_trans hn1 hn2⟩

private lemma tendsto_log_natCast_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_sqrt_log_natCast_atTop :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp tendsto_log_natCast_atTop) ((max B 0) ^ 2)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (max B 0) ^ 2 ≤ Real.log (n : ℝ) := hN n hn
  have h2 : max B 0 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [← Real.sqrt_sq (le_max_right B 0)]
    exact Real.sqrt_le_sqrt h1
  exact le_trans (le_max_left B 0) h2

private lemma log_le_four_mul_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hy : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hx] at h1
  linarith

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h1
  linarith

private lemma card_filter_split {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  trans ∑ _x ∈ s, (1 : ℕ)
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : p x <;> simp [hx]
  · simp

/-! ### Part 1: Erdős–Szekeres and lower bound `1 / (p - 1) ≤ c p 1` -/

private lemma erdos_szekeres {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ k m q : ℕ, m + q = k → 1 ≤ m → 1 ≤ q → ∀ S : Finset V,
      Nat.choose (m + q - 2) (q - 1) ≤ S.card →
      (∃ A ⊆ S, G.IsNClique m A) ∨ (∃ B ⊆ S, Gᶜ.IsNClique q B) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m q hmq hm hq S hS
    by_cases hm1 : m = 1
    · subst hm1
      have hpos : 0 < S.card := by
        have h1 : Nat.choose (1 + q - 2) (q - 1) = 1 := by
          have : 1 + q - 2 = q - 1 := by omega
          rw [this, Nat.choose_self]
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      left
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_, Finset.card_singleton v⟩
      intro x hx y hy hxy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · by_cases hq1 : q = 1
      · subst hq1
        have hpos : 0 < S.card := by
          have h1 : Nat.choose (m + 1 - 2) (1 - 1) = 1 := by simp
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        right
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_, Finset.card_singleton v⟩
        intro x hx y hy hxy
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      · classical
        have hchoose_pos : 0 < Nat.choose (m + q - 2) (q - 1) :=
          Nat.choose_pos (by omega)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le hchoose_pos hS)
        let S' := S.erase v
        let N₁ := S'.filter (fun u => G.Adj v u)
        let N₂ := S'.filter (fun u => ¬ G.Adj v u)
        have hcard_split : N₁.card + N₂.card + 1 = S.card := by
          have h1 : N₁.card + N₂.card = S'.card :=
            card_filter_split S' (fun u => G.Adj v u)
          have h2 : S'.card + 1 = S.card := Finset.card_erase_add_one hv
          omega
        have hpascal : Nat.choose (m + q - 2) (q - 1) =
            Nat.choose (m + q - 3) (q - 2) + Nat.choose (m + q - 3) (q - 1) := by
          have h1 : m + q - 2 = (m + q - 3) + 1 := by omega
          have h2 : q - 1 = (q - 2) + 1 := by omega
          rw [h1, h2, Nat.choose_succ_succ]
        have hbranch :
            Nat.choose ((m - 1) + q - 2) (q - 1) ≤ N₁.card ∨
            Nat.choose (m + (q - 1) - 2) (q - 1 - 1) ≤ N₂.card := by
          have ha : (m - 1) + q - 2 = m + q - 3 := by omega
          have hb : m + (q - 1) - 2 = m + q - 3 := by omega
          have hc : q - 1 - 1 = q - 2 := by omega
          rw [ha, hb, hc]
          omega
        rcases hbranch with hN₁ | hN₂
        · rcases ih (m - 1 + q) (by omega) (m - 1) q rfl (by omega) hq N₁ hN₁ with
            ⟨A, hAsub, hAclique⟩ | ⟨B, hBsub, hBclique⟩
          · left
            have hvA : v ∉ A := fun hvA =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (hAsub hvA)).1).1 rfl
            refine ⟨insert v A, ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxA
              · exact hv
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hAsub hxA)).1
            · intro x hx y hy hxy
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
              · exact absurd rfl hxy
              · exact (Finset.mem_filter.mp (hAsub hyA)).2
              · exact (G.adj_comm _ _).mp (Finset.mem_filter.mp (hAsub hxA)).2
              · exact hAclique.1 hxA hyA hxy
            · rw [Finset.card_insert_of_notMem hvA, hAclique.2]
              omega
          · right
            refine ⟨B, fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hBsub hx)).1,
              hBclique⟩
        · rcases ih (m + (q - 1)) (by omega) m (q - 1) rfl hm (by omega) N₂ hN₂ with
            ⟨A, hAsub, hAclique⟩ | ⟨B, hBsub, hBclique⟩
          · left
            refine ⟨A, fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hAsub hx)).1,
              hAclique⟩
          · right
            have hvB : v ∉ B := fun hvB =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (hBsub hvB)).1).1 rfl
            refine ⟨insert v B, ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxB
              · exact hv
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hBsub hxB)).1
            · intro x hx y hy hxy
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hxB <;> rcases hy with rfl | hyB
              · exact absurd rfl hxy
              · exact ⟨hxy, (Finset.mem_filter.mp (hBsub hyB)).2⟩
              · exact ⟨hxy, fun hadj => (Finset.mem_filter.mp (hBsub hxB)).2 ((G.adj_comm _ _).mp hadj)⟩
              · exact hBclique.1 hxB hyB hxy
            · rw [Finset.card_insert_of_notMem hvB, hBclique.2]
              omega

open Classical in
private lemma le_H_of_choose_le {p m n : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hchoose : Nat.choose (m + p - 2) (p - 1) ≤ n) :
    m ≤ H p 1 n := by
  unfold H
  refine Nat.le_findGreatest hmn ?_
  intro G hld hcf
  have hcompl : Gᶜ.CliqueFree p := (locallyDense_one_iff_compl_cliqueFree G).mp hld
  have huniv : Nat.choose (m + p - 2) (p - 1) ≤ (Finset.univ : Finset (Fin n)).card := by
    simpa using hchoose
  rcases erdos_szekeres G (m + p) m p rfl hm hp Finset.univ huniv with
    ⟨A, -, hA⟩ | ⟨B, -, hB⟩
  · exact hcf A hA
  · exact hcompl B hB

private lemma lower_bound_ramsey (p : ℕ) (hp : 3 ≤ p) :
    1 / ((p : ℝ) - 1) ≤ c p 1 := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  let g : ℕ → ℝ := fun n => Real.log (1 / 2 : ℝ) / Real.log (n : ℝ) + 1 / ((p : ℝ) - 1)
  have hg_tendsto : Tendsto g atTop (nhds (1 / ((p : ℝ) - 1))) := by
    have h0 : Tendsto (fun n : ℕ => Real.log (1 / 2 : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
    simpa [g] using h0.add tendsto_const_nhds
  have hg_le : ∀ᶠ n in atTop, g n ≤ Real.log (H p 1 n) / Real.log (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max ((2 * p) ^ (p - 1)) 2)] with n hn
    have hn_pow : (2 * p) ^ (p - 1) ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    let x : ℝ := (n : ℝ) ^ (1 / ((p : ℝ) - 1))
    have hx_nonneg : 0 ≤ x := Real.rpow_nonneg hn_pos.le _
    have hxp : x ^ (p - 1) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hcast, one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
    have h2p_le_x : (2 * p : ℝ) ≤ x := by
      have hpow_le : (2 * p : ℝ) ^ (p - 1) ≤ x ^ (p - 1) := by
        rw [hxp]
        exact_mod_cast hn_pow
      exact le_of_pow_le_pow_left₀ (by omega : p - 1 ≠ 0) hx_nonneg hpow_le
    let t : ℕ := Nat.floor x
    have ht_le_x : (t : ℝ) ≤ x := Nat.floor_le hx_nonneg
    have h2p_le_t : 2 * p ≤ t := by
      have h1 : ((2 * p : ℕ) : ℝ) ≤ x := by simpa using h2p_le_x
      exact Nat.le_floor h1
    have ht_pow_le : t ^ (p - 1) ≤ n := by
      have h1 : (t : ℝ) ^ (p - 1) ≤ (n : ℝ) := by
        calc
          (t : ℝ) ^ (p - 1) ≤ x ^ (p - 1) := pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le_x _
          _ = (n : ℝ) := hxp
      exact_mod_cast h1
    let m : ℕ := t - (p - 2)
    have hm1 : 1 ≤ m := by omega
    have hmt : m ≤ t := Nat.sub_le _ _
    have hmn : m ≤ n := by
      have ht_le_pow : t ≤ t ^ (p - 1) := Nat.le_self_pow (by omega : p - 1 ≠ 0) t
      omega
    have hchoose : Nat.choose (m + p - 2) (p - 1) ≤ n := by
      have hmp : m + p - 2 = t := by omega
      rw [hmp]
      exact le_trans (Nat.choose_le_pow t (p - 1)) ht_pow_le
    have hm_le_H : m ≤ H p 1 n := le_H_of_choose_le (by omega) hm1 hmn hchoose
    have hhalf_le_m : (1 / 2 : ℝ) * x ≤ (m : ℝ) := by
      have hlt : x < (t : ℝ) + 1 := Nat.lt_floor_add_one x
      have hm_cast : (m : ℝ) = (t : ℝ) - ((p - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : p - 2 ≤ t)]
      have hp2_cast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ p)]
        norm_num
      linarith
    have hhalf_pos : 0 < (1 / 2 : ℝ) * x := by
      have : (0 : ℝ) < (2 * p : ℝ) := by positivity
      linarith
    have hlog_le : Real.log ((1 / 2 : ℝ) * x) ≤ Real.log (H p 1 n : ℝ) :=
      Real.log_le_log hhalf_pos (le_trans hhalf_le_m (by exact_mod_cast hm_le_H))
    have hlog_eq : Real.log ((1 / 2 : ℝ) * x) =
        Real.log (1 / 2 : ℝ) + (1 / ((p : ℝ) - 1)) * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne',
        Real.log_rpow hn_pos]
    have hdiv : (Real.log (1 / 2 : ℝ) + (1 / ((p : ℝ) - 1)) * Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
        Real.log (H p 1 n : ℝ) / Real.log (n : ℝ) := by
      rw [← hlog_eq]
      exact div_le_div_of_nonneg_right hlog_le hlogn.le
    calc
      g n = Real.log (1 / 2 : ℝ) / Real.log (n : ℝ) + 1 / ((p : ℝ) - 1) := rfl
      _ = (Real.log (1 / 2 : ℝ) + (1 / ((p : ℝ) - 1)) * Real.log (n : ℝ)) / Real.log (n : ℝ) := by
        field_simp [hlogn.ne']
      _ ≤ Real.log (H p 1 n : ℝ) / Real.log (n : ℝ) := hdiv
  have hg_bdd : atTop.IsBoundedUnder (fun x1 x2 => x2 ≤ x1) g := by
    refine isBoundedUnder_ge_of_eventually_ge (m := Real.log (1 / 2 : ℝ) / Real.log 2) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog_le : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hneg : Real.log (1 / 2 : ℝ) ≤ 0 :=
      Real.log_nonpos (by norm_num) (by norm_num)
    have hdiv_le : Real.log (1 / 2 : ℝ) / Real.log (2 : ℝ) ≤
        Real.log (1 / 2 : ℝ) / Real.log (n : ℝ) := by
      have h1 : (-Real.log (1 / 2 : ℝ)) / Real.log (n : ℝ) ≤
          (-Real.log (1 / 2 : ℝ)) / Real.log (2 : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) hlog2 hlog_le
      linarith [neg_div (Real.log (n : ℝ)) (Real.log (1 / 2 : ℝ)),
        neg_div (Real.log (2 : ℝ)) (Real.log (1 / 2 : ℝ))]
    have hpos2 : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one hp1_pos.le
    dsimp [g]
    linarith
  have hf_cobdd : atTop.IsCoboundedUnder (fun x1 x2 => x2 ≤ x1)
      (fun n : ℕ => Real.log (H p 1 n) / Real.log n) :=
    isCoboundedUnder_ge_of_eventually_le (M := 1)
      (Filter.Eventually.of_forall (log_H_div_log_le_one p 1))
  calc
    1 / ((p : ℝ) - 1) = liminf g atTop := hg_tendsto.liminf_eq.symm
    _ ≤ c p 1 := Filter.liminf_le_liminf hg_le hg_bdd hf_cobdd

/-! ### Part 2: Finite-product Asymmetric Lovász Local Lemma -/

private def bernoulliWeight {E : Type*} [Fintype E] (r : ℝ) (ω : E → Bool) : ℝ :=
  ∏ e : E, if ω e then r else 1 - r

private lemma bernoulliWeight_nonneg {E : Type*} [Fintype E] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ω : E → Bool) :
    0 ≤ bernoulliWeight r ω := by
  refine Finset.prod_nonneg fun e _ => ?_
  cases ω e <;> simp <;> linarith

private lemma sum_bernoulliWeight {E : Type*} [Fintype E] [DecidableEq E] (r : ℝ) :
    ∑ ω : E → Bool, bernoulliWeight r ω = 1 := by
  unfold bernoulliWeight
  rw [← Fintype.prod_sum (fun (_ : E) (b : Bool) => if b then r else 1 - r)]
  refine Finset.prod_eq_one fun _ _ => ?_
  simp

private noncomputable def prob {E : Type*} [Fintype E] (r : ℝ) (P : (E → Bool) → Prop) : ℝ :=
  open Classical in ∑ ω : E → Bool, if P ω then bernoulliWeight r ω else 0

private lemma prob_nonneg {E : Type*} [Fintype E] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (P : (E → Bool) → Prop) :
    0 ≤ prob r P := by
  classical
  unfold prob
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact bernoulliWeight_nonneg hr0 hr1 ω
  · exact le_rfl

private lemma prob_mono {E : Type*} [Fintype E] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {P Q : (E → Bool) → Prop} (h : ∀ ω, P ω → Q ω) :
    prob r P ≤ prob r Q := by
  classical
  unfold prob
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hP : P ω
  · simp [hP, h ω hP]
  · by_cases hQ : Q ω
    · simp [hP, hQ, bernoulliWeight_nonneg hr0 hr1 ω]
    · simp [hP, hQ]

private lemma prob_congr {E : Type*} [Fintype E] (r : ℝ)
    {P Q : (E → Bool) → Prop} (h : ∀ ω, P ω ↔ Q ω) :
    prob r P = prob r Q := by
  classical
  unfold prob
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [h ω]

private lemma prob_true {E : Type*} [Fintype E] [DecidableEq E] (r : ℝ) :
    prob r (fun (_ : E → Bool) => True) = 1 := by
  unfold prob
  simp only [↓reduceIte]
  rw [← sum_bernoulliWeight (E := E) r]
  exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl

private lemma prob_add_compl {E : Type*} [Fintype E] (r : ℝ) (P Q : (E → Bool) → Prop) :
    prob r (fun ω => P ω ∧ Q ω) + prob r (fun ω => ¬ P ω ∧ Q ω) = prob r Q := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ]

private lemma exists_of_prob_pos {E : Type*} [Fintype E] {r : ℝ}
    {P : (E → Bool) → Prop} (hpos : 0 < prob r P) :
    ∃ ω : E → Bool, P ω := by
  classical
  by_contra hall
  push Not at hall
  have hzero : prob r P = 0 := by
    unfold prob
    refine Finset.sum_eq_zero fun ω _ => ?_
    simp [hall ω]
  linarith

private def DependsOn {E : Type*} (D : Finset E) (P : (E → Bool) → Prop) : Prop :=
  ∀ ω₁ ω₂ : E → Bool, (∀ e ∈ D, ω₁ e = ω₂ e) → (P ω₁ ↔ P ω₂)

private lemma bernoulliWeight_split {E : Type*} [Fintype E] [DecidableEq E]
    (r : ℝ) (A : Finset E)
    (ω₁ : {e : E // e ∈ A} → Bool) (ω₂ : {e : E // e ∉ A} → Bool) :
    bernoulliWeight r
      ((Equiv.piEquivPiSubtypeProd (fun e : E => e ∈ A) (fun _ : E => Bool)).symm (ω₁, ω₂)) =
      bernoulliWeight r ω₁ * bernoulliWeight r ω₂ := by
  unfold bernoulliWeight
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun e : E => e ∈ A)]
  refine congr_arg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr (by ext x; simp) fun e _ => ?_
    simp [Equiv.piEquivPiSubtypeProd, e.2]
  · refine Finset.prod_congr (by ext x; simp) fun e _ => ?_
    simp [Equiv.piEquivPiSubtypeProd, e.2]

private lemma prob_split_prod {E : Type*} [Fintype E] [DecidableEq E]
    (r : ℝ) (A : Finset E)
    (P' : ({e : E // e ∈ A} → Bool) → Prop)
    (Q' : ({e : E // e ∉ A} → Bool) → Prop) :
    let eA := Equiv.piEquivPiSubtypeProd (fun e : E => e ∈ A) (fun _ : E => Bool)
    prob r (fun ω => P' (eA ω).1 ∧ Q' (eA ω).2) =
      prob r P' * prob r Q' := by
  classical
  intro eA
  unfold prob
  have hstep :
      (∑ ω : E → Bool, if P' (eA ω).1 ∧ Q' (eA ω).2 then bernoulliWeight r ω else 0) =
      ∑ p : ({e : E // e ∈ A} → Bool) × ({e : E // e ∉ A} → Bool),
        if P' p.1 ∧ Q' p.2 then bernoulliWeight r p.1 * bernoulliWeight r p.2 else 0 := by
    symm
    refine Fintype.sum_equiv eA.symm _ _ fun p => ?_
    rcases p with ⟨ω₁, ω₂⟩
    simp only [Equiv.apply_symm_apply]
    rw [bernoulliWeight_split r A ω₁ ω₂]
  trans (∑ p : ({e : E // e ∈ A} → Bool) × ({e : E // e ∉ A} → Bool),
      if P' p.1 ∧ Q' p.2 then bernoulliWeight r p.1 * bernoulliWeight r p.2 else 0)
  · exact (Finset.sum_congr (by ext x; simp) fun ω _ => by
      dsimp only
      by_cases h : P' (eA ω).1 ∧ Q' (eA ω).2 <;> simp [h]).trans hstep
  · rw [Fintype.sum_prod_type]
    have hfac :
        (∑ ω₁ : {e : E // e ∈ A} → Bool, ∑ ω₂ : {e : E // e ∉ A} → Bool,
          if P' ω₁ ∧ Q' ω₂ then bernoulliWeight r ω₁ * bernoulliWeight r ω₂ else 0) =
        (∑ ω₁ : {e : E // e ∈ A} → Bool, if P' ω₁ then bernoulliWeight r ω₁ else 0) *
        (∑ ω₂ : {e : E // e ∉ A} → Bool, if Q' ω₂ then bernoulliWeight r ω₂ else 0) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
      by_cases h1 : P' ω₁ <;> by_cases h2 : Q' ω₂ <;> simp [h1, h2]
    rw [hfac]
    refine congr_arg₂ (· * ·)
      (Finset.sum_congr (by ext x; simp) fun ω₁ _ => by by_cases h : P' ω₁ <;> simp [h])
      (Finset.sum_congr (by ext x; simp) fun ω₂ _ => by by_cases h : Q' ω₂ <;> simp [h])

private lemma prob_and_of_disjoint {E : Type*} [Fintype E] [DecidableEq E]
    (r : ℝ) {A B : Finset E} (hAB : Disjoint A B)
    {P Q : (E → Bool) → Prop} (hP : DependsOn A P) (hQ : DependsOn B Q) :
    prob r (fun ω => P ω ∧ Q ω) = prob r P * prob r Q := by
  let eA := Equiv.piEquivPiSubtypeProd (fun e : E => e ∈ A) (fun _ : E => Bool)
  let P' : ({e : E // e ∈ A} → Bool) → Prop := fun ω₁ => P (eA.symm (ω₁, fun _ => false))
  let Q' : ({e : E // e ∉ A} → Bool) → Prop := fun ω₂ => Q (eA.symm (fun _ => false, ω₂))
  have hPeq : ∀ ω, P ω ↔ P' (eA ω).1 := by
    intro ω
    refine hP ω (eA.symm ((eA ω).1, fun _ => false)) fun e he => ?_
    simp [eA, Equiv.piEquivPiSubtypeProd, he]
  have hQeq : ∀ ω, Q ω ↔ Q' (eA ω).2 := by
    intro ω
    refine hQ ω (eA.symm (fun _ => false, (eA ω).2)) fun e he => ?_
    have heA : e ∉ A := Finset.disjoint_right.mp hAB he
    simp [eA, Equiv.piEquivPiSubtypeProd, heA]
  have hPQ : prob r (fun ω => P ω ∧ Q ω) = prob r P' * prob r Q' := by
    rw [prob_congr r (fun ω => and_congr (hPeq ω) (hQeq ω))]
    exact prob_split_prod r A P' Q'
  have hP1 : prob r P = prob r P' := by
    have := prob_split_prod r A P' (fun _ => True)
    rw [prob_true, mul_one] at this
    rw [← this]
    exact prob_congr r (fun ω => by simp only [and_true]; exact hPeq ω)
  have hQ1 : prob r Q = prob r Q' := by
    have := prob_split_prod r A (fun _ => True) Q'
    rw [prob_true, one_mul] at this
    rw [← this]
    exact prob_congr r (fun ω => by simp only [true_and]; exact hQeq ω)
  rw [hPQ, hP1, hQ1]

private lemma prob_forall_eq {E : Type*} [Fintype E] [DecidableEq E]
    (r : ℝ) (D : Finset E) (b : Bool) :
    prob r (fun ω => ∀ e ∈ D, ω e = b) = (if b then r else 1 - r) ^ D.card := by
  classical
  let eD := Equiv.piEquivPiSubtypeProd (fun e : E => e ∈ D) (fun _ : E => Bool)
  let P' : ({e : E // e ∈ D} → Bool) → Prop := fun ω₁ => ω₁ = fun _ => b
  have hEq : ∀ ω, (∀ e ∈ D, ω e = b) ↔ P' (eD ω).1 ∧ True := by
    intro ω
    simp only [P', and_true]
    constructor
    · intro h
      funext e
      simpa [eD, Equiv.piEquivPiSubtypeProd] using h e.1 e.2
    · intro h e he
      have h1 := congr_fun h ⟨e, he⟩
      simpa [eD, Equiv.piEquivPiSubtypeProd] using h1
  rw [prob_congr r hEq, prob_split_prod r D P' (fun _ => True), prob_true, mul_one]
  unfold prob P'
  rw [Finset.sum_eq_single (fun _ => b)]
  · simp only [↓reduceIte, bernoulliWeight, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
  · intro ω _ hne
    simp [hne]
  · intro hmem
    simp at hmem

private lemma asymmetric_lll
    {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ev : ι → (E → Bool) → Prop)
    (dep : ι → Finset E)
    (hdep : ∀ i, DependsOn (dep i) (ev i))
    (x : ι → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hlll : ∀ i, prob r (ev i) ≤
      x i * ∏ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (dep i) (dep j)), (1 - x j)) :
    ∃ ω : E → Bool, ∀ i : ι, ¬ ev i ω := by
  let avoid : Finset ι → (E → Bool) → Prop := fun S ω => ∀ j ∈ S, ¬ ev j ω
  let nbr : ι → Finset ι := fun i =>
    Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (dep i) (dep j))
  have havoid_dep : ∀ S : Finset ι, DependsOn (S.biUnion dep) (avoid S) := by
    intro S ω₁ ω₂ hEq
    refine forall₂_congr fun j hj => not_congr ?_
    exact hdep j ω₁ ω₂ (fun e he => hEq e (Finset.mem_biUnion.mpr ⟨j, hj, he⟩))
  have havoid_insert : ∀ (j : ι) (T : Finset ι),
      prob r (avoid (insert j T)) + prob r (fun ω => ev j ω ∧ avoid T ω) = prob r (avoid T) := by
    intro j T
    have hcongr : prob r (avoid (insert j T)) = prob r (fun ω => ¬ ev j ω ∧ avoid T ω) := by
      refine prob_congr r fun ω => ?_
      simp [avoid]
    rw [hcongr, add_comm]
    exact prob_add_compl r (ev j) (avoid T)
  have hmain : ∀ k : ℕ, ∀ S : Finset ι, S.card = k → ∀ i ∉ S,
      prob r (fun ω => ev i ω ∧ avoid S ω) ≤ x i * prob r (avoid S) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hScard i hiS
      let S₁ : Finset ι := S ∩ nbr i
      let S₂ : Finset ι := S \ nbr i
      have hS_eq : S₁ ∪ S₂ = S := by
        ext j
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hdisj12 : Disjoint S₁ S₂ :=
        Finset.disjoint_left.mpr fun j hj1 hj2 =>
          (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
      have hS₁_sub_nbr : S₁ ⊆ nbr i := Finset.inter_subset_right
      have hS₁_sub_S : S₁ ⊆ S := Finset.inter_subset_left
      have hS₂_sub_S : S₂ ⊆ S := Finset.sdiff_subset
      have hchain : ∀ U : Finset ι, U ⊆ S₁ →
          prob r (avoid S₂) * ∏ j ∈ U, (1 - x j) ≤ prob r (avoid (U ∪ S₂)) := by
        intro U
        induction U using Finset.induction_on with
        | empty =>
          intro _
          simp
        | insert j U' hjU' ihU =>
          intro hUsub
          have hjS₁ : j ∈ S₁ := hUsub (Finset.mem_insert_self j U')
          have hU'sub : U' ⊆ S₁ := subset_trans (Finset.subset_insert j U') hUsub
          have hjS₂ : j ∉ S₂ := Finset.disjoint_left.mp hdisj12 hjS₁
          have hjT : j ∉ U' ∪ S₂ := by
            simp [hjU', hjS₂]
          have hT_sub : U' ∪ S₂ ⊆ S :=
            Finset.union_subset (subset_trans hU'sub hS₁_sub_S) hS₂_sub_S
          have hT_card_lt : (U' ∪ S₂).card < k := by
            rw [← hScard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hT_sub, fun heq => hjT (heq.symm ▸ hS₁_sub_S hjS₁)⟩)
          have hstep := ih (U' ∪ S₂).card hT_card_lt (U' ∪ S₂) rfl j hjT
          have hadd := havoid_insert j (U' ∪ S₂)
          have h1x_nonneg : 0 ≤ 1 - x j := by linarith [hx1 j]
          have hstep2 : (1 - x j) * prob r (avoid (U' ∪ S₂)) ≤
              prob r (avoid (insert j (U' ∪ S₂))) := by
            linarith
          have hih := ihU hU'sub
          rw [Finset.insert_union, Finset.prod_insert hjU']
          calc
            prob r (avoid S₂) * ((1 - x j) * ∏ u ∈ U', (1 - x u))
                = (1 - x j) * (prob r (avoid S₂) * ∏ u ∈ U', (1 - x u)) := by ring
            _ ≤ (1 - x j) * prob r (avoid (U' ∪ S₂)) :=
                mul_le_mul_of_nonneg_left hih h1x_nonneg
            _ ≤ prob r (avoid (insert j (U' ∪ S₂))) := hstep2
      have hS_lower : prob r (avoid S₂) * ∏ j ∈ S₁, (1 - x j) ≤ prob r (avoid S) := by
        simpa [hS_eq] using hchain S₁ subset_rfl
      have hdisj_dep : Disjoint (dep i) (S₂.biUnion dep) := by
        rw [Finset.disjoint_biUnion_right]
        intro j hjS₂
        have hjS : j ∈ S := hS₂_sub_S hjS₂
        have hj_not_nbr : j ∉ nbr i := (Finset.mem_sdiff.mp hjS₂).2
        have hji : j ≠ i := fun h => hiS (h ▸ hjS)
        by_contra hnd
        exact hj_not_nbr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hnd⟩)
      have hindep : prob r (fun ω => ev i ω ∧ avoid S₂ ω) =
          prob r (ev i) * prob r (avoid S₂) :=
        prob_and_of_disjoint r hdisj_dep (hdep i) (havoid_dep S₂)
      have hprod_le : ∏ j ∈ nbr i, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) := by
        rw [← Finset.prod_sdiff hS₁_sub_nbr]
        have hnonneg : 0 ≤ ∏ j ∈ S₁, (1 - x j) :=
          Finset.prod_nonneg fun j _ => by linarith [hx1 j]
        have hle1 : ∏ j ∈ nbr i \ S₁, (1 - x j) ≤ 1 := by
          refine Finset.induction_on (nbr i \ S₁) (by simp) fun a s has ihs => ?_
          rw [Finset.prod_insert has]
          have ha0 : 0 ≤ 1 - x a := by linarith [hx1 a]
          have ha1 : 1 - x a ≤ 1 := by linarith [hx0 a]
          have hs0 : 0 ≤ ∏ j ∈ s, (1 - x j) :=
            Finset.prod_nonneg fun j _ => by linarith [hx1 j]
          nlinarith
        calc
          (∏ j ∈ nbr i \ S₁, (1 - x j)) * (∏ j ∈ S₁, (1 - x j))
              ≤ 1 * (∏ j ∈ S₁, (1 - x j)) := mul_le_mul_of_nonneg_right hle1 hnonneg
          _ = ∏ j ∈ S₁, (1 - x j) := one_mul _
      have hmono : prob r (fun ω => ev i ω ∧ avoid S ω) ≤
          prob r (fun ω => ev i ω ∧ avoid S₂ ω) :=
        prob_mono hr0 hr1 fun ω ⟨h1, h2⟩ => ⟨h1, fun j hj => h2 j (hS₂_sub_S hj)⟩
      calc
        prob r (fun ω => ev i ω ∧ avoid S ω)
            ≤ prob r (fun ω => ev i ω ∧ avoid S₂ ω) := hmono
        _ = prob r (ev i) * prob r (avoid S₂) := hindep
        _ ≤ (x i * ∏ j ∈ nbr i, (1 - x j)) * prob r (avoid S₂) :=
            mul_le_mul_of_nonneg_right (hlll i) (prob_nonneg hr0 hr1 _)
        _ ≤ (x i * ∏ j ∈ S₁, (1 - x j)) * prob r (avoid S₂) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod_le (hx0 i)) (prob_nonneg hr0 hr1 _)
        _ = x i * (prob r (avoid S₂) * ∏ j ∈ S₁, (1 - x j)) := by ring
        _ ≤ x i * prob r (avoid S) := mul_le_mul_of_nonneg_left hS_lower (hx0 i)
  have hprod_avoid : ∀ S : Finset ι, ∏ j ∈ S, (1 - x j) ≤ prob r (avoid S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : prob r (avoid ∅) = 1 := by
        rw [← prob_true (E := E) r]
        exact prob_congr r (fun _ => by simp [avoid])
      simp [this]
    | insert j S' hjS' ihS =>
      have hstep := hmain S'.card S' rfl j hjS'
      have hadd := havoid_insert j S'
      have h1x_nonneg : 0 ≤ 1 - x j := by linarith [hx1 j]
      rw [Finset.prod_insert hjS']
      calc
        (1 - x j) * ∏ u ∈ S', (1 - x u)
            ≤ (1 - x j) * prob r (avoid S') := mul_le_mul_of_nonneg_left ihS h1x_nonneg
        _ ≤ prob r (avoid (insert j S')) := by linarith
  have hpos : 0 < prob r (avoid Finset.univ) := by
    refine lt_of_lt_of_le ?_ (hprod_avoid Finset.univ)
    exact Finset.prod_pos fun j _ => by linarith [hx1 j]
  obtain ⟨ω, hω⟩ := exists_of_prob_pos hpos
  exact ⟨ω, fun i => hω i (Finset.mem_univ i)⟩

/-! ### Part 3: Graph model, edge-sharing bounds, and Spencer's upper bound -/

private abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private def graphOfBool {n : ℕ} (ω : Edge n → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, ω ⟨s(u, v), by simpa using h⟩ = false
  symm := ⟨fun u v => by
    rintro ⟨huv, hval⟩
    refine ⟨huv.symm, ?_⟩
    convert hval using 2
    exact Subtype.ext Sym2.eq_swap⟩
  loopless := ⟨fun u => by
    rintro ⟨h, _⟩
    exact h rfl⟩

private def edgesIn {n : ℕ} (S : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter (fun e : Edge n => ∀ v ∈ e.1, v ∈ S)

private lemma two_mul_choose_two (k : ℕ) : 2 * Nat.choose k 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [Nat.add_sub_cancel] at ih ⊢
      linarith

private lemma card_edgesIn {n : ℕ} (S : Finset (Fin n)) :
    (edgesIn S).card = Nat.choose S.card 2 := by
  induction S using Finset.induction_on with
  | empty =>
    have hempty : edgesIn (∅ : Finset (Fin n)) = ∅ := by
      ext e
      simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_forall]
      rcases e with ⟨e, he⟩
      refine Sym2.ind (fun u v _ => ⟨u, by simp, by simp⟩) e he
    simp [hempty]
  | insert a S ha ih =>
    let E₁ := (edgesIn (insert a S)).filter (fun e : Edge n => a ∉ e.1)
    let E₂ := (edgesIn (insert a S)).filter (fun e : Edge n => a ∈ e.1)
    have hsplit : E₂.card + E₁.card = (edgesIn (insert a S)).card :=
      card_filter_split (edgesIn (insert a S)) (fun e : Edge n => a ∈ e.1)
    have hE₁ : E₁ = edgesIn S := by
      ext e
      simp only [E₁, edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hmem, hna⟩ v hv
        rcases Finset.mem_insert.mp (hmem v hv) with rfl | hvS
        · exact absurd hv hna
        · exact hvS
      · intro hmem
        refine ⟨fun v hv => Finset.mem_insert_of_mem (hmem v hv), fun hae => ha (hmem a hae)⟩
    have hE₂ : E₂.card = S.card := by
      symm
      refine Finset.card_bij
        (fun (b : Fin n) (hb : b ∈ S) =>
          (⟨s(a, b), by
            simp only [Sym2.mk_isDiag_iff]
            rintro rfl
            exact ha hb⟩ : Edge n))
        ?_ ?_ ?_
      · intro b hb
        simp only [E₂, edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun v hv => ?_, by simp⟩
        simp only [Sym2.mem_iff] at hv
        rcases hv with hv | hv
        · rw [hv]; exact Finset.mem_insert_self a S
        · rw [hv]; exact Finset.mem_insert_of_mem hb
      · intro b₁ hb₁ b₂ hb₂ heq
        have hpair : s(a, b₁) = s(a, b₂) := congr_arg Subtype.val heq
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rfl
        · exact absurd hb₂ ha
      · intro e he
        simp only [E₂, edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases e with ⟨e, hnd⟩
        rcases he with ⟨hsub, hae⟩
        refine Sym2.ind (fun u v hnd hsub hae => ?_) e hnd hsub hae
        simp only [Sym2.mk_isDiag_iff] at hnd
        simp only [Sym2.mem_iff] at hae
        rcases hae with rfl | rfl
        · have hvS : v ∈ S := by
            rcases Finset.mem_insert.mp (hsub v (by simp)) with rfl | hvS
            · exact absurd rfl hnd
            · exact hvS
          exact ⟨v, hvS, Subtype.ext rfl⟩
        · have huS : u ∈ S := by
            rcases Finset.mem_insert.mp (hsub u (by simp)) with rfl | huS
            · exact absurd rfl hnd
            · exact huS
          exact ⟨u, huS, Subtype.ext Sym2.eq_swap⟩
    rw [Finset.card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right]
    rw [← hsplit, hE₁, hE₂, ih]

private lemma card_powersetCard_containing_edge {n p : ℕ} (e : Edge n) :
    ((Finset.univ.powersetCard p).filter (fun S : Finset (Fin n) => e ∈ edgesIn S)).card ≤
      Nat.choose n (p - 2) := by
  rcases e with ⟨e, hnd⟩
  refine Sym2.ind (fun u v hnd => ?_) e hnd
  have huv : u ≠ v := by simpa using hnd
  have hcard_uv : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
  have hle :
      ((Finset.univ.powersetCard p).filter
        (fun S : Finset (Fin n) => (⟨s(u, v), hnd⟩ : Edge n) ∈ edgesIn S)).card ≤
      ((Finset.univ : Finset (Fin n)).powersetCard (p - 2)).card := by
    refine Finset.card_le_card_of_injOn (fun S => S \ {u, v}) ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, edgesIn, Finset.mem_univ] at hS ⊢
      have hsub : {u, v} ⊆ S := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw | hw
        · rw [hw]; exact hS.2 u (by simp)
        · rw [hw]; exact hS.2 v (by simp)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hS.1, hcard_uv]
    · intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, edgesIn, Finset.mem_univ] at hS₁ hS₂
      have hsub1 : {u, v} ⊆ S₁ := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw | hw
        · rw [hw]; exact hS₁.2 u (by simp)
        · rw [hw]; exact hS₁.2 v (by simp)
      have hsub2 : {u, v} ⊆ S₂ := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw | hw
        · rw [hw]; exact hS₂.2 u (by simp)
        · rw [hw]; exact hS₂.2 v (by simp)
      rw [← Finset.sdiff_union_of_subset hsub1, ← Finset.sdiff_union_of_subset hsub2, heq]
  simpa [Finset.card_powersetCard, Fintype.card_fin] using hle

private lemma card_powersetCard_not_disjoint_edgesIn {n p : ℕ}
    (U : Finset (Fin n)) :
    ((Finset.univ.powersetCard p).filter
      (fun S : Finset (Fin n) => ¬ Disjoint (edgesIn U) (edgesIn S))).card ≤
      Nat.choose U.card 2 * n ^ (p - 2) := by
  have hsub :
      (Finset.univ.powersetCard p).filter
        (fun S : Finset (Fin n) => ¬ Disjoint (edgesIn U) (edgesIn S)) ⊆
      (edgesIn U).biUnion
        (fun e => (Finset.univ.powersetCard p).filter (fun S => e ∈ edgesIn S)) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hS ⊢
    obtain ⟨e, heU, heS⟩ := Finset.not_disjoint_iff.mp hS.2
    exact ⟨e, heU, hS.1, heS⟩
  calc
    ((Finset.univ.powersetCard p).filter
        (fun S : Finset (Fin n) => ¬ Disjoint (edgesIn U) (edgesIn S))).card
        ≤ ((edgesIn U).biUnion
            (fun e => (Finset.univ.powersetCard p).filter (fun S => e ∈ edgesIn S))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ e ∈ edgesIn U,
          ((Finset.univ.powersetCard p).filter (fun S => e ∈ edgesIn S)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ edgesIn U, Nat.choose n (p - 2) :=
          Finset.sum_le_sum fun e _ => card_powersetCard_containing_edge e
    _ = (edgesIn U).card * Nat.choose n (p - 2) := by simp
    _ = Nat.choose U.card 2 * Nat.choose n (p - 2) := by rw [card_edgesIn]
    _ ≤ Nat.choose U.card 2 * n ^ (p - 2) :=
          Nat.mul_le_mul_left _ (Nat.choose_le_pow n (p - 2))

private lemma bernoulli_ineq {a : ℝ} (ha1 : a ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * a ≤ (1 - a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1a : 0 ≤ 1 - a := by linarith
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 - (k : ℝ) * a) * (1 - a) ≤ (1 - a) ^ k * (1 - a) :=
      mul_le_mul_of_nonneg_right ih h1a
    have hsq : 0 ≤ (k : ℝ) * a ^ 2 := by positivity
    nlinarith

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have h2 : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have h3 : 1 ≤ (1 - u) * Real.exp (2 * u) :=
    le_trans h2 (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hexp_pos : 0 < Real.exp (-2 * u) := Real.exp_pos _
  have h4 := mul_le_mul_of_nonneg_right h3 hexp_pos.le
  rw [one_mul, mul_assoc, ← Real.exp_add] at h4
  simpa using h4

private lemma spencer_lll_params (p n : ℕ) (hp : 3 ≤ p) (hn : (257 * p ^ 2) ^ 4 ≤ n) :
    let r : ℝ := 1 / (4 * (p : ℝ) ^ 2) * (n : ℝ) ^ (-(2 : ℝ) / ((p : ℝ) + 1))
    let m : ℕ := Nat.ceil (16 / r * Real.log (n : ℝ))
    let xA : ℝ := 2 * r ^ (Nat.choose p 2)
    let xB : ℝ := 1 / (10 * (Nat.choose n m : ℝ))
    0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ xA ∧ xA < 1 ∧ 0 ≤ xB ∧ xB < 1 ∧
      r ^ (Nat.choose p 2) ≤
        xA * (1 - xA) ^ (Nat.choose p 2 * n ^ (p - 2)) * (1 - xB) ^ (Nat.choose n m) ∧
      (1 - r) ^ (Nat.choose m 2) ≤
        xB * (1 - xA) ^ (Nat.choose m 2 * n ^ (p - 2)) * (1 - xB) ^ (Nat.choose n m) := by
  intro r m xA xB
  have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hn_large : 3 ≤ n := by
    have h9 : 9 ≤ p ^ 2 := by nlinarith
    have h1 : 257 * 9 ≤ 257 * p ^ 2 := by omega
    have h2 : (257 * 9) ^ 4 ≤ (257 * p ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn_ge_one : 1 ≤ Real.log (n : ℝ) := by
    have he3 : Real.exp 1 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_large
      linarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he3
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hr_le : r ≤ 1 / (4 * (p : ℝ) ^ 2) := by
    dsimp [r]
    have hpow : (n : ℝ) ^ (-(2 : ℝ) / ((p : ℝ) + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hp1_pos.le)
    calc
      1 / (4 * (p : ℝ) ^ 2) * (n : ℝ) ^ (-(2 : ℝ) / ((p : ℝ) + 1))
          ≤ 1 / (4 * (p : ℝ) ^ 2) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 1 / (4 * (p : ℝ) ^ 2) := mul_one _
  have hr_lt_quarter : r < 1 / 4 := by
    have h1 : (4 : ℝ) < 4 * (p : ℝ) ^ 2 := by nlinarith
    have h2 : 1 / (4 * (p : ℝ) ^ 2) < 1 / 4 := by
      rw [one_div_lt_one_div (by positivity) (by norm_num)]
      exact h1
    linarith
  have hm_ge_two : 2 ≤ m := by
    have h16 : (16 : ℝ) ≤ 16 / r * Real.log (n : ℝ) := by
      have h1 : (16 : ℝ) ≤ 16 / r := by
        rw [le_div_iff₀ hr_pos]
        linarith
      calc
        (16 : ℝ) = 16 * 1 := (mul_one 16).symm
        _ ≤ (16 / r) * Real.log (n : ℝ) :=
            mul_le_mul h1 hlogn_ge_one zero_le_one (by positivity)
    have hceil : 16 / r * Real.log (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have h2r : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h2r
  have hm_le_n : m ≤ n := by
    have hinv_r : 16 / r = 64 * (p : ℝ) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / ((p : ℝ) + 1)) := by
      dsimp [r]
      have hneg : -(2 : ℝ) / ((p : ℝ) + 1) = -((2 : ℝ) / ((p : ℝ) + 1)) := by ring
      rw [hneg, Real.rpow_neg hn_pos.le]
      have hne1 : (4 * (p : ℝ) ^ 2) ≠ 0 := by positivity
      have hne2 : (n : ℝ) ^ ((2 : ℝ) / ((p : ℝ) + 1)) ≠ 0 :=
        (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp
      ring
    have hexp_le : (2 : ℝ) / ((p : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp1_pos (by norm_num)]
      linarith
    have hrpow_le : (n : ℝ) ^ ((2 : ℝ) / ((p : ℝ) + 1)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
    have hlog_bd : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) :=
      log_le_four_mul_rpow_quarter hn_pos
    have hprod_bd : 16 / r * Real.log (n : ℝ) ≤ 256 * (p : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [hinv_r]
      calc
        64 * (p : ℝ) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / ((p : ℝ) + 1)) * Real.log (n : ℝ)
            ≤ 64 * (p : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
              gcongr
        _ = 256 * (p : ℝ) ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = 256 * (p : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_add hn_pos]
              norm_num
    have h257 : 257 * (p : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpow4 : (257 * (p : ℝ) ^ 2) ^ (4 : ℕ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hn_pos.le]
        norm_num
        exact_mod_cast hn
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hn_pos.le _) hpow4
    have hn34_ge_one : 1 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow hn1 (by norm_num)
    have hle_n : 16 / r * Real.log (n : ℝ) ≤ (n : ℝ) := by
      calc
        16 / r * Real.log (n : ℝ)
            ≤ 256 * (p : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 4) := hprod_bd
        _ ≤ 257 * (p : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 4) := by nlinarith
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right h257 (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]
            norm_num
    exact Nat.ceil_le.mpr hle_n
  -- Key exponent identity: n^(p-2) * r^(choose p 2 - 1) ≤ 1 / (16 * p^4)
  have hchoose_p_ge3 : 3 ≤ Nat.choose p 2 := by
    have h2 := two_mul_choose_two p
    have : 6 ≤ p * (p - 1) := by
      have hp1 : 2 ≤ p - 1 := by omega
      nlinarith
    omega
  have hkey_pow : (n : ℝ) ^ (p - 2) * r ^ (Nat.choose p 2 - 1) ≤ 1 / (16 * (p : ℝ) ^ 4) := by
    let k := Nat.choose p 2 - 1
    have hk_ge2 : 2 ≤ k := by omega
    have h2k : 2 * k = (p - 2) * (p + 1) := by
      have h2 := two_mul_choose_two p
      obtain ⟨t, rfl⟩ : ∃ t, p = t + 2 := ⟨p - 2, by omega⟩
      dsimp [k]
      have h3 : (t + 2) * (t + 2 - 1) = t * (t + 3) + 2 := by
        have : t + 2 - 1 = t + 1 := by omega
        rw [this]
        ring
      have h4 : (t + 2 - 2) * (t + 2 + 1) = t * (t + 3) := by
        have : t + 2 - 2 = t := by omega
        rw [this]
      omega
    have hk_real : (k : ℝ) = ((p - 2 : ℕ) : ℝ) * ((p : ℝ) + 1) / 2 := by
      have h2k_real : (2 : ℝ) * (k : ℝ) = ((p - 2 : ℕ) : ℝ) * ((p : ℝ) + 1) := by
        exact_mod_cast h2k
      linarith
    have hcancel : (n : ℝ) ^ (p - 2) * ((n : ℝ) ^ (-(2 : ℝ) / ((p : ℝ) + 1))) ^ k = 1 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le, hk_real]
      have hexp : (-(2 : ℝ) / ((p : ℝ) + 1)) * (((p - 2 : ℕ) : ℝ) * ((p : ℝ) + 1) / 2) =
          -((p - 2 : ℕ) : ℝ) := by
        field_simp [hp1_pos.ne']
      rw [hexp, Real.rpow_neg hn_pos.le, Real.rpow_natCast]
      exact mul_inv_cancel₀ (pow_ne_zero _ hn_pos.ne')
    have hsplit : (n : ℝ) ^ (p - 2) * r ^ k = (1 / (4 * (p : ℝ) ^ 2)) ^ k := by
      dsimp [r]
      rw [mul_pow]
      calc
        (n : ℝ) ^ (p - 2) * ((1 / (4 * (p : ℝ) ^ 2)) ^ k *
            ((n : ℝ) ^ (-(2 : ℝ) / ((p : ℝ) + 1))) ^ k)
            = (1 / (4 * (p : ℝ) ^ 2)) ^ k *
              ((n : ℝ) ^ (p - 2) * ((n : ℝ) ^ (-(2 : ℝ) / ((p : ℝ) + 1))) ^ k) := by ring
        _ = (1 / (4 * (p : ℝ) ^ 2)) ^ k * 1 := by rw [hcancel]
        _ = (1 / (4 * (p : ℝ) ^ 2)) ^ k := mul_one _
    rw [hsplit]
    have hbase_le1 : 1 / (4 * (p : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    calc
      (1 / (4 * (p : ℝ) ^ 2)) ^ k ≤ (1 / (4 * (p : ℝ) ^ 2)) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) hbase_le1 hk_ge2
      _ = 1 / (16 * (p : ℝ) ^ 4) := by ring
  have hkey_full : (n : ℝ) ^ (p - 2) * r ^ (Nat.choose p 2) ≤ r / (16 * (p : ℝ) ^ 4) := by
    have hpow : r ^ (Nat.choose p 2) = r ^ (Nat.choose p 2 - 1) * r := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ Nat.choose p 2)]
    rw [hpow, ← mul_assoc]
    calc
      (n : ℝ) ^ (p - 2) * r ^ (Nat.choose p 2 - 1) * r
          ≤ (1 / (16 * (p : ℝ) ^ 4)) * r := mul_le_mul_of_nonneg_right hkey_pow hr_pos.le
      _ = r / (16 * (p : ℝ) ^ 4) := by ring
  -- LLL weights and degree bounds
  have hchoose_nm_pos : 0 < Nat.choose n m := Nat.choose_pos hm_le_n
  have hchoose_nm_pos_real : (0 : ℝ) < (Nat.choose n m : ℝ) := by exact_mod_cast hchoose_nm_pos
  have hxA_nonneg : 0 ≤ xA := by positivity
  have hxA_le_half : xA ≤ 1 / 2 := by
    dsimp [xA]
    have h1 : r ^ (Nat.choose p 2) ≤ (1 / 4 : ℝ) ^ 3 :=
      le_trans (pow_le_pow_left₀ hr_pos.le hr_lt_quarter.le _)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hchoose_p_ge3)
    linarith
  have hxA_lt_one : xA < 1 := by linarith
  have hxB_nonneg : 0 ≤ xB := by positivity
  have hxB_lt_one : xB < 1 := by
    dsimp [xB]
    have h1 : (1 : ℝ) ≤ (Nat.choose n m : ℝ) := by exact_mod_cast hchoose_nm_pos
    rw [div_lt_one (by positivity)]
    linarith
  let dAA : ℕ := Nat.choose p 2 * n ^ (p - 2)
  let dBA : ℕ := Nat.choose m 2 * n ^ (p - 2)
  let dB : ℕ := Nat.choose n m
  have h1xB_pow : (9 / 10 : ℝ) ≤ (1 - xB) ^ dB := by
    have hbern := bernoulli_ineq hxB_lt_one.le dB
    have hmul : (dB : ℝ) * xB = 1 / 10 := by
      dsimp [dB, xB]
      field_simp [hchoose_nm_pos_real.ne']
    linarith
  -- Condition A
  have hcondA : r ^ (Nat.choose p 2) ≤ xA * (1 - xA) ^ dAA * (1 - xB) ^ dB := by
    have hdAA_xA : (dAA : ℝ) * xA ≤ 1 / 10 := by
      have hcp_le : (Nat.choose p 2 : ℝ) ≤ (p : ℝ) ^ 2 := by
        exact_mod_cast Nat.choose_le_pow p 2
      dsimp [dAA, xA]
      push_cast
      calc
        (Nat.choose p 2 : ℝ) * (n : ℝ) ^ (p - 2) * (2 * r ^ (Nat.choose p 2))
            = 2 * (Nat.choose p 2 : ℝ) * ((n : ℝ) ^ (p - 2) * r ^ (Nat.choose p 2)) := by ring
        _ ≤ 2 * (p : ℝ) ^ 2 * (r / (16 * (p : ℝ) ^ 4)) := by
            exact mul_le_mul (by linarith) hkey_full (by positivity) (by positivity)
        _ = r / (8 * (p : ℝ) ^ 2) := by field_simp [hp_pos.ne']; ring
        _ ≤ (1 / 4) / (8 * 9) := by
            have h1 : (8 * 9 : ℝ) ≤ 8 * (p : ℝ) ^ 2 := by nlinarith
            exact div_le_div₀ (by norm_num) hr_lt_quarter.le (by norm_num) h1
        _ ≤ 1 / 10 := by norm_num
    have h1xA_pow : (9 / 10 : ℝ) ≤ (1 - xA) ^ dAA := by
      linarith [bernoulli_ineq hxA_lt_one.le dAA]
    have hprod_ge : (81 / 100 : ℝ) ≤ (1 - xA) ^ dAA * (1 - xB) ^ dB := by
      have := mul_le_mul h1xA_pow h1xB_pow (by norm_num) (pow_nonneg (by linarith) _)
      linarith
    have hmul : xA * (81 / 100 : ℝ) ≤ xA * ((1 - xA) ^ dAA * (1 - xB) ^ dB) :=
      mul_le_mul_of_nonneg_left hprod_ge hxA_nonneg
    dsimp [xA] at hmul ⊢
    have hpow_nonneg : 0 ≤ r ^ (Nat.choose p 2) := by positivity
    nlinarith
  -- Condition B
  have hcondB : (1 - r) ^ (Nat.choose m 2) ≤ xB * (1 - xA) ^ dBA * (1 - xB) ^ dB := by
    have hLHS : (1 - r) ^ (Nat.choose m 2) ≤ Real.exp (-(Nat.choose m 2 : ℝ) * r) := by
      have h1 : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
      calc
        (1 - r) ^ (Nat.choose m 2)
            ≤ (Real.exp (-r)) ^ (Nat.choose m 2) := pow_le_pow_left₀ (by linarith) h1 _
        _ = Real.exp ((Nat.choose m 2 : ℝ) * (-r)) := (Real.exp_nat_mul (-r) _).symm
        _ = Real.exp (-(Nat.choose m 2 : ℝ) * r) := by ring_nf
    have h1xA_exp : Real.exp (-(1 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * r) ≤ (1 - xA) ^ dBA := by
      have hstep1 : Real.exp (-2 * xA) ≤ 1 - xA :=
        exp_neg_two_mul_le_one_sub hxA_nonneg hxA_le_half
      have hstep2 : Real.exp (-(dBA : ℝ) * (2 * xA)) ≤ (1 - xA) ^ dBA := by
        calc
          Real.exp (-(dBA : ℝ) * (2 * xA))
              = Real.exp ((dBA : ℝ) * (-2 * xA)) := by ring_nf
          _ = (Real.exp (-2 * xA)) ^ dBA := Real.exp_nat_mul (-2 * xA) dBA
          _ ≤ (1 - xA) ^ dBA := pow_le_pow_left₀ (Real.exp_pos _).le hstep1 dBA
      have hexp_le : -(1 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * r ≤ -(dBA : ℝ) * (2 * xA) := by
        dsimp [dBA, xA]
        push_cast
        have h4p4 : (4 : ℝ) ≤ 4 * (p : ℝ) ^ 4 := by
          have : (1 : ℝ) ≤ (p : ℝ) ^ 4 := one_le_pow₀ (by linarith)
          linarith
        have h1 : (Nat.choose m 2 : ℝ) * (n : ℝ) ^ (p - 2) * (2 * (2 * r ^ (Nat.choose p 2)))
            = 4 * (Nat.choose m 2 : ℝ) * ((n : ℝ) ^ (p - 2) * r ^ (Nat.choose p 2)) := by ring
        have h2 : 4 * (Nat.choose m 2 : ℝ) * ((n : ℝ) ^ (p - 2) * r ^ (Nat.choose p 2))
            ≤ 4 * (Nat.choose m 2 : ℝ) * (r / (16 * (p : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left hkey_full (by positivity)
        have h3 : 4 * (Nat.choose m 2 : ℝ) * (r / (16 * (p : ℝ) ^ 4))
            = (Nat.choose m 2 : ℝ) * r / (4 * (p : ℝ) ^ 4) := by
          field_simp [hp_pos.ne']
          ring
        have h4 : (Nat.choose m 2 : ℝ) * r / (4 * (p : ℝ) ^ 4)
            ≤ (Nat.choose m 2 : ℝ) * r / 4 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h4p4
        linarith
      exact le_trans (Real.exp_le_exp.mpr hexp_le) hstep2
    have hcm2 : (m : ℝ) ^ 2 / 4 ≤ (Nat.choose m 2 : ℝ) := by
      have h2 := two_mul_choose_two m
      have h2r : (2 : ℝ) * (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        have hcast : (2 : ℝ) * (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast h2
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcast
        exact hcast
      have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_two
      nlinarith
    have hmr : 16 * Real.log (n : ℝ) ≤ (m : ℝ) * r := by
      have hceil : 16 / r * Real.log (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
      have hmul := mul_le_mul_of_nonneg_right hceil hr_pos.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hr_pos.ne'] at hmul
      exact hmul
    have h34 : 3 * (m : ℝ) * Real.log (n : ℝ) ≤ (3 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * r := by
      calc
        3 * (m : ℝ) * Real.log (n : ℝ)
            = (3 / 16 : ℝ) * (m : ℝ) * (16 * Real.log (n : ℝ)) := by ring
        _ ≤ (3 / 16 : ℝ) * (m : ℝ) * ((m : ℝ) * r) :=
            mul_le_mul_of_nonneg_left hmr (by positivity)
        _ = (3 / 4 : ℝ) * ((m : ℝ) ^ 2 / 4) * r := by ring
        _ ≤ (3 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * r := by
            gcongr
    have hchoose_exp : (100 / 9 : ℝ) * (Nat.choose n m : ℝ) ≤
        Real.exp ((3 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * r) := by
      have h100 : (100 / 9 : ℝ) ≤ Real.exp 4 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc
          (100 / 9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 4
          _ = Real.exp ((4 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 4).symm
          _ = Real.exp 4 := by norm_num
      have hcnm : (Nat.choose n m : ℝ) ≤ Real.exp ((m : ℝ) * Real.log (n : ℝ)) := by
        have h1 : (Nat.choose n m : ℝ) ≤ (n : ℝ) ^ m := by exact_mod_cast Nat.choose_le_pow n m
        calc
          (Nat.choose n m : ℝ) ≤ (n : ℝ) ^ m := h1
          _ = (Real.exp (Real.log (n : ℝ))) ^ m := by rw [Real.exp_log hn_pos]
          _ = Real.exp ((m : ℝ) * Real.log (n : ℝ)) := (Real.exp_nat_mul _ m).symm
      have hm_ge2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_two
      have h4_le : 4 + (m : ℝ) * Real.log (n : ℝ) ≤ 3 * (m : ℝ) * Real.log (n : ℝ) := by
        nlinarith
      calc
        (100 / 9 : ℝ) * (Nat.choose n m : ℝ)
            ≤ Real.exp 4 * Real.exp ((m : ℝ) * Real.log (n : ℝ)) :=
              mul_le_mul h100 hcnm hchoose_nm_pos_real.le (Real.exp_pos 4).le
        _ = Real.exp (4 + (m : ℝ) * Real.log (n : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (3 * (m : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr h4_le
        _ ≤ Real.exp ((3 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * r) := Real.exp_le_exp.mpr h34
    have hcore : Real.exp (-(Nat.choose m 2 : ℝ) * r) ≤
        xB * Real.exp (-(1 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * r) * (9 / 10 : ℝ) := by
      dsimp [xB]
      have hmul := mul_le_mul_of_nonneg_right hchoose_exp
        (Real.exp_pos (-(Nat.choose m 2 : ℝ) * r)).le
      rw [← Real.exp_add] at hmul
      have hexp_eq :
          (3 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * r + -(Nat.choose m 2 : ℝ) * r =
          -(1 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * r := by ring
      rw [hexp_eq] at hmul
      have hpos_coeff : (0 : ℝ) < 100 / 9 * (Nat.choose n m : ℝ) := by positivity
      have hdiv := (le_div_iff₀' hpos_coeff).mpr hmul
      calc
        Real.exp (-(Nat.choose m 2 : ℝ) * r)
            ≤ Real.exp (-(1 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * r) /
              (100 / 9 * (Nat.choose n m : ℝ)) := hdiv
        _ = 1 / (10 * (Nat.choose n m : ℝ)) *
              Real.exp (-(1 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * r) * (9 / 10 : ℝ) := by
            field_simp [hchoose_nm_pos_real.ne']
            ring
    calc
      (1 - r) ^ (Nat.choose m 2)
          ≤ Real.exp (-(Nat.choose m 2 : ℝ) * r) := hLHS
      _ ≤ xB * Real.exp (-(1 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * r) * (9 / 10 : ℝ) := hcore
      _ ≤ xB * (1 - xA) ^ dBA * (1 - xB) ^ dB := by
          gcongr
  exact ⟨hr_pos.le, by linarith, hxA_nonneg, hxA_lt_one, hxB_nonneg, hxB_lt_one, hcondA, hcondB⟩

private lemma exists_graph_of_lll_params {p m n : ℕ} {r xA xB : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hxA_nonneg : 0 ≤ xA) (hxA_lt_one : xA < 1)
    (hxB_nonneg : 0 ≤ xB) (hxB_lt_one : xB < 1)
    (hcondA : r ^ (Nat.choose p 2) ≤
      xA * (1 - xA) ^ (Nat.choose p 2 * n ^ (p - 2)) * (1 - xB) ^ (Nat.choose n m))
    (hcondB : (1 - r) ^ (Nat.choose m 2) ≤
      xB * (1 - xA) ^ (Nat.choose m 2 * n ^ (p - 2)) * (1 - xB) ^ (Nat.choose n m)) :
    ∃ G : SimpleGraph (Fin n), LocallyDense p 1 G ∧ G.CliqueFree m := by
  let dAA : ℕ := Nat.choose p 2 * n ^ (p - 2)
  let dBA : ℕ := Nat.choose m 2 * n ^ (p - 2)
  let dB : ℕ := Nat.choose n m
  -- Instantiate Asymmetric LLL on IdxA ⊕ IdxB
  let IdxA := {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard p}
  let IdxB := {T : Finset (Fin n) // T ∈ (Finset.univ : Finset (Fin n)).powersetCard m}
  let ev : IdxA ⊕ IdxB → (Edge n → Bool) → Prop := fun i ω =>
    match i with
    | Sum.inl S => ∀ e ∈ edgesIn S.1, ω e = true
    | Sum.inr T => ∀ e ∈ edgesIn T.1, ω e = false
  let dep : IdxA ⊕ IdxB → Finset (Edge n) := fun i =>
    match i with
    | Sum.inl S => edgesIn S.1
    | Sum.inr T => edgesIn T.1
  let x : IdxA ⊕ IdxB → ℝ := fun i =>
    match i with
    | Sum.inl _ => xA
    | Sum.inr _ => xB
  have hdep : ∀ i, DependsOn (dep i) (ev i) := by
    intro i ω₁ ω₂ hEq
    cases i with
    | inl S => exact forall₂_congr fun e he => by rw [hEq e he]
    | inr T => exact forall₂_congr fun e he => by rw [hEq e he]
  have hx0 : ∀ i, 0 ≤ x i := by
    intro i; cases i <;> [exact hxA_nonneg; exact hxB_nonneg]
  have hx1 : ∀ i, x i < 1 := by
    intro i; cases i <;> [exact hxA_lt_one; exact hxB_lt_one]
  have hlll : ∀ i, prob r (ev i) ≤
      x i * ∏ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (dep i) (dep j)),
        (1 - x j) := by
    intro i
    let nbr := Finset.univ.filter (fun j : IdxA ⊕ IdxB => j ≠ i ∧ ¬ Disjoint (dep i) (dep j))
    let nbrA := nbr.filter (fun j => j.isLeft = true)
    let nbrB := nbr.filter (fun j => j.isLeft = false)
    have hprod_split : ∏ j ∈ nbr, (1 - x j) = (1 - xA) ^ nbrA.card * (1 - xB) ^ nbrB.card := by
      have h1 : (∏ j ∈ nbr.filter (fun j => j.isLeft = true), (1 - x j)) *
          (∏ j ∈ nbr.filter (fun j => ¬ j.isLeft = true), (1 - x j)) =
          ∏ j ∈ nbr, (1 - x j) :=
        Finset.prod_filter_mul_prod_filter_not nbr (fun j => j.isLeft = true) (fun j => 1 - x j)
      rw [← h1]
      congr 1
      · calc
          ∏ j ∈ nbrA, (1 - x j) = ∏ _j ∈ nbrA, (1 - xA) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hL : j.isLeft = true := (Finset.mem_filter.mp hj).2
            cases j with
            | inl _ => rfl
            | inr _ => simp at hL
          _ = (1 - xA) ^ nbrA.card := Finset.prod_const _
      · have heq : nbr.filter (fun j => ¬ j.isLeft = true) = nbrB := by
          ext j; simp [nbrB]
        rw [heq]
        calc
          ∏ j ∈ nbrB, (1 - x j) = ∏ _j ∈ nbrB, (1 - xB) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hR : j.isLeft = false := (Finset.mem_filter.mp hj).2
            cases j with
            | inl _ => simp at hR
            | inr _ => rfl
          _ = (1 - xB) ^ nbrB.card := Finset.prod_const _
    have hnbrB_card : nbrB.card ≤ dB := by
      have hinj : nbrB.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard m).card := by
        refine Finset.card_le_card_of_injOn
          (fun j => match j with
            | Sum.inr T => T.1
            | Sum.inl _ => ∅)
          ?_ ?_
        · intro j hj
          have hR : j.isLeft = false := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
          cases j with
          | inl _ => simp at hR
          | inr T => exact Finset.mem_coe.mpr T.2
        · intro j₁ hj₁ j₂ hj₂ heq
          have hR₁ : j₁.isLeft = false := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
          have hR₂ : j₂.isLeft = false := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2
          cases j₁ with
          | inl _ => simp at hR₁
          | inr T₁ =>
            cases j₂ with
            | inl _ => simp at hR₂
            | inr T₂ =>
              exact congr_arg Sum.inr (Subtype.ext heq)
      simpa [dB, Finset.card_powersetCard, Fintype.card_fin] using hinj
    let U : Finset (Fin n) := match i with | Sum.inl S => S.1 | Sum.inr T => T.1
    have hdep_eq : dep i = edgesIn U := by
      cases i <;> rfl
    have hnbrA_card : nbrA.card ≤ Nat.choose U.card 2 * n ^ (p - 2) := by
      have hinj : nbrA.card ≤
          ((Finset.univ.powersetCard p).filter
            (fun S : Finset (Fin n) => ¬ Disjoint (edgesIn U) (edgesIn S))).card := by
        refine Finset.card_le_card_of_injOn
          (fun j => match j with
            | Sum.inl S => S.1
            | Sum.inr _ => ∅)
          ?_ ?_
        · intro j hj
          have hjf := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
          have hL : j.isLeft = true := hjf.2
          have hnd : ¬ Disjoint (dep i) (dep j) := (Finset.mem_filter.mp hjf.1).2.2
          cases j with
          | inr _ => simp at hL
          | inl S =>
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨S.2, by simpa [hdep_eq, dep] using hnd⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          have hL₁ : j₁.isLeft = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
          have hL₂ : j₂.isLeft = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2
          cases j₁ with
          | inr _ => simp at hL₁
          | inl S₁ =>
            cases j₂ with
            | inr _ => simp at hL₂
            | inl S₂ =>
              exact congr_arg Sum.inl (Subtype.ext heq)
      exact le_trans hinj (card_powersetCard_not_disjoint_edgesIn U)
    have h1xA_bounds : 0 ≤ 1 - xA ∧ 1 - xA ≤ 1 := ⟨by linarith, by linarith⟩
    have h1xB_bounds : 0 ≤ 1 - xB ∧ 1 - xB ≤ 1 := ⟨by linarith, by linarith⟩
    have hpowB : (1 - xB) ^ dB ≤ (1 - xB) ^ nbrB.card :=
      pow_le_pow_of_le_one h1xB_bounds.1 h1xB_bounds.2 hnbrB_card
    cases i with
    | inl S =>
      have hScard : S.1.card = p := (Finset.mem_powersetCard.mp S.2).2
      have hUcard : U.card = p := hScard
      have hnbrA_dAA : nbrA.card ≤ dAA := by simpa [dAA, hUcard] using hnbrA_card
      have hpowA : (1 - xA) ^ dAA ≤ (1 - xA) ^ nbrA.card :=
        pow_le_pow_of_le_one h1xA_bounds.1 h1xA_bounds.2 hnbrA_dAA
      have hprobA : prob r (ev (Sum.inl S)) = r ^ Nat.choose p 2 := by
        dsimp [ev]
        rw [prob_forall_eq, card_edgesIn, hScard]
        simp
      rw [hprobA]
      change r ^ Nat.choose p 2 ≤ xA * ∏ j ∈ nbr, (1 - x j)
      rw [hprod_split, ← mul_assoc]
      calc
        r ^ Nat.choose p 2 ≤ xA * (1 - xA) ^ dAA * (1 - xB) ^ dB := hcondA
        _ ≤ xA * (1 - xA) ^ nbrA.card * (1 - xB) ^ nbrB.card :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpowA hxA_nonneg) hpowB
              (pow_nonneg h1xB_bounds.1 _) (mul_nonneg hxA_nonneg (pow_nonneg h1xA_bounds.1 _))
    | inr T =>
      have hTcard : T.1.card = m := (Finset.mem_powersetCard.mp T.2).2
      have hUcard : U.card = m := hTcard
      have hnbrA_dBA : nbrA.card ≤ dBA := by simpa [dBA, hUcard] using hnbrA_card
      have hpowA : (1 - xA) ^ dBA ≤ (1 - xA) ^ nbrA.card :=
        pow_le_pow_of_le_one h1xA_bounds.1 h1xA_bounds.2 hnbrA_dBA
      have hprobB : prob r (ev (Sum.inr T)) = (1 - r) ^ Nat.choose m 2 := by
        dsimp [ev]
        rw [prob_forall_eq, card_edgesIn, hTcard]
        simp
      rw [hprobB]
      change (1 - r) ^ Nat.choose m 2 ≤ xB * ∏ j ∈ nbr, (1 - x j)
      rw [hprod_split, ← mul_assoc]
      calc
        (1 - r) ^ Nat.choose m 2 ≤ xB * (1 - xA) ^ dBA * (1 - xB) ^ dB := hcondB
        _ ≤ xB * (1 - xA) ^ nbrA.card * (1 - xB) ^ nbrB.card :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpowA hxB_nonneg) hpowB
              (pow_nonneg h1xB_bounds.1 _) (mul_nonneg hxB_nonneg (pow_nonneg h1xA_bounds.1 _))
  obtain ⟨ω, hω⟩ := asymmetric_lll r hr0 hr1 ev dep hdep x hx0 hx1 hlll
  refine ⟨graphOfBool ω, ?_, ?_⟩
  · rw [locallyDense_one_iff_compl_cliqueFree]
    intro S hS
    have hmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard p :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.2⟩
    refine hω (Sum.inl ⟨S, hmem⟩) ?_
    intro e he
    rcases e with ⟨e, hnd⟩
    refine Sym2.ind (fun u v hnd he => ?_) e hnd he
    have huv : u ≠ v := by simpa using hnd
    simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hu : u ∈ S := he u (by simp)
    have hv : v ∈ S := he v (by simp)
    have hnot_adj : ¬ (graphOfBool ω).Adj u v := (hS.1 hu hv huv).2
    cases hval : ω ⟨s(u, v), hnd⟩
    · exact absurd ⟨huv, hval⟩ hnot_adj
    · rfl
  · intro T hT
    have hmem : T ∈ (Finset.univ : Finset (Fin n)).powersetCard m :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT.2⟩
    refine hω (Sum.inr ⟨T, hmem⟩) ?_
    intro e he
    rcases e with ⟨e, hnd⟩
    refine Sym2.ind (fun u v hnd he => ?_) e hnd he
    have huv : u ≠ v := by simpa using hnd
    simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hu : u ∈ T := he u (by simp)
    have hv : v ∈ T := he v (by simp)
    obtain ⟨_, hval⟩ := hT.1 hu hv huv
    exact hval

private lemma exists_spencer_graph (p n : ℕ) (hp : 3 ≤ p) (hn : (257 * p ^ 2) ^ 4 ≤ n) :
    let r : ℝ := 1 / (4 * (p : ℝ) ^ 2) * (n : ℝ) ^ (-(2 : ℝ) / ((p : ℝ) + 1))
    let m : ℕ := Nat.ceil (16 / r * Real.log (n : ℝ))
    ∃ G : SimpleGraph (Fin n), LocallyDense p 1 G ∧ G.CliqueFree m := by
  obtain ⟨hr0, hr1, hxA0, hxA1, hxB0, hxB1, hA, hB⟩ := spencer_lll_params p n hp hn
  exact exists_graph_of_lll_params hr0 hr1 hxA0 hxA1 hxB0 hxB1 hA hB

private lemma upper_bound_ramsey (p : ℕ) (hp : 3 ≤ p) :
    c p 1 ≤ 2 / ((p : ℝ) + 1) := by
  have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  let h : ℕ → ℝ := fun n =>
    Real.log (128 * (p : ℝ) ^ 2) / Real.log (n : ℝ) +
    2 / ((p : ℝ) + 1) +
    2 / Real.sqrt (Real.log (n : ℝ))
  have hh_tendsto : Tendsto h atTop (nhds (2 / ((p : ℝ) + 1))) := by
    have h1 : Tendsto (fun n : ℕ => Real.log (128 * (p : ℝ) ^ 2) / Real.log (n : ℝ))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
    have h2 : Tendsto (fun _ : ℕ => 2 / ((p : ℝ) + 1)) atTop (nhds (2 / ((p : ℝ) + 1))) :=
      tendsto_const_nhds
    have h3 : Tendsto (fun n : ℕ => 2 / Real.sqrt (Real.log (n : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_log_natCast_atTop
    simpa [h] using (h1.add h2).add h3
  have hf_le_h : ∀ᶠ n in atTop, Real.log (H p 1 n) / Real.log (n : ℝ) ≤ h n := by
    filter_upwards [Filter.eventually_ge_atTop ((257 * p ^ 2) ^ 4)] with n hn
    have hn_large : 3 ≤ n := by
      have h9 : 9 ≤ p ^ 2 := by nlinarith
      have h1 : 257 * 9 ≤ 257 * p ^ 2 := by omega
      have h2 : (257 * 9) ^ 4 ≤ (257 * p ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogn_ge_one : 1 ≤ Real.log (n : ℝ) := by
      have he3 : Real.exp 1 ≤ (n : ℝ) := by
        have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_large
        linarith
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he3
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    let r : ℝ := 1 / (4 * (p : ℝ) ^ 2) * (n : ℝ) ^ (-(2 : ℝ) / ((p : ℝ) + 1))
    let m : ℕ := Nat.ceil (16 / r * Real.log (n : ℝ))
    obtain ⟨G, hld, hcf⟩ := exists_spencer_graph p n hp hn
    have hH_lt_m : H p 1 n < m := by
      by_contra hnot
      push Not at hnot
      exact H_spec p 1 n G hld (hcf.mono hnot)
    let X : ℝ := 64 * (p : ℝ) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / ((p : ℝ) + 1)) * Real.log (n : ℝ)
    have hX_eq : 16 / r * Real.log (n : ℝ) = X := by
      dsimp [r, X]
      have hneg : -(2 : ℝ) / ((p : ℝ) + 1) = -((2 : ℝ) / ((p : ℝ) + 1)) := by ring
      rw [hneg, Real.rpow_neg hn_pos.le]
      have hne1 : (4 * (p : ℝ) ^ 2) ≠ 0 := by positivity
      have hne2 : (n : ℝ) ^ ((2 : ℝ) / ((p : ℝ) + 1)) ≠ 0 :=
        (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp
      ring
    have hX_ge_one : 1 ≤ X := by
      dsimp [X]
      have hrpow_ge1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / ((p : ℝ) + 1)) :=
        Real.one_le_rpow hn1 (by positivity)
      have h64 : (1 : ℝ) ≤ 64 * (p : ℝ) ^ 2 := by nlinarith
      have hprod1 : 1 ≤ 64 * (p : ℝ) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / ((p : ℝ) + 1)) := by nlinarith
      nlinarith
    have hm_le_2X : (m : ℝ) ≤ 2 * X := by
      have hceil : (m : ℝ) < X + 1 := by
        dsimp [m]
        rw [hX_eq]
        exact Nat.ceil_lt_add_one (by linarith)
      linarith
    have hlogH_le : Real.log (H p 1 n : ℝ) ≤ Real.log (2 * X) := by
      rcases Nat.eq_zero_or_pos (H p 1 n) with h0 | hpos
      · simp only [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by linarith)
      · refine Real.log_le_log (by exact_mod_cast hpos) ?_
        have hHm : (H p 1 n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hH_lt_m.le
        linarith
    have h2X_eq : 2 * X =
        (128 * (p : ℝ) ^ 2) * (n : ℝ) ^ ((2 : ℝ) / ((p : ℝ) + 1)) * Real.log (n : ℝ) := by
      dsimp [X]; ring
    have hlog2X : Real.log (2 * X) =
        Real.log (128 * (p : ℝ) ^ 2) +
        (2 / ((p : ℝ) + 1)) * Real.log (n : ℝ) +
        Real.log (Real.log (n : ℝ)) := by
      rw [h2X_eq, Real.log_mul (by positivity) hlogn_pos.ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hn_pos _).ne',
        Real.log_rpow hn_pos]
    have hloglog : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) :=
      log_le_two_mul_sqrt hlogn_pos
    have hlogH_bd : Real.log (H p 1 n : ℝ) ≤
        Real.log (128 * (p : ℝ) ^ 2) +
        (2 / ((p : ℝ) + 1)) * Real.log (n : ℝ) +
        2 * Real.sqrt (Real.log (n : ℝ)) := by
      linarith [hlogH_le, hlog2X, hloglog]
    have hdiv := div_le_div_of_nonneg_right hlogH_bd hlogn_pos.le
    have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlogn_pos
    have hsqrt_div : 2 * Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ) =
        2 / Real.sqrt (Real.log (n : ℝ)) := by
      have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
        Real.mul_self_sqrt hlogn_pos.le
      rw [div_eq_div_iff hlogn_pos.ne' hsqrt_pos.ne']
      linarith [hsq]
    have hrhs : (Real.log (128 * (p : ℝ) ^ 2) +
        (2 / ((p : ℝ) + 1)) * Real.log (n : ℝ) +
        2 * Real.sqrt (Real.log (n : ℝ))) / Real.log (n : ℝ) = h n := by
      dsimp [h]
      rw [add_div, add_div, mul_div_cancel_right₀ _ hlogn_pos.ne', hsqrt_div]
    linarith [hdiv, hrhs]
  have hf_bdd : atTop.IsBoundedUnder (fun x1 x2 => x2 ≤ x1)
      (fun n : ℕ => Real.log (H p 1 n) / Real.log n) :=
    isBoundedUnder_ge_of_eventually_ge (m := 0)
      (Filter.Eventually.of_forall (log_H_div_log_nonneg p 1))
  have hh_cobdd : atTop.IsCoboundedUnder (fun x1 x2 => x2 ≤ x1) h := by
    refine isCoboundedUnder_ge_of_eventually_le
      (M := Real.log (128 * (p : ℝ) ^ 2) + 2 / ((p : ℝ) + 1) + 2) ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have he3 : Real.exp 1 ≤ (n : ℝ) := by
        have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he3
    have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hlogn_ge1
    have hlog128_nonneg : 0 ≤ Real.log (128 * (p : ℝ) ^ 2) :=
      Real.log_nonneg (by nlinarith)
    have hterm1 : Real.log (128 * (p : ℝ) ^ 2) / Real.log (n : ℝ) ≤
        Real.log (128 * (p : ℝ) ^ 2) :=
      div_le_self hlog128_nonneg hlogn_ge1
    have hterm3 : 2 / Real.sqrt (Real.log (n : ℝ)) ≤ 2 :=
      div_le_self (by norm_num) hsqrt_ge1
    dsimp [h]
    linarith
  calc
    c p 1 ≤ liminf h atTop := Filter.liminf_le_liminf hf_le_h hf_bdd hh_cobdd
    _ = 2 / ((p : ℝ) + 1) := hh_tendsto.liminf_eq

theorem erdos_667.variants.ramsey_bounds (p : ℕ) (hp : 3 ≤ p) :
    1 / ((p : ℝ) - 1) ≤ c p 1 ∧ c p 1 ≤ 2 / ((p : ℝ) + 1) :=
  ⟨lower_bound_ramsey p hp, upper_bound_ramsey p hp⟩

end Erdos667
