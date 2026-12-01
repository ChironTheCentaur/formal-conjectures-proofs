module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Tactic

@[expose] public section

namespace SimpleGraph

noncomputable def sizeRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { m | ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
    F.edgeSet.ncard = m ∧
    ∀ (R : SimpleGraph (Fin n)), R ≤ F →
      G.IsContained R ∨ H.IsContained (F \ R) }

end SimpleGraph

namespace Erdos560

open Filter SimpleGraph
open scoped Asymptotics

local notation "r̂(" n ")" =>
  sizeRamsey (completeBipartiteGraph (Fin n) (Fin n))
    (completeBipartiteGraph (Fin n) (Fin n))

section UpperBoundHelpers

/-- Discrete Jensen inequality for binomial coefficients:
if `x + y = 2 * h` and `1 ≤ n`, then `2 * h.choose n ≤ x.choose n + y.choose n`. -/
private lemma two_mul_choose_le_add {n h x y : ℕ} (hn : 1 ≤ n) (hxy : x + y = 2 * h) :
    2 * h.choose n ≤ x.choose n + y.choose n := by
  have aux : ∀ d, d ≤ h → 2 * h.choose n ≤ (h - d).choose n + (h + d).choose n := by
    intro d
    induction d with
    | zero =>
      intro _
      simp [two_mul]
    | succ d ih =>
      intro hd
      have h1 := ih (Nat.le_of_succ_le hd)
      have hsub : h - d = (h - (d + 1)) + 1 := by omega
      have hn' : (n - 1).succ = n := by omega
      have hL : (h - d).choose n = (h - (d + 1)).choose (n - 1) + (h - (d + 1)).choose n := by
        conv_lhs => rw [hsub, ← hn']
        rw [Nat.choose_succ_succ, hn']
      have hR : (h + (d + 1)).choose n = (h + d).choose (n - 1) + (h + d).choose n := by
        conv_lhs => rw [← Nat.add_assoc, ← hn']
        rw [Nat.choose_succ_succ, hn']
      have hmono : (h - (d + 1)).choose (n - 1) ≤ (h + d).choose (n - 1) :=
        Nat.choose_le_choose (n - 1) (by omega)
      omega
  rcases le_total x h with hx | hx
  · have hy : y = h + (h - x) := by omega
    have hxeq : x = h - (h - x) := by omega
    rw [hxeq, hy]
    exact aux (h - x) (Nat.sub_le h x)
  · have hyeq : y = h - (x - h) := by omega
    have hxeq : x = h + (x - h) := by omega
    rw [hxeq, hyeq, Nat.add_comm]
    exact aux (x - h) (by omega)

/-- Double-counting / Zarankiewicz step: in a graph `H` on `Fin a ⊕ Fin b`,
if the sum of `choose (deg_left v) n` over `v : Fin b` exceeds `(n - 1) * a.choose n`,
then `H` contains `K_{n,n}`. -/
private lemma exists_copy_of_sum_choose_gt {a b n : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b)) [DecidableRel H.Adj]
    (hsum : (n - 1) * a.choose n <
      ∑ v : Fin b, (Finset.univ.filter (fun u : Fin a => H.Adj (.inl u) (.inr v))).card.choose n) :
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained H := by
  let N : Fin b → Finset (Fin a) :=
    fun v => Finset.univ.filter (fun u : Fin a => H.Adj (.inl u) (.inr v))
  let P : Finset (Finset (Fin a)) := (Finset.univ : Finset (Fin a)).powersetCard n
  have hcardP : P.card = a.choose n := by
    simp [P]
  have hdouble : ∑ v : Fin b, (N v).card.choose n =
      ∑ S ∈ P, (Finset.univ.filter (fun v : Fin b => S ⊆ N v)).card := by
    calc
      ∑ v : Fin b, (N v).card.choose n
          = ∑ v : Fin b, ((N v).powersetCard n).card := by
            simp [Finset.card_powersetCard]
      _ = ∑ v : Fin b, ∑ S ∈ P, if S ⊆ N v then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.card_filter]
            congr 1
            ext S
            simp only [P, Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ,
              true_and]
            tauto
      _ = ∑ S ∈ P, ∑ v : Fin b, if S ⊆ N v then 1 else 0 := Finset.sum_comm
      _ = ∑ S ∈ P, (Finset.univ.filter (fun v : Fin b => S ⊆ N v)).card := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.card_filter]
  have hex : ∃ S ∈ P, n ≤ (Finset.univ.filter (fun v : Fin b => S ⊆ N v)).card := by
    by_contra h
    push Not at h
    have hle : ∑ S ∈ P, (Finset.univ.filter (fun v : Fin b => S ⊆ N v)).card ≤
        ∑ _S ∈ P, (n - 1) := by
      refine Finset.sum_le_sum fun S hS => ?_
      have := h S hS
      omega
    rw [Finset.sum_const, smul_eq_mul, hcardP, mul_comm] at hle
    change (n - 1) * a.choose n < ∑ v : Fin b, (N v).card.choose n at hsum
    rw [hdouble] at hsum
    omega
  obtain ⟨S, hSP, hTcard⟩ := hex
  have hScard : S.card = n := (Finset.mem_powersetCard.mp hSP).2
  obtain ⟨T, hTsub, hTlen⟩ := Finset.exists_subset_card_eq hTcard
  rw [completeBipartiteGraph_isContained_iff]
  refine ⟨S.map ⟨Sum.inl, Sum.inl_injective⟩, T.map ⟨Sum.inr, Sum.inr_injective⟩,
    by simp [hScard], by simp [hTlen], ?_⟩
  intro x hx y hy
  simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
  obtain ⟨u, huS, rfl⟩ := hx
  obtain ⟨v, hvT, rfl⟩ := hy
  have hvfilt := Finset.mem_filter.mp (hTsub hvT)
  have huN := hvfilt.2 huS
  exact (Finset.mem_filter.mp huN).2

/-- Bipartite Ramsey witness: if `1 ≤ n` and `(n - 1) * (2 * h).choose n < b * h.choose n`,
then `2 * h * b` belongs to the `sizeRamsey` witness set for `K_{n,n}`. -/
private lemma sizeRamsey_witness {n h b : ℕ} (hn : 1 ≤ n)
    (hb : (n - 1) * (2 * h).choose n < b * h.choose n) :
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.edgeSet.ncard = 2 * h * b ∧
      ∀ (R : SimpleGraph (Fin N)), R ≤ F →
        (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∨
        (completeBipartiteGraph (Fin n) (Fin n)).IsContained (F \ R) := by
  classical
  let a := 2 * h
  let K : SimpleGraph (Fin a ⊕ Fin b) := completeBipartiteGraph (Fin a) (Fin b)
  let e : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  let F : SimpleGraph (Fin (a + b)) := K.comap e.symm
  refine ⟨a + b, F, ?_, ?_⟩
  · have hncard : F.edgeSet.ncard = K.edgeSet.ncard := by
      have hbij : F.edgeSet = Sym2.map e '' K.edgeSet := by
        ext s
        induction s using Sym2.ind with
        | _ x y =>
          simp only [Set.mem_image, mem_edgeSet]
          constructor
          · intro hxy
            refine ⟨s(e.symm x, e.symm y), ?_, ?_⟩
            · simpa [F] using hxy
            · simp
          · rintro ⟨t, ht, hteq⟩
            induction t using Sym2.ind with
            | _ u v =>
              have hFadj : F.Adj (e u) (e v) := by
                simpa [F] using ht
              have hmem : s(e u, e v) ∈ F.edgeSet := hFadj
              have hteq' : s(e u, e v) = s(x, y) := hteq
              rwa [hteq'] at hmem
      rw [hbij, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
    rw [hncard, Set.ncard, encard_edgeSet_completeBipartiteGraph]
    simp [a]
  · intro R _hRF
    let R' : SimpleGraph (Fin a ⊕ Fin b) := R.comap e
    let B' : SimpleGraph (Fin a ⊕ Fin b) := (F \ R).comap e
    have hIsoR : R' ≃g R :=
      { toEquiv := e
        map_rel_iff' := by intro x y; simp [R'] }
    have hIsoB : B' ≃g (F \ R) :=
      { toEquiv := e
        map_rel_iff' := by intro x y; simp [B'] }
    have hdeg : ∀ v : Fin b,
        (Finset.univ.filter (fun u : Fin a => R'.Adj (.inl u) (.inr v))).card +
        (Finset.univ.filter (fun u : Fin a => B'.Adj (.inl u) (.inr v))).card = 2 * h := by
      intro v
      have hpart :
          (Finset.univ.filter (fun u : Fin a => B'.Adj (.inl u) (.inr v))) =
          (Finset.univ.filter (fun u : Fin a => ¬ R'.Adj (.inl u) (.inr v))) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B', R', SimpleGraph.comap_adj,
          SimpleGraph.sdiff_adj]
        have hFuv : F.Adj (e (.inl u)) (e (.inr v)) := by
          simp [F, K]
        tauto
      rw [hpart, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hsum : 2 * (b * h.choose n) ≤
        (∑ v : Fin b, (Finset.univ.filter (fun u : Fin a => R'.Adj (.inl u) (.inr v))).card.choose n) +
        (∑ v : Fin b, (Finset.univ.filter (fun u : Fin a => B'.Adj (.inl u) (.inr v))).card.choose n) := by
      rw [← Finset.sum_add_distrib]
      calc
        2 * (b * h.choose n) = ∑ _v : Fin b, (2 * h.choose n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
        _ ≤ ∑ v : Fin b,
            ((Finset.univ.filter (fun u : Fin a => R'.Adj (.inl u) (.inr v))).card.choose n +
             (Finset.univ.filter (fun u : Fin a => B'.Adj (.inl u) (.inr v))).card.choose n) := by
          refine Finset.sum_le_sum fun v _ => ?_
          exact two_mul_choose_le_add hn (hdeg v)
    have hgt : 2 * ((n - 1) * a.choose n) <
        (∑ v : Fin b, (Finset.univ.filter (fun u : Fin a => R'.Adj (.inl u) (.inr v))).card.choose n) +
        (∑ v : Fin b, (Finset.univ.filter (fun u : Fin a => B'.Adj (.inl u) (.inr v))).card.choose n) := by
      have hlt : 2 * ((n - 1) * a.choose n) < 2 * (b * h.choose n) := by
        dsimp [a]
        exact Nat.mul_lt_mul_of_pos_left hb (by norm_num)
      exact lt_of_lt_of_le hlt hsum
    by_cases hred : (n - 1) * a.choose n <
        ∑ v : Fin b, (Finset.univ.filter (fun u : Fin a => R'.Adj (.inl u) (.inr v))).card.choose n
    · left
      have hcopy := exists_copy_of_sum_choose_gt R' hred
      exact hcopy.trans ⟨hIsoR.toCopy⟩
    · right
      have hblue : (n - 1) * a.choose n <
          ∑ v : Fin b, (Finset.univ.filter (fun u : Fin a => B'.Adj (.inl u) (.inr v))).card.choose n := by
        omega
      have hcopy := exists_copy_of_sum_choose_gt B' hblue
      exact hcopy.trans ⟨hIsoB.toCopy⟩

private lemma sizeRamsey_le_of_witness {n h b : ℕ} (hn : 1 ≤ n)
    (hb : (n - 1) * (2 * h).choose n < b * h.choose n) :
    r̂(n) ≤ 2 * h * b := by
  exact Nat.sInf_le (sizeRamsey_witness hn hb)

/-- Exact finite verification for `1 ≤ n ≤ 28` using `descFactorial` (fast in kernel). -/
private lemma small_upper_check :
    ∀ n ∈ Finset.Icc 1 28,
      let h := n * n / 4 + n
      2 * (2 * h * (((n - 1) * (2 * h).descFactorial n) / (h.descFactorial n) + 1)) <
        3 * n ^ 3 * 2 ^ n := by
  decide

/-- Ratio bound: for `n ≥ 1` and `h = n * n / 4 + n`,
`((2 * h).choose n : ℝ) / (h.choose n : ℝ) ≤ 2 ^ n * Real.exp 1`. -/
private lemma choose_ratio_le_two_pow_mul_exp {n : ℕ} (hn : 1 ≤ n) :
    let h := n * n / 4 + n
    (((2 * h).choose n : ℝ) / (h.choose n : ℝ)) ≤ (2 : ℝ) ^ n * Real.exp 1 := by
  intro h
  have hh : n ≤ h := by omega
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hratio : (((2 * h).choose n : ℝ) / (h.choose n : ℝ)) =
      ∏ i ∈ Finset.range n, (((2 * h : ℝ) - (i : ℝ)) / ((h : ℝ) - (i : ℝ))) := by
    have h1 : (((2 * h).descFactorial n : ℝ)) = (n.factorial : ℝ) * ((2 * h).choose n : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (2 * h) n
    have h2 : ((h.descFactorial n : ℝ)) = (n.factorial : ℝ) * (h.choose n : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose h n
    have h3 : (((2 * h).choose n : ℝ) / (h.choose n : ℝ)) =
        (((2 * h).descFactorial n : ℝ) / (h.descFactorial n : ℝ)) := by
      rw [h1, h2, mul_div_mul_left _ _ hfac_pos.ne']
    rw [h3, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have hle1 : i ≤ 2 * h := by omega
    have hle2 : i ≤ h := by omega
    rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
    push_cast
    rfl
  rw [hratio]
  have hprod_eq : ∏ i ∈ Finset.range n, (((2 * h : ℝ) - (i : ℝ)) / ((h : ℝ) - (i : ℝ))) =
      (2 : ℝ) ^ n * ∏ i ∈ Finset.range n, (1 + (i : ℝ) / (2 * ((h : ℝ) - (i : ℝ)))) := by
    have h2pow : (2 : ℝ) ^ n = ∏ _i ∈ Finset.range n, (2 : ℝ) := by
      simp
    rw [h2pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have hden : (0 : ℝ) < (h : ℝ) - (i : ℝ) := by
      have : (i : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : i < h)
      linarith
    field_simp
    ring
  rw [hprod_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ∏ i ∈ Finset.range n, (1 + (i : ℝ) / (2 * ((h : ℝ) - (i : ℝ))))
        ≤ ∏ i ∈ Finset.range n, Real.exp ((i : ℝ) / (2 * ((h : ℝ) - (i : ℝ)))) := by
          refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i _ => ?_)
          · have hi' : i < n := Finset.mem_range.mp hi
            have hden : (0 : ℝ) < (h : ℝ) - (i : ℝ) := by
              have : (i : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : i < h)
              linarith
            positivity
          · linarith [Real.add_one_le_exp ((i : ℝ) / (2 * ((h : ℝ) - (i : ℝ))))]
    _ = Real.exp (∑ i ∈ Finset.range n, (i : ℝ) / (2 * ((h : ℝ) - (i : ℝ)))) := by
          rw [Real.exp_sum]
    _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have hhn1_pos : (0 : ℝ) < (h - n + 1 : ℕ) := by
            have : 1 ≤ h - n + 1 := by omega
            exact_mod_cast this
          have hsum_le : ∑ i ∈ Finset.range n, (i : ℝ) / (2 * ((h : ℝ) - (i : ℝ))) ≤
              ∑ i ∈ Finset.range n, (i : ℝ) / (2 * ((h - n + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i < n := Finset.mem_range.mp hi
            have hcmp : ((h - n + 1 : ℕ) : ℝ) ≤ (h : ℝ) - (i : ℝ) := by
              have hnat : h - n + 1 + i ≤ h := by omega
              have hcast : ((h - n + 1 : ℕ) : ℝ) + (i : ℝ) ≤ (h : ℝ) := by exact_mod_cast hnat
              linarith
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg i) (by positivity) (by linarith)
          refine hsum_le.trans ?_
          rw [← Finset.sum_div]
          have hsum_range : (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
            have hnat : 2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
              rw [mul_comm, Finset.sum_range_id_mul_two]
            have hcast : ((2 * ∑ i ∈ Finset.range n, i : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
              exact_mod_cast hnat
            push_cast at hcast
            rw [Nat.cast_sub hn, Nat.cast_one] at hcast
            linarith
          rw [hsum_range]
          have h4 : (n : ℝ) * (n : ℝ) ≤ 4 * ((h - n + 1 : ℕ) : ℝ) := by
            have hnat : n * n ≤ 4 * (h - n + 1) := by
              dsimp [h]
              omega
            exact_mod_cast hnat
          rw [div_le_one (by positivity)]
          have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith

end UpperBoundHelpers

section LowerBoundHelpers

open scoped Classical

/-- For `n ≥ 6`, `4 * n < 4 ^ n`. -/
private lemma four_mul_lt_four_pow {n : ℕ} (hn : 6 ≤ n) : 4 * n < 4 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 4 ≤ 4 ^ k := by
      calc
        4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc
      4 * (k + 1) = 4 * k + 4 := by ring
      _ < 4 ^ k + 4 ^ k := by omega
      _ ≤ 4 * 4 ^ k := by omega
      _ = 4 ^ (k + 1) := by ring

/-- Counting ordered copies of `K_{n,n}` in a graph `F` on `Fin N` with `m` edges:
`C.card * (n!)^2 ≤ 2 * n * (2 * m)^n`. -/
private lemma card_ordered_copies_mul_factorial_sq_le {N n : ℕ} (hn : 1 ≤ n)
    (F : SimpleGraph (Fin N)) :
    let C :=
      (((Finset.univ : Finset (Fin N)).powersetCard n) ×ˢ
        ((Finset.univ : Finset (Fin N)).powersetCard n)).filter
        (fun p => F.IsCompleteBetween (p.1 : Set (Fin N)) (p.2 : Set (Fin N)))
    C.card * (n.factorial) ^ 2 ≤ 2 * n * (2 * F.edgeFinset.card) ^ n := by
  intro C
  let m := F.edgeFinset.card
  let C_left : Fin N → Finset (Finset (Fin N) × Finset (Fin N)) := fun v =>
    C.filter (fun p => v ∈ p.1 ∧ ∀ u ∈ p.1 ∪ p.2, F.degree v ≤ F.degree u)
  let C_right : Fin N → Finset (Finset (Fin N) × Finset (Fin N)) := fun v =>
    C.filter (fun p => v ∈ p.2 ∧ ∀ u ∈ p.1 ∪ p.2, F.degree v ≤ F.degree u)
  have hsymm : ∀ v : Fin N, (C_right v).card = (C_left v).card := by
    intro v
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [C_right, C_left, C, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨⟨h1, h2⟩, hcomp⟩, hv2, hmin⟩
      refine ⟨⟨⟨h2, h1⟩, hcomp.symm⟩, hv2, fun u hu => hmin u ?_⟩
      rwa [Finset.union_comm] at hu
    · intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.2 hpq.1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [C_right, C_left, C, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and] at hq ⊢
      rcases hq with ⟨⟨⟨h1, h2⟩, hcomp⟩, hv1, hmin⟩
      refine ⟨⟨⟨h2, h1⟩, hcomp.symm⟩, hv1, fun u hu => hmin u ?_⟩
      rwa [Finset.union_comm] at hu
  have hcover : C ⊆ Finset.univ.biUnion (fun v => C_left v ∪ C_right v) := by
    intro p hp
    have hp1card : p.1.card = n := by
      simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hp
      exact hp.1.1.2
    have hne : (p.1 ∪ p.2).Nonempty := by
      have hp1ne : p.1.Nonempty := Finset.card_pos.mp (by omega)
      exact hp1ne.mono Finset.subset_union_left
    obtain ⟨v, hvmem, hvmin⟩ := Finset.exists_min_image (p.1 ∪ p.2) (fun u => F.degree u) hne
    rw [Finset.mem_biUnion]
    refine ⟨v, Finset.mem_univ v, ?_⟩
    rw [Finset.mem_union]
    rcases Finset.mem_union.mp hvmem with hv1 | hv2
    · left
      exact Finset.mem_filter.mpr ⟨hp, hv1, hvmin⟩
    · right
      exact Finset.mem_filter.mpr ⟨hp, hv2, hvmin⟩
  have hC_le : C.card ≤ 2 * ∑ v : Fin N, (C_left v).card := by
    calc
      C.card ≤ (Finset.univ.biUnion (fun v => C_left v ∪ C_right v)).card :=
        Finset.card_le_card hcover
      _ ≤ ∑ v : Fin N, (C_left v ∪ C_right v).card := Finset.card_biUnion_le
      _ ≤ ∑ v : Fin N, ((C_left v).card + (C_right v).card) :=
        Finset.sum_le_sum fun v _ => Finset.card_union_le _ _
      _ = ∑ v : Fin N, (2 * (C_left v).card) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hsymm v, two_mul]
      _ = 2 * ∑ v : Fin N, (C_left v).card := by rw [← Finset.mul_sum]
  have hleft_bound : ∀ v : Fin N,
      (C_left v).card * ((n - 1).factorial * n.factorial) ≤
        F.degree v * (2 * m) ^ (n - 1) := by
    intro v
    let Hv : Finset (Fin N) := Finset.univ.filter (fun u : Fin N => F.degree v ≤ F.degree u)
    have hcard_left : (C_left v).card ≤ Hv.card.choose (n - 1) * (F.degree v).choose n := by
      have hinj : (C_left v).card ≤
          ((Hv.powersetCard (n - 1)) ×ˢ ((F.neighborFinset v).powersetCard n)).card := by
        refine Finset.card_le_card_of_injOn (fun p => (p.1.erase v, p.2)) ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, C_left, C, Finset.mem_filter, Finset.mem_product,
            Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
          rcases hp with ⟨⟨⟨h1, h2⟩, hcomp⟩, hv1, hmin⟩
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard]
          refine ⟨⟨?_, ?_⟩, ⟨?_, h2⟩⟩
          · intro u hu
            have hu1 : u ∈ p.1 := Finset.mem_of_mem_erase hu
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ u, hmin u (Finset.mem_union_left _ hu1)⟩
          · rw [Finset.card_erase_of_mem hv1, h1]
          · intro b hb
            rw [SimpleGraph.mem_neighborFinset]
            exact hcomp hv1 hb
        · intro p hp q hq hpq
          simp only [Finset.mem_coe, C_left, Finset.mem_filter] at hp hq
          simp only [Prod.mk.injEq] at hpq
          refine Prod.ext ?_ hpq.2
          have h1 : insert v (p.1.erase v) = p.1 := Finset.insert_erase hp.2.1
          have h2 : insert v (q.1.erase v) = q.1 := Finset.insert_erase hq.2.1
          rw [← h1, ← h2, hpq.1]
      simpa [Finset.card_product, Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
        using hinj
    have hmarkov : Hv.card * F.degree v ≤ 2 * m := by
      calc
        Hv.card * F.degree v = ∑ _u ∈ Hv, F.degree v := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ Hv, F.degree u := by
          refine Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
        _ ≤ ∑ u : Fin N, F.degree u :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = 2 * m := F.sum_degrees_eq_twice_card_edges
    have hpow : Hv.card ^ (n - 1) * (F.degree v) ^ n =
        F.degree v * (Hv.card * F.degree v) ^ (n - 1) := by
      have hdn : (F.degree v) ^ n = F.degree v * (F.degree v) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      rw [hdn, mul_pow]
      ring
    calc
      (C_left v).card * ((n - 1).factorial * n.factorial)
          ≤ (Hv.card.choose (n - 1) * (F.degree v).choose n) *
              ((n - 1).factorial * n.factorial) :=
            Nat.mul_le_mul_right _ hcard_left
      _ = ((n - 1).factorial * Hv.card.choose (n - 1)) *
            (n.factorial * (F.degree v).choose n) := by ring
      _ = Hv.card.descFactorial (n - 1) * (F.degree v).descFactorial n := by
            rw [← Nat.descFactorial_eq_factorial_mul_choose,
                ← Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ Hv.card ^ (n - 1) * (F.degree v) ^ n :=
            Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (Nat.descFactorial_le_pow _ _)
      _ = F.degree v * (Hv.card * F.degree v) ^ (n - 1) := hpow
      _ ≤ F.degree v * (2 * m) ^ (n - 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmarkov _)
  have hsum_left : (∑ v : Fin N, (C_left v).card) * ((n - 1).factorial * n.factorial) ≤
      (2 * m) ^ n := by
    calc
      (∑ v : Fin N, (C_left v).card) * ((n - 1).factorial * n.factorial)
          = ∑ v : Fin N, (C_left v).card * ((n - 1).factorial * n.factorial) := by
            rw [Finset.sum_mul]
      _ ≤ ∑ v : Fin N, F.degree v * (2 * m) ^ (n - 1) :=
            Finset.sum_le_sum fun v _ => hleft_bound v
      _ = (∑ v : Fin N, F.degree v) * (2 * m) ^ (n - 1) := by rw [← Finset.sum_mul]
      _ = (2 * m) * (2 * m) ^ (n - 1) := by rw [F.sum_degrees_eq_twice_card_edges]
      _ = (2 * m) ^ n := by
            conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hfac : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
  calc
    C.card * (n.factorial) ^ 2
        = n * (C.card * ((n - 1).factorial * n.factorial)) := by
          rw [sq, ← hfac]; ring
    _ ≤ n * ((2 * ∑ v : Fin N, (C_left v).card) * ((n - 1).factorial * n.factorial)) :=
          Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ hC_le)
    _ = 2 * n * ((∑ v : Fin N, (C_left v).card) * ((n - 1).factorial * n.factorial)) := by ring
    _ ≤ 2 * n * (2 * m) ^ n := Nat.mul_le_mul_left (2 * n) hsum_left

/-- Analytic step for lower bound: if `6 ≤ n`, `Ccard * (n!)^2 ≤ 2 * n * (2 * m)^n`, and
`(m : ℝ) ≤ (1 / 60) * n^2 * 2^n`, then `2 * Ccard < 2 ^ (n ^ 2)`. -/
private lemma two_mul_copies_lt_two_pow_sq {n m Ccard : ℕ} (hn : 6 ≤ n)
    (hm : (m : ℝ) ≤ (1 / 60 : ℝ) * (n : ℝ) ^ 2 * 2 ^ n)
    (hC : Ccard * (n.factorial) ^ 2 ≤ 2 * n * (2 * m) ^ n) :
    2 * Ccard < 2 ^ (n ^ 2) := by
  have hC_real : (Ccard : ℝ) * (n.factorial : ℝ) ^ 2 ≤ 2 * (n : ℝ) * (2 * (m : ℝ)) ^ n := by
    exact_mod_cast hC
  have h2m : 2 * (m : ℝ) ≤ (1 / 30 : ℝ) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by linarith
  have h2m_pow : (2 * (m : ℝ)) ^ n ≤
      (1 / 30 : ℝ) ^ n * (n : ℝ) ^ (2 * n) * (2 : ℝ) ^ (n ^ 2) := by
    calc
      (2 * (m : ℝ)) ^ n
          ≤ ((1 / 30 : ℝ) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) ^ n :=
            pow_le_pow_left₀ (by positivity) h2m n
      _ = (1 / 30 : ℝ) ^ n * ((n : ℝ) ^ 2) ^ n * ((2 : ℝ) ^ n) ^ n := by
            rw [mul_pow, mul_pow]
      _ = (1 / 30 : ℝ) ^ n * (n : ℝ) ^ (2 * n) * (2 : ℝ) ^ (n ^ 2) := by
            rw [← pow_mul, ← pow_mul, sq]
  have hstirling : (n : ℝ) ^ (2 * n) ≤ ((Real.exp 1) ^ 2) ^ n * (n.factorial : ℝ) ^ 2 := by
    have h1 : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
      Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
    have h2 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [h2] at h1
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have h3 : (n : ℝ) ^ n ≤ (Real.exp 1) ^ n * (n.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp h1
    have h4 : ((n : ℝ) ^ n) ^ 2 ≤ ((Real.exp 1) ^ n * (n.factorial : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    calc
      (n : ℝ) ^ (2 * n) = ((n : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ ((Real.exp 1) ^ n * (n.factorial : ℝ)) ^ 2 := h4
      _ = ((Real.exp 1) ^ 2) ^ n * (n.factorial : ℝ) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
  have hfac_sq_pos : (0 : ℝ) < (n.factorial : ℝ) ^ 2 := by positivity
  have hC_bound : (Ccard : ℝ) ≤
      2 * (n : ℝ) * ((Real.exp 1) ^ 2 / 30) ^ n * (2 : ℝ) ^ (n ^ 2) := by
    have hmul : (Ccard : ℝ) * (n.factorial : ℝ) ^ 2 ≤
        (2 * (n : ℝ) * ((Real.exp 1) ^ 2 / 30) ^ n * (2 : ℝ) ^ (n ^ 2)) *
          (n.factorial : ℝ) ^ 2 := by
      calc
        (Ccard : ℝ) * (n.factorial : ℝ) ^ 2
            ≤ 2 * (n : ℝ) * (2 * (m : ℝ)) ^ n := hC_real
        _ ≤ 2 * (n : ℝ) * ((1 / 30 : ℝ) ^ n * (n : ℝ) ^ (2 * n) * (2 : ℝ) ^ (n ^ 2)) :=
            mul_le_mul_of_nonneg_left h2m_pow (by positivity)
        _ ≤ 2 * (n : ℝ) * ((1 / 30 : ℝ) ^ n *
              (((Real.exp 1) ^ 2) ^ n * (n.factorial : ℝ) ^ 2) * (2 : ℝ) ^ (n ^ 2)) := by
            gcongr
        _ = (2 * (n : ℝ) * ((Real.exp 1) ^ 2 / 30) ^ n * (2 : ℝ) ^ (n ^ 2)) *
              (n.factorial : ℝ) ^ 2 := by
            rw [div_pow, div_pow, one_pow]
            ring
    exact le_of_mul_le_mul_right hmul hfac_sq_pos
  have hexp_sq : (Real.exp 1) ^ 2 / 30 ≤ 1 / 4 := by
    have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : (Real.exp 1) ^ 2 < 2.72 ^ 2 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    linarith
  have hsmall : 4 * (n : ℝ) * ((Real.exp 1) ^ 2 / 30) ^ n < 1 := by
    have hpow : ((Real.exp 1) ^ 2 / 30) ^ n ≤ (1 / 4 : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) hexp_sq n
    have h4n : (4 * (n : ℝ)) < (4 : ℝ) ^ n := by
      exact_mod_cast four_mul_lt_four_pow hn
    calc
      4 * (n : ℝ) * ((Real.exp 1) ^ 2 / 30) ^ n
          ≤ 4 * (n : ℝ) * (1 / 4 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
      _ < (4 : ℝ) ^ n * (1 / 4 : ℝ) ^ n :=
            mul_lt_mul_of_pos_right h4n (by positivity)
      _ = 1 := by
            rw [← mul_pow]
            norm_num
  have hfinal_real : (2 * Ccard : ℝ) < (2 : ℝ) ^ (n ^ 2) := by
    calc
      (2 * Ccard : ℝ) ≤ 2 * (2 * (n : ℝ) * ((Real.exp 1) ^ 2 / 30) ^ n * (2 : ℝ) ^ (n ^ 2)) :=
            mul_le_mul_of_nonneg_left hC_bound (by norm_num)
      _ = (4 * (n : ℝ) * ((Real.exp 1) ^ 2 / 30) ^ n) * (2 : ℝ) ^ (n ^ 2) := by ring
      _ < 1 * (2 : ℝ) ^ (n ^ 2) :=
            mul_lt_mul_of_pos_right hsmall (by positivity)
      _ = (2 : ℝ) ^ (n ^ 2) := one_mul _
  exact_mod_cast hfinal_real

/-- Existence of a monochromatic-`K_{n,n}`-free 2-coloring of any graph `F` on `Fin N`
with `(F.edgeFinset.card : ℝ) ≤ (1 / 60) * n^2 * 2^n` for `n ≥ 6`. -/
private lemma exists_good_coloring {N n : ℕ} (hn : 6 ≤ n)
    (F : SimpleGraph (Fin N))
    (hm : (F.edgeFinset.card : ℝ) ≤ (1 / 60 : ℝ) * (n : ℝ) ^ 2 * 2 ^ n) :
    ∃ R : SimpleGraph (Fin N), R ≤ F ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (F \ R) := by
  let E := F.edgeFinset
  let m := E.card
  let C :=
    (((Finset.univ : Finset (Fin N)).powersetCard n) ×ˢ
      ((Finset.univ : Finset (Fin N)).powersetCard n)).filter
      (fun p => F.IsCompleteBetween (p.1 : Set (Fin N)) (p.2 : Set (Fin N)))
  by_cases hCempty : C = ∅
  · refine ⟨⊥, bot_le, ?_, ?_⟩
    · intro hR
      rw [completeBipartiteGraph_isContained_iff] at hR
      obtain ⟨A, B, hA, hB, hcomp⟩ := hR
      have hmem : (A, B) ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        exact ⟨⟨by simpa using hA, by simpa using hB⟩,
          fun a ha b hb => False.elim (hcomp ha hb)⟩
      rw [hCempty] at hmem
      exact Finset.notMem_empty _ hmem
    · intro hB
      rw [completeBipartiteGraph_isContained_iff] at hB
      obtain ⟨A, B, hA, hBcard, hcomp⟩ := hB
      have hmem : (A, B) ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        exact ⟨⟨by simpa using hA, by simpa using hBcard⟩,
          fun a ha b hb => (hcomp ha hb).1⟩
      rw [hCempty] at hmem
      exact Finset.notMem_empty _ hmem
  · have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCempty
    let edges : Finset (Fin N) × Finset (Fin N) → Finset (Sym2 (Fin N)) :=
      fun p => (p.1 ×ˢ p.2).image (fun q => s(q.1, q.2))
    have hedges_sub : ∀ p ∈ C, edges p ⊆ E := by
      intro p hp e he
      simp only [edges, Finset.mem_image, Finset.mem_product] at he
      obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := he
      simp only [C, Finset.mem_filter] at hp
      rw [SimpleGraph.mem_edgeFinset]
      exact hp.2 ha hb
    have hedges_card : ∀ p ∈ C, (edges p).card = n ^ 2 := by
      intro p hp
      simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, hcomp⟩
      have hdisj : Disjoint (p.1 : Set (Fin N)) (p.2 : Set (Fin N)) := hcomp.disjoint
      have hinj : Set.InjOn (fun q : Fin N × Fin N => s(q.1, q.2)) (p.1 ×ˢ p.2 : Set _) := by
        intro q₁ hq₁ q₂ hq₂ hqeq
        simp only [Set.mem_prod, Finset.mem_coe] at hq₁ hq₂
        rw [Sym2.eq_iff] at hqeq
        rcases hqeq with ⟨h11, h22⟩ | ⟨h12, h21⟩
        · exact Prod.ext h11 h22
        · exfalso
          exact Set.disjoint_left.mp hdisj hq₁.1 (h12 ▸ hq₂.2)
      dsimp [edges]
      rw [Finset.card_image_of_injOn (by simpa using hinj), Finset.card_product, h1, h2, sq]
    obtain ⟨p₀, hp₀⟩ := hCne
    have hnsq_le_m : n ^ 2 ≤ m := by
      rw [← hedges_card p₀ hp₀]
      exact Finset.card_le_card (hedges_sub p₀ hp₀)
    let BadRed : Finset (Fin N) × Finset (Fin N) → Finset (Finset (Sym2 (Fin N))) :=
      fun p => E.powerset.filter (fun T => edges p ⊆ T)
    let BadBlue : Finset (Fin N) × Finset (Fin N) → Finset (Finset (Sym2 (Fin N))) :=
      fun p => E.powerset.filter (fun T => Disjoint (edges p) T)
    have hBadRed_card : ∀ p ∈ C, (BadRed p).card ≤ 2 ^ (m - n ^ 2) := by
      intro p hp
      have hsub : BadRed p ⊆ (E \ edges p).powerset.image (fun T' => T' ∪ edges p) := by
        intro T hT
        simp only [BadRed, Finset.mem_filter, Finset.mem_powerset] at hT
        rw [Finset.mem_image]
        refine ⟨T \ edges p, ?_, Finset.sdiff_union_of_subset hT.2⟩
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff hT.1 (Finset.Subset.refl _)
      calc
        (BadRed p).card ≤ ((E \ edges p).powerset.image (fun T' => T' ∪ edges p)).card :=
          Finset.card_le_card hsub
        _ ≤ (E \ edges p).powerset.card := Finset.card_image_le
        _ = 2 ^ (E \ edges p).card := Finset.card_powerset _
        _ = 2 ^ (m - n ^ 2) := by
          rw [Finset.card_sdiff_of_subset (hedges_sub p hp), hedges_card p hp]
    have hBadBlue_card : ∀ p ∈ C, (BadBlue p).card ≤ 2 ^ (m - n ^ 2) := by
      intro p hp
      have hsub : BadBlue p ⊆ (E \ edges p).powerset := by
        intro T hT
        simp only [BadBlue, Finset.mem_filter, Finset.mem_powerset] at hT
        rw [Finset.mem_powerset, Finset.subset_sdiff]
        exact ⟨hT.1, hT.2.symm⟩
      calc
        (BadBlue p).card ≤ (E \ edges p).powerset.card := Finset.card_le_card hsub
        _ = 2 ^ (E \ edges p).card := Finset.card_powerset _
        _ = 2 ^ (m - n ^ 2) := by
          rw [Finset.card_sdiff_of_subset (hedges_sub p hp), hedges_card p hp]
    let Bad := C.biUnion (fun p => BadRed p ∪ BadBlue p)
    have hC_bound := card_ordered_copies_mul_factorial_sq_le (by omega : 1 ≤ n) F
    have h2C_lt : 2 * C.card < 2 ^ (n ^ 2) :=
      two_mul_copies_lt_two_pow_sq hn hm hC_bound
    have hBad_lt : Bad.card < E.powerset.card := by
      calc
        Bad.card ≤ ∑ p ∈ C, (BadRed p ∪ BadBlue p).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ C, ((BadRed p).card + (BadBlue p).card) :=
          Finset.sum_le_sum fun p _ => Finset.card_union_le _ _
        _ ≤ ∑ _p ∈ C, (2 ^ (m - n ^ 2) + 2 ^ (m - n ^ 2)) :=
          Finset.sum_le_sum fun p hp => Nat.add_le_add (hBadRed_card p hp) (hBadBlue_card p hp)
        _ = (2 * C.card) * 2 ^ (m - n ^ 2) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
        _ < 2 ^ (n ^ 2) * 2 ^ (m - n ^ 2) :=
          Nat.mul_lt_mul_of_pos_right h2C_lt (by positivity)
        _ = 2 ^ m := by
          rw [← pow_add, Nat.add_sub_of_le hnsq_le_m]
        _ = E.powerset.card := (Finset.card_powerset E).symm
    have hexT : ∃ T ∈ E.powerset, T ∉ Bad := by
      by_contra hall
      push Not at hall
      have hsub : E.powerset ⊆ Bad := fun T hT => hall T hT
      have := Finset.card_le_card hsub
      omega
    obtain ⟨T, hTE, hTnotBad⟩ := hexT
    have hTE_sub : T ⊆ E := Finset.mem_powerset.mp hTE
    let R : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin N)))
    refine ⟨R, ?_, ?_, ?_⟩
    · intro u v huv
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      have he : s(u, v) ∈ E := hTE_sub huv.1
      exact SimpleGraph.mem_edgeFinset.mp he
    · intro hR
      rw [completeBipartiteGraph_isContained_iff] at hR
      obtain ⟨A, B, hA, hB, hcomp⟩ := hR
      have hcompF : F.IsCompleteBetween (A : Set (Fin N)) (B : Set (Fin N)) := by
        intro a ha b hb
        have hRadj : R.Adj a b := hcomp ha hb
        rw [SimpleGraph.fromEdgeSet_adj] at hRadj
        exact SimpleGraph.mem_edgeFinset.mp (hTE_sub hRadj.1)
      have hmemC : (A, B) ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        exact ⟨⟨by simpa using hA, by simpa using hB⟩, hcompF⟩
      have hedges_in_T : edges (A, B) ⊆ T := by
        intro e he
        simp only [edges, Finset.mem_image, Finset.mem_product] at he
        obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := he
        have hRadj : R.Adj a b := hcomp ha hb
        rw [SimpleGraph.fromEdgeSet_adj] at hRadj
        exact hRadj.1
      have hTBad : T ∈ Bad := by
        refine Finset.mem_biUnion.mpr ⟨(A, B), hmemC, Finset.mem_union_left _ ?_⟩
        exact Finset.mem_filter.mpr ⟨hTE, hedges_in_T⟩
      exact hTnotBad hTBad
    · intro hB
      rw [completeBipartiteGraph_isContained_iff] at hB
      obtain ⟨A, B, hA, hBcard, hcomp⟩ := hB
      have hcompF : F.IsCompleteBetween (A : Set (Fin N)) (B : Set (Fin N)) :=
        fun a ha b hb => (hcomp ha hb).1
      have hmemC : (A, B) ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        exact ⟨⟨by simpa using hA, by simpa using hBcard⟩, hcompF⟩
      have hedges_disj : Disjoint (edges (A, B)) T := by
        rw [Finset.disjoint_left]
        intro e he heT
        simp only [edges, Finset.mem_image, Finset.mem_product] at he
        obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := he
        have hBadj : (F \ R).Adj a b := hcomp ha hb
        rw [SimpleGraph.sdiff_adj] at hBadj
        have hne : a ≠ b := hBadj.1.ne
        have hRadj : R.Adj a b := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨heT, hne⟩
        exact hBadj.2 hRadj
      have hTBad : T ∈ Bad := by
        refine Finset.mem_biUnion.mpr ⟨(A, B), hmemC, Finset.mem_union_right _ ?_⟩
        exact Finset.mem_filter.mpr ⟨hTE, hedges_disj⟩
      exact hTnotBad hTBad

end LowerBoundHelpers

theorem erdos_560.variants.lower_bound :
    ∀ (n : ℕ), 6 ≤ n → (1 / 60 : ℝ) * (n : ℝ) ^ 2 * 2 ^ n < r̂(n) := by
  intro n hn
  have hn1 : 1 ≤ n := by omega
  let h := n * n / 4 + n
  have hh : n ≤ h := by omega
  have hch_pos : 0 < h.choose n := Nat.choose_pos hh
  let b := ((n - 1) * (2 * h).choose n) / h.choose n + 1
  have hb : (n - 1) * (2 * h).choose n < b * h.choose n := by
    dsimp [b]
    rw [mul_comm b]
    exact Nat.lt_mul_div_succ _ hch_pos
  have hne : { m | ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.edgeSet.ncard = m ∧
      ∀ (R : SimpleGraph (Fin N)), R ≤ F →
        (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∨
        (completeBipartiteGraph (Fin n) (Fin n)).IsContained (F \ R) }.Nonempty :=
    ⟨2 * h * b, sizeRamsey_witness hn1 hb⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨N, F, hFcard, hFram⟩ := hmem
  by_contra hle
  push Not at hle
  classical
  have hFcard_eq : F.edgeFinset.card = r̂(n) := by
    have h1 : F.edgeSet.ncard = F.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card F.edgeSet (Set.toFinite _)]
      congr 1
      ext e
      simp
    exact h1.symm.trans hFcard
  have hm : (F.edgeFinset.card : ℝ) ≤ (1 / 60 : ℝ) * (n : ℝ) ^ 2 * 2 ^ n := by
    rw [hFcard_eq]
    exact hle
  obtain ⟨R, hRF, hnoR, hnoB⟩ := exists_good_coloring hn F hm
  rcases hFram R hRF with hR | hB
  · exact hnoR hR
  · exact hnoB hB

theorem erdos_560.variants.upper_bound :
    ∀ (n : ℕ), 1 ≤ n → (r̂(n) : ℝ) < (3 / 2 : ℝ) * (n : ℝ) ^ 3 * 2 ^ n := by
  intro n hn
  let h := n * n / 4 + n
  have hh : n ≤ h := by omega
  have hch_pos : 0 < h.choose n := Nat.choose_pos hh
  let b := ((n - 1) * (2 * h).choose n) / h.choose n + 1
  have hb : (n - 1) * (2 * h).choose n < b * h.choose n := by
    dsimp [b]
    rw [mul_comm b]
    exact Nat.lt_mul_div_succ _ hch_pos
  have hr_le : r̂(n) ≤ 2 * h * b := sizeRamsey_le_of_witness hn hb
  by_cases hsmall : n ≤ 28
  · have hbeq : b = ((n - 1) * (2 * h).descFactorial n) / (h.descFactorial n) + 1 := by
      dsimp [b]
      congr 1
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      have hmul : (n - 1) * (n.factorial * (2 * h).choose n) =
          ((n - 1) * (2 * h).choose n) * n.factorial := by ring
      rw [hmul, mul_comm (n.factorial) (h.choose n), Nat.mul_div_mul_right _ _ (Nat.factorial_pos n)]
    have hcheck := small_upper_check n (Finset.mem_Icc.mpr ⟨hn, hsmall⟩)
    dsimp only at hcheck
    have hnat : 2 * r̂(n) < 3 * n ^ 3 * 2 ^ n := by
      calc
        2 * r̂(n) ≤ 2 * (2 * h * b) := Nat.mul_le_mul_left 2 hr_le
        _ < 3 * n ^ 3 * 2 ^ n := by rw [hbeq]; exact hcheck
    have hreal : (2 : ℝ) * (r̂(n) : ℝ) < 3 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n := by
      exact_mod_cast hnat
    linarith
  · have hbig : 29 ≤ n := by omega
    have hr_real : (r̂(n) : ℝ) ≤ (2 * h : ℝ) * (b : ℝ) := by
      exact_mod_cast hr_le
    have ha_le : (2 * h : ℝ) ≤ (n : ℝ) ^ 2 / 2 + 2 * (n : ℝ) := by
      have hdiv : ((n * n / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
        have h1 : (4 * (n * n / 4) : ℕ) ≤ n * n := Nat.mul_div_le (n * n) 4
        have h2 : (4 : ℝ) * ((n * n / 4 : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h1
        linarith [sq (n : ℝ)]
      have hh_eq : (h : ℝ) = ((n * n / 4 : ℕ) : ℝ) + (n : ℝ) := by
        dsimp [h]; push_cast; rfl
      linarith
    have hb_le : (b : ℝ) ≤ ((n : ℝ) - 1) * (2 : ℝ) ^ n * Real.exp 1 + 1 := by
      have hdiv : ((((n - 1) * (2 * h).choose n) / h.choose n : ℕ) : ℝ) ≤
          (((n - 1) * (2 * h).choose n : ℕ) : ℝ) / (h.choose n : ℝ) := Nat.cast_div_le
      have hratio := choose_ratio_le_two_pow_mul_exp hn
      dsimp only at hratio
      have hb_eq : (b : ℝ) = ((((n - 1) * (2 * h).choose n) / h.choose n : ℕ) : ℝ) + 1 := by
        dsimp [b]; push_cast; rfl
      rw [hb_eq]
      have hnum : (((n - 1) * (2 * h).choose n : ℕ) : ℝ) / (h.choose n : ℝ) =
          ((n : ℝ) - 1) * (((2 * h).choose n : ℝ) / (h.choose n : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one, mul_div_assoc]
      have hn1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hmul := mul_le_mul_of_nonneg_left hratio hn1_nonneg
      linarith
    have hexp : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2pow : (1000 : ℝ) ≤ (2 : ℝ) ^ n := by
      have h10 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at h10 ⊢
      linarith
    have hb_le2 : (b : ℝ) ≤ (((n : ℝ) - 1) * 2.7183 + 0.001) * (2 : ℝ) ^ n := by
      have hn1_pos : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h1 : ((n : ℝ) - 1) * (2 : ℝ) ^ n * Real.exp 1 ≤
          ((n : ℝ) - 1) * (2 : ℝ) ^ n * 2.7183 := by
        gcongr
      have h2 : (1 : ℝ) ≤ 0.001 * (2 : ℝ) ^ n := by linarith
      linarith
    have hprod_le : (r̂(n) : ℝ) ≤
        ((n : ℝ) ^ 2 / 2 + 2 * (n : ℝ)) * ((((n : ℝ) - 1) * 2.7183 + 0.001) * (2 : ℝ) ^ n) := by
      refine hr_real.trans ?_
      exact mul_le_mul ha_le hb_le2 (by positivity) (by positivity)
    refine lt_of_le_of_lt hprod_le ?_
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpoly : ((n : ℝ) ^ 2 / 2 + 2 * (n : ℝ)) * (((n : ℝ) - 1) * 2.7183 + 0.001) <
        (3 / 2 : ℝ) * (n : ℝ) ^ 3 := by
      have hn29 : (29 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbig
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hquad : -0.14085 * (n : ℝ) ^ 2 + 4.07795 * (n : ℝ) - 5.4346 < 0 := by
        have hk2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 - 58 * (n : ℝ) + 841 := by
          have : ((n : ℝ) - 29) ^ 2 = (n : ℝ) ^ 2 - 58 * (n : ℝ) + 841 := by ring
          linarith [sq_nonneg ((n : ℝ) - 29)]
        linarith
      have hdiff : ((n : ℝ) ^ 2 / 2 + 2 * (n : ℝ)) * (((n : ℝ) - 1) * 2.7183 + 0.001) -
          (3 / 2 : ℝ) * (n : ℝ) ^ 3 =
          (n : ℝ) * (-0.14085 * (n : ℝ) ^ 2 + 4.07795 * (n : ℝ) - 5.4346) := by ring
      have hneg : (n : ℝ) * (-0.14085 * (n : ℝ) ^ 2 + 4.07795 * (n : ℝ) - 5.4346) < 0 :=
        mul_neg_of_pos_of_neg hn_pos hquad
      linarith
    calc
      ((n : ℝ) ^ 2 / 2 + 2 * (n : ℝ)) * ((((n : ℝ) - 1) * 2.7183 + 0.001) * (2 : ℝ) ^ n)
          = (((n : ℝ) ^ 2 / 2 + 2 * (n : ℝ)) * (((n : ℝ) - 1) * 2.7183 + 0.001)) * (2 : ℝ) ^ n := by
            ring
      _ < ((3 / 2 : ℝ) * (n : ℝ) ^ 3) * (2 : ℝ) ^ n :=
            mul_lt_mul_of_pos_right hpoly h2n_pos
      _ = (3 / 2 : ℝ) * (n : ℝ) ^ 3 * (2 : ℝ) ^ n := by ring

end Erdos560
