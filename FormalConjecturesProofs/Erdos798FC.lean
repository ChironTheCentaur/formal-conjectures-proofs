module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

@[expose] public section

namespace Erdos798

open Filter Asymptotics

def gridPoints (n : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ i j : ℕ, 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧ p = ((i : ℝ), (j : ℝ))}

def IsLineCover (n : ℕ) (S : Set (ℝ × ℝ)) : Prop :=
  S ⊆ gridPoints n ∧
    ∀ x ∈ gridPoints n, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ Collinear ℝ ({p, q, x} : Set (ℝ × ℝ))

noncomputable def t (n : ℕ) : ℕ :=
  sInf {k | ∃ S : Set (ℝ × ℝ), IsLineCover n S ∧ S.ncard = k}

/-! ### Integer model of the grid -/

/-- Embedding of integer points into the real plane. -/
def emb (z : ℤ × ℤ) : ℝ × ℝ := ((z.1 : ℝ), (z.2 : ℝ))

lemma emb_injective : Function.Injective emb := by
  intro a b h
  simp only [emb, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

/-- The integer grid `[1, n]²`. -/
def gridZ (n : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n

lemma gridPoints_eq (n : ℕ) : gridPoints n = emb '' (gridZ n : Set (ℤ × ℤ)) := by
  ext p
  simp only [gridPoints, gridZ, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_product,
    Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
  constructor
  · rintro ⟨i, j, hi1, hin, hj1, hjn, rfl⟩
    refine ⟨((i : ℤ), (j : ℤ)), ⟨⟨by dsimp only; exact_mod_cast hi1, by dsimp only; exact_mod_cast hin⟩,
      by dsimp only; exact_mod_cast hj1, by dsimp only; exact_mod_cast hjn⟩, ?_⟩
    simp [emb]
  · rintro ⟨⟨a, b⟩, ⟨⟨ha1, han⟩, hb1, hbn⟩, rfl⟩
    refine ⟨a.toNat, b.toNat, by omega, by omega, by omega, by omega, ?_⟩
    have ha : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have hb : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg (by omega)
    have ha' : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by rw [← Int.cast_natCast, ha]
    have hb' : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by rw [← Int.cast_natCast, hb]
    simp only [emb, ha', hb']

lemma card_gridZ (n : ℕ) : (gridZ n).card = n * n := by
  simp [gridZ, Int.card_Icc]

/-- Collinearity of three embedded integer points gives a vanishing cross product. -/
lemma cross_of_collinear {p q x : ℤ × ℤ}
    (h : Collinear ℝ ({emb p, emb q, emb x} : Set (ℝ × ℝ))) :
    (x.1 - p.1) * (q.2 - p.2) = (x.2 - p.2) * (q.1 - p.1) := by
  rw [collinear_iff_of_mem (p₀ := emb p) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨r1, hr1⟩ := hv (emb q) (by simp)
  obtain ⟨r2, hr2⟩ := hv (emb x) (by simp)
  simp only [emb, vadd_eq_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hr1 hr2
  have key : ((x.1 : ℝ) - p.1) * ((q.2 : ℝ) - p.2) = ((x.2 : ℝ) - p.2) * ((q.1 : ℝ) - p.1) := by
    linear_combination ((q.2 : ℝ) - p.2) * hr2.1 - ((q.1 : ℝ) - p.1) * hr2.2
      + (r2 * v.1) * hr1.2 - (r2 * v.2) * hr1.1
  exact_mod_cast key

/-! ### Primitive directions -/

/-- The primitive integer vector in the direction of `d`. -/
def prim (d : ℤ × ℤ) : ℤ × ℤ :=
  (d.1 / (Int.gcd d.1 d.2 : ℤ), d.2 / (Int.gcd d.1 d.2 : ℤ))

lemma prim_spec (d : ℤ × ℤ) (hd : d ≠ 0) :
    Int.gcd (prim d).1 (prim d).2 = 1 ∧ d.1 = (Int.gcd d.1 d.2 : ℤ) * (prim d).1 ∧
      d.2 = (Int.gcd d.1 d.2 : ℤ) * (prim d).2 ∧ (0 : ℤ) < Int.gcd d.1 d.2 := by
  have hpos : 0 < Int.gcd d.1 d.2 := by
    rw [Int.gcd_pos_iff]
    by_contra h
    push Not at h
    exact hd (Prod.ext h.1 h.2)
  exact ⟨Int.gcd_div_gcd_div_gcd hpos, (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)).symm,
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)).symm, by exact_mod_cast hpos⟩

lemma par_of_coprime {a b u w : ℤ} (hab : Int.gcd a b = 1) (h : u * b = w * a) :
    ∃ s : ℤ, u = s * a ∧ w = s * b := by
  have hg := Int.gcd_eq_gcd_ab a b
  rw [hab, Nat.cast_one] at hg
  refine ⟨u * Int.gcdA a b + w * Int.gcdB a b, ?_, ?_⟩
  · linear_combination u * hg + Int.gcdB a b * h
  · linear_combination w * hg - Int.gcdA a b * h

/-- Max norm of an integer vector. -/
def nrm (v : ℤ × ℤ) : ℕ := max v.1.natAbs v.2.natAbs

lemma decomp {n : ℕ} {p q x : ℤ × ℤ} (hp : p ∈ gridZ n) (hx : x ∈ gridZ n) (hpq : p ≠ q)
    (hc : (x.1 - p.1) * (q.2 - p.2) = (x.2 - p.2) * (q.1 - p.1)) :
    ∃ s : ℤ, x = p + s • prim (q - p) ∧ 1 ≤ nrm (prim (q - p)) ∧
      s.natAbs * nrm (prim (q - p)) ≤ n := by
  have hd : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  obtain ⟨hcop, h1, h2, hg⟩ := prim_spec (q - p) hd
  generalize prim (q - p) = v at hcop h1 h2 ⊢
  generalize (Int.gcd (q - p).1 (q - p).2 : ℤ) = g at h1 h2 hg
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
  have hk : g * ((x.1 - p.1) * v.2 - (x.2 - p.2) * v.1) = 0 := by
    linear_combination hc - (x.1 - p.1) * h2 + (x.2 - p.2) * h1
  have hk2 : (x.1 - p.1) * v.2 = (x.2 - p.2) * v.1 := by
    have := (mul_eq_zero.mp hk).resolve_left hg.ne'
    linarith
  obtain ⟨s, hs1, hs2⟩ := par_of_coprime hcop hk2
  have hv0 : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra hc0
    push Not at hc0
    rw [hc0.1, hc0.2] at hcop
    simp at hcop
  refine ⟨s, ?_, ?_, ?_⟩
  · ext <;> simp <;> linarith
  · unfold nrm
    rcases hv0 with h | h
    · exact le_max_of_le_left (Int.natAbs_pos.mpr h)
    · exact le_max_of_le_right (Int.natAbs_pos.mpr h)
  · simp only [gridZ, Finset.mem_product, Finset.mem_Icc] at hp hx
    have e1 : s.natAbs * v.1.natAbs = (x.1 - p.1).natAbs := by rw [hs1, Int.natAbs_mul]
    have e2 : s.natAbs * v.2.natAbs = (x.2 - p.2).natAbs := by rw [hs2, Int.natAbs_mul]
    have b1 : (x.1 - p.1).natAbs ≤ n := by omega
    have b2 : (x.2 - p.2).natAbs ≤ n := by omega
    unfold nrm
    rcases le_total v.1.natAbs v.2.natAbs with h | h
    · rw [max_eq_right h, e2]; exact b2
    · rw [max_eq_left h, e1]; exact b1

/-! ### Covering sets and their sizes -/

/-- Integer vectors of max norm exactly `r` lie in this set. -/
def Dset (r : ℕ) : Finset (ℤ × ℤ) :=
  ({(r : ℤ), -(r : ℤ)} ×ˢ Finset.Icc (-(r : ℤ)) r) ∪
    (Finset.Icc (-(r : ℤ)) r ×ˢ {(r : ℤ), -(r : ℤ)})

lemma mem_Dset (v : ℤ × ℤ) : v ∈ Dset (nrm v) := by
  unfold Dset nrm
  rcases le_total v.1.natAbs v.2.natAbs with h | h
  · rw [max_eq_right h]
    apply Finset.mem_union_right
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  · rw [max_eq_left h]
    apply Finset.mem_union_left
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega

lemma card_Dset (r : ℕ) : (Dset r).card ≤ 4 * (2 * r + 1) := by
  unfold Dset
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_product, Int.card_Icc]
  have h2 : ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
  have h3 : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  rw [h3]
  have := Nat.mul_le_mul_right (2 * r + 1) h2
  have := Nat.mul_le_mul_left (2 * r + 1) h2
  linarith

/-- Points on "long-step" lines through two points of `S'`. -/
def Aset (S' : Finset (ℤ × ℤ)) (T : ℕ) : Finset (ℤ × ℤ) :=
  ((S' ×ˢ S') ×ˢ Finset.Icc (-(T : ℤ)) T).image (fun z => z.1.1 + z.2 • prim (z.1.2 - z.1.1))

/-- Points on "short-step" lines through a point of `S'`. -/
def Bset (S' : Finset (ℤ × ℤ)) (n M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico 1 M).biUnion (fun r => (Dset r).biUnion (fun v => S'.biUnion
    (fun p => (Finset.Icc (-((n / r : ℕ) : ℤ)) ((n / r : ℕ) : ℤ)).image (fun s => p + s • v))))

lemma card_Aset (S' : Finset (ℤ × ℤ)) (T : ℕ) :
    (Aset S' T).card ≤ S'.card * S'.card * (2 * T + 1) := by
  unfold Aset
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_product, Int.card_Icc]
  have : ((T : ℤ) + 1 - -(T : ℤ)).toNat = 2 * T + 1 := by omega
  rw [this]

lemma card_Bset (S' : Finset (ℤ × ℤ)) (n M : ℕ) :
    (Bset S' n M).card ≤ M * (4 * S'.card * (6 * n + 2 * M + 1)) := by
  unfold Bset
  refine Finset.card_biUnion_le.trans ?_
  have key : ∀ r ∈ Finset.Ico 1 M, ((Dset r).biUnion (fun v => S'.biUnion
      (fun p => (Finset.Icc (-((n / r : ℕ) : ℤ)) ((n / r : ℕ) : ℤ)).image
        (fun s => p + s • v)))).card ≤ 4 * S'.card * (6 * n + 2 * M + 1) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    refine Finset.card_biUnion_le.trans ?_
    have inner : ∀ v ∈ Dset r, (S'.biUnion (fun p =>
        (Finset.Icc (-((n / r : ℕ) : ℤ)) ((n / r : ℕ) : ℤ)).image (fun s => p + s • v))).card
          ≤ S'.card * (2 * (n / r) + 1) := by
      intro v _
      refine Finset.card_biUnion_le.trans ?_
      have hp : ∀ p ∈ S', ((Finset.Icc (-((n / r : ℕ) : ℤ)) ((n / r : ℕ) : ℤ)).image
          (fun s => p + s • v)).card ≤ 2 * (n / r) + 1 := by
        intro p _
        refine Finset.card_image_le.trans ?_
        rw [Int.card_Icc]
        omega
      refine (Finset.sum_le_sum hp).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
    refine (Finset.sum_le_sum inner).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    have hD := card_Dset r
    have h1 : r * (n / r) ≤ n := Nat.mul_div_le n r
    have h2 : n / r ≤ n := Nat.div_le_self n r
    calc (Dset r).card * (S'.card * (2 * (n / r) + 1))
        ≤ 4 * (2 * r + 1) * (S'.card * (2 * (n / r) + 1)) := Nat.mul_le_mul_right _ hD
      _ = 4 * S'.card * ((2 * r + 1) * (2 * (n / r) + 1)) := by ring
      _ ≤ 4 * S'.card * (6 * n + 2 * M + 1) := by
        apply Nat.mul_le_mul_left
        have e : (2 * r + 1) * (2 * (n / r) + 1) = 4 * (r * (n / r)) + 2 * r + 2 * (n / r) + 1 := by
          ring
        rw [e]
        omega
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]
  apply Nat.mul_le_mul_right
  omega

lemma cover_sub {n M : ℕ} (hM : 1 ≤ M) {S' : Finset (ℤ × ℤ)} (hS : S' ⊆ gridZ n)
    (hcov : ∀ x ∈ gridZ n, ∃ p ∈ S', ∃ q ∈ S', p ≠ q ∧
      (x.1 - p.1) * (q.2 - p.2) = (x.2 - p.2) * (q.1 - p.1)) :
    gridZ n ⊆ Aset S' (n / M) ∪ Bset S' n M := by
  intro x hx
  obtain ⟨p, hp, q, hq, hpq, hc⟩ := hcov x hx
  obtain ⟨s, hxs, hr1, hrn⟩ := decomp (hS hp) hx hpq hc
  rcases le_or_gt M (nrm (prim (q - p))) with h | h
  · apply Finset.mem_union_left
    have hsM : s.natAbs * M ≤ n := le_trans (Nat.mul_le_mul_left _ h) hrn
    have hsT : s.natAbs ≤ n / M := (Nat.le_div_iff_mul_le hM).mpr hsM
    generalize n / M = T at hsT ⊢
    unfold Aset
    rw [Finset.mem_image]
    refine ⟨((p, q), s), ?_, hxs.symm⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hp, hq⟩, by omega, by omega⟩
  · apply Finset.mem_union_right
    have hsT : s.natAbs ≤ n / nrm (prim (q - p)) := (Nat.le_div_iff_mul_le hr1).mpr hrn
    unfold Bset
    have hsT' : ((s.natAbs : ℕ) : ℤ) ≤ ((n / nrm (prim (q - p)) : ℕ) : ℤ) := by
      exact_mod_cast hsT
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico, Finset.mem_Icc]
    push_cast at hsT' ⊢
    exact ⟨nrm (prim (q - p)), ⟨hr1, h⟩, prim (q - p), mem_Dset _, p, hp, s,
      ⟨by omega, by omega⟩, hxs.symm⟩

lemma count_ineq {n M : ℕ} (hM : 1 ≤ M) {S' : Finset (ℤ × ℤ)} (hS : S' ⊆ gridZ n)
    (hcov : ∀ x ∈ gridZ n, ∃ p ∈ S', ∃ q ∈ S', p ≠ q ∧
      (x.1 - p.1) * (q.2 - p.2) = (x.2 - p.2) * (q.1 - p.1)) :
    n * n ≤ S'.card * S'.card * (2 * (n / M) + 1) + M * (4 * S'.card * (6 * n + 2 * M + 1)) := by
  rw [← card_gridZ n]
  calc (gridZ n).card ≤ (Aset S' (n / M) ∪ Bset S' n M).card :=
        Finset.card_le_card (cover_sub hM hS hcov)
    _ ≤ (Aset S' (n / M)).card + (Bset S' n M).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_Aset _ _) (card_Bset _ _ _)

/-! ### Arithmetic -/

lemma arith {n k : ℕ} (hn : 1 ≤ n)
    (H : ∀ M : ℕ, 1 ≤ M →
      n * n ≤ k * k * (2 * (n / M) + 1) + M * (4 * k * (6 * n + 2 * M + 1))) :
    n ^ 2 ≤ 2985984 * k ^ 3 := by
  rcases lt_or_ge n (144 * k) with hsmall | hbig
  · have h1 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
    have h2 : n ^ 3 ≤ (144 * k) ^ 3 := Nat.pow_le_pow_left hsmall.le 3
    calc n ^ 2 ≤ (144 * k) ^ 3 := h1.trans h2
      _ = 2985984 * k ^ 3 := by ring
  · have hk : 1 ≤ k := by
      by_contra h0
      push Not at h0
      have hk0 : k = 0 := by omega
      subst hk0
      have := H 1 le_rfl
      nlinarith
    have hpos : 0 < 72 * k := by omega
    obtain ⟨M, hMdef⟩ : ∃ M, M = n / (72 * k) := ⟨_, rfl⟩
    have hM1 : 72 * k * M ≤ n := by
      rw [hMdef, mul_comm]; exact Nat.div_mul_le_self n (72 * k)
    have hM2 : n < 72 * k * M + 72 * k := by
      have e1 := Nat.div_add_mod n (72 * k)
      have e2 := Nat.mod_lt n hpos
      rw [← hMdef] at e1
      omega
    have hMge : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · rw [h0, mul_zero, zero_add] at hM2
        omega
      · exact h0
    have hMn : M ≤ n := le_trans (Nat.le_mul_of_pos_left M hpos) hM1
    have HM := H M hMge
    obtain ⟨D, hD⟩ : ∃ D, D = n / M := ⟨_, rfl⟩
    rw [← hD] at HM
    have hDM : M * D ≤ n := by rw [hD]; exact Nat.mul_div_le n M
    have hb : 2 * (M * (4 * k * (6 * n + 2 * M + 1))) ≤ n * n := by
      have e1 : 6 * n + 2 * M + 1 ≤ 9 * n := by omega
      calc 2 * (M * (4 * k * (6 * n + 2 * M + 1))) ≤ 2 * (M * (4 * k * (9 * n))) := by gcongr
        _ = (72 * k * M) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hM1
    have hc : n * n ≤ 2 * (k * k * (2 * D + 1)) := by omega
    have hd : n * n * M ≤ 2 * (k * k) * (3 * n) := by
      calc n * n * M ≤ 2 * (k * k * (2 * D + 1)) * M := Nat.mul_le_mul_right M hc
        _ = 2 * (k * k) * (2 * (M * D) + M) := by ring
        _ ≤ 2 * (k * k) * (3 * n) := by
          apply Nat.mul_le_mul_left
          omega
    have hd2 : n * M ≤ 6 * (k * k) := by
      have h3 : n * (n * M) ≤ n * (6 * (k * k)) := by
        calc n * (n * M) = n * n * M := by ring
          _ ≤ 2 * (k * k) * (3 * n) := hd
          _ = n * (6 * (k * k)) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    have he : n ≤ 144 * k * M := by
      have h4 : 72 * k ≤ 72 * k * M := Nat.le_mul_of_pos_right _ (by omega)
      have h5 : 144 * k * M = 2 * (72 * k * M) := by ring
      omega
    calc n ^ 2 = n * n := by ring
      _ ≤ 144 * k * M * n := Nat.mul_le_mul_right n he
      _ = 144 * k * (n * M) := by ring
      _ ≤ 144 * k * (6 * (k * k)) := Nat.mul_le_mul_left _ hd2
      _ = 864 * k ^ 3 := by ring
      _ ≤ 2985984 * k ^ 3 := Nat.mul_le_mul_right _ (by norm_num)

lemma rpow_bound {n k : ℕ} (h : n ^ 2 ≤ 2985984 * k ^ 3) :
    (n : ℝ) ^ (2 / 3 : ℝ) ≤ 144 * k := by
  have h' : (n : ℝ) ^ 2 ≤ (144 * (k : ℝ)) ^ 3 := by
    have h0 : ((n ^ 2 : ℕ) : ℝ) ≤ ((2985984 * k ^ 3 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h0
    linarith
  have hn : (n : ℝ) ^ (2 / 3 : ℝ) = ((n : ℝ) ^ (2 : ℕ)) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hk : 144 * (k : ℝ) = ((144 * (k : ℝ)) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hn, hk]
  exact Real.rpow_le_rpow (by positivity) h' (by norm_num)

/-! ### Existence of a minimal cover -/

lemma cover_grid (n : ℕ) (hn : 2 ≤ n) : IsLineCover n (gridPoints n) := by
  refine ⟨subset_rfl, fun x hx => ?_⟩
  obtain ⟨i, j, hi1, hin, hj1, hjn, rfl⟩ := hx
  set i' : ℕ := if i = 1 then 2 else 1 with hi'
  have hi'p : 1 ≤ i' ∧ i' ≤ n ∧ i' ≠ i := by
    rw [hi']; split_ifs <;> omega
  have hq : (((i' : ℕ) : ℝ), ((j : ℕ) : ℝ)) ∈ gridPoints n :=
    ⟨i', j, hi'p.1, hi'p.2.1, hj1, hjn, rfl⟩
  have hne : (((i : ℕ) : ℝ), ((j : ℕ) : ℝ)) ≠ (((i' : ℕ) : ℝ), ((j : ℕ) : ℝ)) := by
    intro h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact hi'p.2.2 h.1.symm
  refine ⟨_, ⟨i, j, hi1, hin, hj1, hjn, rfl⟩, _, hq, hne, ?_⟩
  rw [Set.insert_eq_of_mem (by simp)]
  exact collinear_pair ℝ _ _

lemma main_bound (n : ℕ) (hn : 2 ≤ n) : n ^ 2 ≤ 2985984 * (t n) ^ 3 := by
  classical
  have hne : Set.Nonempty {k | ∃ S : Set (ℝ × ℝ), IsLineCover n S ∧ S.ncard = k} :=
    ⟨_, gridPoints n, cover_grid n hn, rfl⟩
  obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hne
  unfold t
  rw [← hcard]
  set S' : Finset (ℤ × ℤ) := (gridZ n).filter (fun z => emb z ∈ S) with hS'def
  have hSeq : S = emb '' (S' : Set (ℤ × ℤ)) := by
    ext y
    constructor
    · intro hy
      have hy' := hS.1 hy
      rw [gridPoints_eq] at hy'
      obtain ⟨z, hz, rfl⟩ := hy'
      exact ⟨z, by simp [hS'def, hy]; exact hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      simp only [hS'def, Finset.coe_filter, Set.mem_ofPred_eq] at hz
      exact hz.2
  have hcardS : S.ncard = S'.card := by
    rw [hSeq, Set.ncard_image_of_injective _ emb_injective, Set.ncard_coe_finset]
  have hsub : S' ⊆ gridZ n := Finset.filter_subset _ _
  have hcov : ∀ x ∈ gridZ n, ∃ p ∈ S', ∃ q ∈ S', p ≠ q ∧
      (x.1 - p.1) * (q.2 - p.2) = (x.2 - p.2) * (q.1 - p.1) := by
    intro x hx
    have hx' : emb x ∈ gridPoints n := by
      rw [gridPoints_eq]; exact ⟨x, hx, rfl⟩
    obtain ⟨P, hP, Q, hQ, hPQ, hcol⟩ := hS.2 (emb x) hx'
    rw [hSeq] at hP hQ
    obtain ⟨p, hp, rfl⟩ := hP
    obtain ⟨q, hq, rfl⟩ := hQ
    exact ⟨p, hp, q, hq, fun h => hPQ (congrArg emb h), cross_of_collinear hcol⟩
  rw [hcardS]
  exact arith (by omega) (fun M hM => count_ineq hM hsub hcov)

theorem erdos_798.variants.lower_bound :
    (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) =O[atTop] (fun n : ℕ => (t n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 144 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact rpow_bound (main_bound n hn)

end Erdos798
