module

public import Mathlib

@[expose] public section

open scoped Finset

namespace Green70

def HasCollinear (k : ℕ) (P : Finset (ℝ × ℝ)) : Prop :=
  ∃ S ⊆ P, #S = k ∧ Collinear ℝ (S : Set (ℝ × ℝ))

def Visible (P : Finset (ℝ × ℝ)) (u v : ℝ × ℝ) : Prop :=
  ∀ w ∈ P, w ∉ openSegment ℝ u v

def HasMutuallyVisible (ℓ : ℕ) (P : Finset (ℝ × ℝ)) : Prop :=
  ∃ S ⊆ P, #S = ℓ ∧ (S : Set (ℝ × ℝ)).Pairwise (Visible P)

def HasEmptyPentagon (P : Finset (ℝ × ℝ)) : Prop :=
  ∃ S ⊆ P, #S = 5 ∧ ConvexIndependent ℝ ((↑) : ↥(S : Set (ℝ × ℝ)) → ℝ × ℝ) ∧
    ∀ p ∈ P, p ∈ convexHull ℝ (S : Set (ℝ × ℝ)) → p ∈ S

/-! ### Internal 2D orientation and convex polygon infrastructure -/

section Internal

open scoped Classical

private def ccw (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma ccw_cycle (a b c : ℝ × ℝ) : ccw a b c = ccw b c a := by
  unfold ccw; ring

private lemma ccw_swap (a b c : ℝ × ℝ) : ccw a b c = -ccw a c b := by
  unfold ccw; ring

private lemma ccw_swap_first (a b c : ℝ × ℝ) : ccw a b c = -ccw b a c := by
  unfold ccw; ring

private lemma ccw_self_left (a b : ℝ × ℝ) : ccw a a b = 0 := by
  unfold ccw; ring

private lemma ccw_self_right (a b : ℝ × ℝ) : ccw a b b = 0 := by
  unfold ccw; ring

private lemma ccw_self_outer (a b : ℝ × ℝ) : ccw a b a = 0 := by
  unfold ccw; ring

private lemma ccw_affine_combo (a b p q : ℝ × ℝ) (s t : ℝ) (hst : s + t = 1) :
    ccw a b (s • p + t • q) = s * ccw a b p + t * ccw a b q := by
  unfold ccw
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have h1 : s * p.1 + t * q.1 - a.1 = s * (p.1 - a.1) + t * (q.1 - a.1) := by
    calc s * p.1 + t * q.1 - a.1
        = s * p.1 + t * q.1 - (s + t) * a.1 := by rw [hst, one_mul]
      _ = s * (p.1 - a.1) + t * (q.1 - a.1) := by ring
  have h2 : s * p.2 + t * q.2 - a.2 = s * (p.2 - a.2) + t * (q.2 - a.2) := by
    calc s * p.2 + t * q.2 - a.2
        = s * p.2 + t * q.2 - (s + t) * a.2 := by rw [hst, one_mul]
      _ = s * (p.2 - a.2) + t * (q.2 - a.2) := by ring
  rw [h1, h2]; ring

/-- Expressing a point collinear with distinct `a, b` as `a + t • (b - a)`. -/
private lemma exists_param_of_ccw_zero {a b p : ℝ × ℝ} (hab : a ≠ b) (h : ccw a b p = 0) :
    ∃ t : ℝ, p.1 = a.1 + t * (b.1 - a.1) ∧ p.2 = a.2 + t * (b.2 - a.2) := by
  unfold ccw at h
  by_cases hx : b.1 - a.1 ≠ 0
  · refine ⟨(p.1 - a.1) / (b.1 - a.1), ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hx]; ring
    · have h2 : (b.1 - a.1) * (p.2 - a.2) = (p.1 - a.1) * (b.2 - a.2) := by linarith
      have h3 : p.2 - a.2 = (p.1 - a.1) / (b.1 - a.1) * (b.2 - a.2) := by
        rw [div_mul_eq_mul_div, eq_div_iff hx]; linarith
      linarith
  · push Not at hx
    have hy : b.2 - a.2 ≠ 0 := by
      intro hy0; apply hab; ext <;> linarith
    have hpx : p.1 - a.1 = 0 := by
      have : (b.2 - a.2) * (p.1 - a.1) = 0 := by
        rw [hx, zero_mul, zero_sub] at h; linarith
      exact (mul_eq_zero.mp this).resolve_left hy
    refine ⟨(p.2 - a.2) / (b.2 - a.2), ?_, ?_⟩
    · rw [hx]; linarith
    · rw [div_mul_cancel₀ _ hy]; ring

private lemma collinear_of_subset_line {S : Finset (ℝ × ℝ)} {a b : ℝ × ℝ} (hab : a ≠ b)
    (hS : ∀ p ∈ S, ccw a b p = 0) : Collinear ℝ (S : Set (ℝ × ℝ)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun x hx => ?_⟩
  obtain ⟨t, ht1, ht2⟩ := exists_param_of_ccw_zero hab (hS x hx)
  refine ⟨t, ?_⟩
  ext
  · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]; linarith
  · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]; linarith

private lemma card_line_lt {k : ℕ} {P : Finset (ℝ × ℝ)} (hcol : ¬ HasCollinear k P)
    {a b : ℝ × ℝ} (hab : a ≠ b) :
    #(P.filter (fun p => ccw a b p = 0)) < k := by
  by_contra h
  push Not at h
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h
  apply hcol
  refine ⟨S, hSsub.trans (Finset.filter_subset _ _), hScard, ?_⟩
  exact collinear_of_subset_line hab (fun p hp => (Finset.mem_filter.mp (hSsub hp)).2)

private lemma convex_ccw_nonneg (a b : ℝ × ℝ) : Convex ℝ {p : ℝ × ℝ | (0 : ℝ) ≤ ccw a b p} := by
  intro x hx y hy s t hs ht hst
  change (0 : ℝ) ≤ ccw a b (s • x + t • y)
  rw [ccw_affine_combo a b x y s t hst]
  exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)

private lemma convex_ccw_pos (a b : ℝ × ℝ) : Convex ℝ {p : ℝ × ℝ | (0 : ℝ) < ccw a b p} := by
  intro x hx y hy s t hs ht hst
  change (0 : ℝ) < ccw a b (s • x + t • y)
  rw [ccw_affine_combo a b x y s t hst]
  by_cases hs0 : s = 0
  · subst hs0; rw [zero_add] at hst; subst hst; simpa using hy
  · have hsp : (0 : ℝ) < s := lt_of_le_of_ne hs (Ne.symm hs0)
    exact add_pos_of_pos_of_nonneg (mul_pos hsp hx) (mul_nonneg ht (le_of_lt hy))

private lemma convex_ccw_neg (a b : ℝ × ℝ) : Convex ℝ {p : ℝ × ℝ | ccw a b p < (0 : ℝ)} := by
  have : {p : ℝ × ℝ | ccw a b p < (0 : ℝ)} = {p : ℝ × ℝ | (0 : ℝ) < ccw b a p} := by
    ext p; change ccw a b p < (0 : ℝ) ↔ (0 : ℝ) < ccw b a p
    rw [ccw_swap_first a b p]; constructor <;> intro h <;> linarith
  rw [this]; exact convex_ccw_pos b a

private lemma convex_ccw_nonpos (a b : ℝ × ℝ) : Convex ℝ {p : ℝ × ℝ | ccw a b p ≤ (0 : ℝ)} := by
  have : {p : ℝ × ℝ | ccw a b p ≤ (0 : ℝ)} = {p : ℝ × ℝ | (0 : ℝ) ≤ ccw b a p} := by
    ext p; change ccw a b p ≤ (0 : ℝ) ↔ (0 : ℝ) ≤ ccw b a p
    rw [ccw_swap_first a b p]; constructor <;> intro h <;> linarith
  rw [this]; exact convex_ccw_nonneg b a

/-- Barycentric membership in a positively oriented triangle. -/
private lemma mem_convexHull_triangle_of_ccw {a b c p : ℝ × ℝ}
    (habc : (0 : ℝ) < ccw a b c)
    (h1 : (0 : ℝ) ≤ ccw a b p) (h2 : (0 : ℝ) ≤ ccw b c p) (h3 : (0 : ℝ) ≤ ccw c a p) :
    p ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  set D := ccw a b c
  set α := ccw b c p / D
  set β := ccw c a p / D
  set γ := ccw a b p / D
  have hD : (0 : ℝ) < D := habc
  have hDne : D ≠ 0 := ne_of_gt hD
  have hsum : α + β + γ = 1 := by
    dsimp only [α, β, γ]
    rw [← add_div, ← add_div]
    have hnum : ccw b c p + ccw c a p + ccw a b p = D := by
      dsimp only [D]; unfold ccw; ring
    rw [hnum, div_self hDne]
  have hp : α • a + β • b + γ • c = p := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      dsimp only [α, β, γ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
          ← add_div, ← add_div, div_eq_iff hDne]
      dsimp only [D]; unfold ccw; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      dsimp only [α, β, γ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
          ← add_div, ← add_div, div_eq_iff hDne]
      dsimp only [D]; unfold ccw; ring
  have hα : (0 : ℝ) ≤ α := div_nonneg h2 (le_of_lt hD)
  have hβ : (0 : ℝ) ≤ β := div_nonneg h3 (le_of_lt hD)
  have hγ : (0 : ℝ) ≤ γ := div_nonneg h1 (le_of_lt hD)
  have hconv := convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
  have ha : a ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull _ _ (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull _ _ (by simp)
  have hc : c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull _ _ (by simp)
  rw [← hp]
  by_cases hαβ : α + β = 0
  · have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    have hγ1 : γ = 1 := by linarith
    simp [hα0, hβ0, hγ1, hc]
  · have hαβp : (0 : ℝ) < α + β := lt_of_le_of_ne (add_nonneg hα hβ) (Ne.symm hαβ)
    have hab_mem : (α / (α + β)) • a + (β / (α + β)) • b ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
      hconv ha hb (div_nonneg hα (le_of_lt hαβp)) (div_nonneg hβ (le_of_lt hαβp))
        (by rw [← add_div, div_self (ne_of_gt hαβp)])
    have hmem := hconv hab_mem hc (le_of_lt hαβp) hγ hsum
    have heq : (α + β) • ((α / (α + β)) • a + (β / (α + β)) • b) + γ • c = α • a + β • b + γ • c := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hαβp),
          mul_div_cancel₀ _ (ne_of_gt hαβp)]
    rwa [heq] at hmem

/-- Cyclic successor and predecessor on `Fin n`. -/
private def cnext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))⟩

private def cprev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))⟩

private lemma cnext_cprev {n : ℕ} (i : Fin n) : cnext (cprev i) = i := by
  ext
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i)
  have hi : i.1 < n := i.2
  simp only [cnext, cprev]
  by_cases h0 : i.1 = 0
  · rw [h0, zero_add]
    have h1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    rw [Nat.mod_eq_of_lt h1, Nat.sub_add_cancel hn, Nat.mod_self]
  · have hpos : 1 ≤ i.1 := Nat.pos_of_ne_zero h0
    have h1 : (i.1 + n - 1) % n = i.1 - 1 := by
      have : i.1 + n - 1 = (i.1 - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hi]

private lemma cprev_cnext {n : ℕ} (i : Fin n) : cprev (cnext i) = i := by
  ext
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i)
  have hi : i.1 < n := i.2
  simp only [cnext, cprev]
  by_cases hlast : i.1 + 1 = n
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : i.1 + 1 < n := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : i.1 + 1 + n - 1 = i.1 + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma cnext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cnext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cnext] at hv
  by_cases hlast : i.1 + 1 = n
  · rw [hlast, Nat.mod_self] at hv; omega
  · have hlt : i.1 + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt] at hv; omega

private lemma cprev_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cprev i ≠ i := by
  intro h
  have := congrArg cnext h
  rw [cnext_cprev] at this
  exact cnext_ne_self hn i this.symm

private lemma cnext_ne_cprev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : cnext i ≠ cprev i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cnext, cprev] at hv
  have hi : i.1 < n := i.2
  by_cases h0 : i.1 = 0
  · rw [h0] at hv
    simp only [zero_add] at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · by_cases hlast : i.1 + 1 = n
    · rw [hlast, Nat.mod_self] at hv
      have : i.1 + n - 1 = (i.1 - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv
      have : i.1 + n - 1 = (i.1 - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- A strictly convex polygon in counterclockwise order, defined purely algebraically via `ccw`. -/
private structure IsConvexPoly (V : List (ℝ × ℝ)) : Prop where
  len_ge : 3 ≤ V.length
  pos : ∀ (i j : Fin V.length), j ≠ i → j ≠ cnext i → (0 : ℝ) < ccw (V.get i) (V.get (cnext i)) (V.get j)

private def convPoly (V : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∀ i : Fin V.length, (0 : ℝ) ≤ ccw (V.get i) (V.get (cnext i)) p}

private def intPoly (V : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∀ i : Fin V.length, (0 : ℝ) < ccw (V.get i) (V.get (cnext i)) p}

private def bdryPoly (V : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | p ∈ convPoly V ∧ ∃ i : Fin V.length, ccw (V.get i) (V.get (cnext i)) p = 0}

private lemma IsConvexPoly.nodup {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) : V.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j hij
  by_contra hne
  by_cases h2 : j = cnext i
  · subst h2
    have h3 : cnext (cnext i) ≠ i := by
      intro h3
      have := congrArg cprev h3
      rw [cprev_cnext] at this
      exact cnext_ne_cprev hV.len_ge i this
    have h4 : cnext (cnext i) ≠ cnext i := cnext_ne_self (by have := hV.len_ge; omega) (cnext i)
    have hpos := hV.pos i (cnext (cnext i)) h3 h4
    rw [hij, ccw_self_left] at hpos
    exact lt_irrefl _ hpos
  · have hpos := hV.pos i j (Ne.symm hne) h2
    rw [← hij, ccw_self_outer] at hpos
    exact lt_irrefl _ hpos

private lemma IsConvexPoly.mem_convPoly_vert {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    (j : Fin V.length) : V.get j ∈ convPoly V := by
  intro i
  by_cases h1 : j = i
  · subst h1; rw [ccw_self_outer]
  · by_cases h2 : j = cnext i
    · subst h2; rw [ccw_self_right]
    · exact le_of_lt (hV.pos i j h1 h2)

private lemma convex_convPoly (V : List (ℝ × ℝ)) : Convex ℝ (convPoly V) := by
  have : convPoly V = ⋂ i : Fin V.length, {p | (0 : ℝ) ≤ ccw (V.get i) (V.get (cnext i)) p} := by
    ext p; simp [convPoly]
  rw [this]
  exact convex_iInter fun i => convex_ccw_nonneg _ _

private lemma convex_intPoly (V : List (ℝ × ℝ)) : Convex ℝ (intPoly V) := by
  have : intPoly V = ⋂ i : Fin V.length, {p | (0 : ℝ) < ccw (V.get i) (V.get (cnext i)) p} := by
    ext p; simp [intPoly]
  rw [this]
  exact convex_iInter fun i => convex_ccw_pos _ _

private lemma IsConvexPoly.convexHull_subset_convPoly {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) :
    convexHull ℝ (V.toFinset : Set (ℝ × ℝ)) ⊆ convPoly V := by
  refine convexHull_min ?_ (convex_convPoly V)
  intro p hp
  simp only [Finset.mem_coe, List.mem_toFinset] at hp
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
  exact hV.mem_convPoly_vert j

private lemma IsConvexPoly.ccw_ordered_triple {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < V.length) :
    (0 : ℝ) < ccw (V.get ⟨0, by have := hV.len_ge; omega⟩)
                  (V.get ⟨k, by omega⟩) (V.get ⟨k + 1, hk2⟩) := by
  have hn := hV.len_ge
  let i0 : Fin V.length := ⟨0, by omega⟩
  let ik : Fin V.length := ⟨k, by omega⟩
  let ik1 : Fin V.length := ⟨k + 1, hk2⟩
  have hnext : cnext ik = ik1 := by
    ext; simp [cnext, ik, ik1, Nat.mod_eq_of_lt hk2]
  have h01 : i0 ≠ ik := by intro h; have := congrArg Fin.val h; simp [i0, ik] at this; omega
  have h02 : i0 ≠ cnext ik := by
    rw [hnext]; intro h; have := congrArg Fin.val h; simp [i0, ik1] at this
  have hpos := hV.pos ik i0 h01 h02
  rw [hnext] at hpos
  rwa [ccw_cycle, ccw_cycle] at hpos

private lemma IsConvexPoly.convPoly_eq_convexHull {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) :
    convPoly V = convexHull ℝ (V.toFinset : Set (ℝ × ℝ)) := by
  refine Set.Subset.antisymm ?_ hV.convexHull_subset_convPoly
  intro p hp
  have hn := hV.len_ge
  let i0 : Fin V.length := ⟨0, by omega⟩
  let ilast : Fin V.length := ⟨V.length - 1, by omega⟩
  have hnext0 : cnext i0 = ⟨1, by omega⟩ := by
    ext; simp [cnext, i0, Nat.mod_eq_of_lt (by omega : 1 < V.length)]
  have hnextlast : cnext ilast = i0 := by
    ext; simp [cnext, ilast, i0, Nat.sub_add_cancel (by omega : 1 ≤ V.length)]
  have hge1 : (0 : ℝ) ≤ ccw (V.get i0) (V.get ⟨1, by omega⟩) p := by
    have h := hp i0; rwa [hnext0] at h
  have hlelast : ccw (V.get i0) (V.get ilast) p ≤ (0 : ℝ) := by
    have h := hp ilast; rw [hnextlast] at h
    have : ccw (V.get ilast) (V.get i0) p = -ccw (V.get i0) (V.get ilast) p := ccw_swap_first _ _ _
    linarith
  have hex : ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < V.length),
      (0 : ℝ) ≤ ccw (V.get i0) (V.get ⟨k, by omega⟩) p ∧
      ccw (V.get i0) (V.get ⟨k + 1, hk2⟩) p ≤ (0 : ℝ) := by
    have haux : ∀ (m : ℕ) (hm2 : 2 ≤ m) (hm : m < V.length),
        ccw (V.get i0) (V.get ⟨m, hm⟩) p ≤ (0 : ℝ) →
        ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < V.length),
          (0 : ℝ) ≤ ccw (V.get i0) (V.get ⟨k, by omega⟩) p ∧
          ccw (V.get i0) (V.get ⟨k + 1, hk2⟩) p ≤ (0 : ℝ) := by
      intro m
      induction m with
      | zero => intro h2; omega
      | succ m ih =>
        intro h2 hm hle
        by_cases hm1 : m = 1
        · subst hm1
          exact ⟨1, le_rfl, hm, hge1, hle⟩
        · by_cases hmid : ccw (V.get i0) (V.get ⟨m, by omega⟩) p ≤ (0 : ℝ)
          · exact ih (by omega) (by omega) hmid
          · push Not at hmid
            exact ⟨m, by omega, hm, le_of_lt hmid, hle⟩
    exact haux (V.length - 1) (by omega) (by omega) hlelast
  obtain ⟨k, hk1, hk2, h1, h3'⟩ := hex
  have htri : (0 : ℝ) < ccw (V.get i0) (V.get ⟨k, by omega⟩) (V.get ⟨k + 1, hk2⟩) :=
    hV.ccw_ordered_triple hk1 hk2
  have h2 : (0 : ℝ) ≤ ccw (V.get ⟨k, by omega⟩) (V.get ⟨k + 1, hk2⟩) p := by
    let ik : Fin V.length := ⟨k, by omega⟩
    have hnext : cnext ik = ⟨k + 1, hk2⟩ := by
      ext; simp [cnext, ik, Nat.mod_eq_of_lt hk2]
    have h := hp ik
    rwa [hnext] at h
  have h3 : (0 : ℝ) ≤ ccw (V.get ⟨k + 1, hk2⟩) (V.get i0) p := by
    have : ccw (V.get ⟨k + 1, hk2⟩) (V.get i0) p = -ccw (V.get i0) (V.get ⟨k + 1, hk2⟩) p :=
      ccw_swap_first _ _ _
    linarith
  have hmem := mem_convexHull_triangle_of_ccw htri h1 h2 h3
  refine convexHull_mono ?_ hmem
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  simp only [Finset.mem_coe, List.mem_toFinset]
  rcases hx with rfl | rfl | rfl <;> exact List.get_mem _ _

private lemma IsConvexPoly.convexIndependent {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) :
    ConvexIndependent ℝ ((↑) : ↥(V.toFinset : Set (ℝ × ℝ)) → ℝ × ℝ) := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hcontra
  have hi_mem : (i : ℝ × ℝ) ∈ V := List.mem_toFinset.mp (Finset.mem_coe.mp i.2)
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hi_mem
  let f : ℝ × ℝ → ℝ := fun p =>
    ccw (V.get (cprev idx)) (V.get idx) p + ccw (V.get idx) (V.get (cnext idx)) p
  have hf_conv : Convex ℝ {p : ℝ × ℝ | (0 : ℝ) < f p} := by
    intro x hx y hy a b ha hb hab
    change (0 : ℝ) < f (a • x + b • y)
    dsimp only [f]
    rw [ccw_affine_combo _ _ x y a b hab, ccw_affine_combo _ _ x y a b hab]
    have hrew : a * ccw (V.get (cprev idx)) (V.get idx) x + b * ccw (V.get (cprev idx)) (V.get idx) y +
        (a * ccw (V.get idx) (V.get (cnext idx)) x + b * ccw (V.get idx) (V.get (cnext idx)) y) =
        a * f x + b * f y := by dsimp only [f]; ring
    rw [hrew]
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; simpa using hy
    · have hap : (0 : ℝ) < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact add_pos_of_pos_of_nonneg (mul_pos hap hx) (mul_nonneg hb (le_of_lt hy))
  have hsub : ((↑) '' (s \ ({i} : Set ↥(V.toFinset : Set (ℝ × ℝ))))) ⊆ {p | (0 : ℝ) < f p} := by
    rintro p ⟨j, ⟨_, hjne⟩, rfl⟩
    have hj_mem : (j : ℝ × ℝ) ∈ V := List.mem_toFinset.mp (Finset.mem_coe.mp j.2)
    obtain ⟨jdx, hjdx⟩ := List.mem_iff_get.mp hj_mem
    have hj_ne_idx : jdx ≠ idx := by
      intro heq
      apply hjne
      simp only [Set.mem_singleton_iff]
      apply Subtype.ext
      rw [← hjdx, ← hidx, heq]
    have hmem_conv : V.get jdx ∈ convPoly V := hV.mem_convPoly_vert jdx
    have h1 : (0 : ℝ) ≤ ccw (V.get (cprev idx)) (V.get idx) (V.get jdx) := by
      have h := hmem_conv (cprev idx)
      rwa [cnext_cprev] at h
    have h2 : (0 : ℝ) ≤ ccw (V.get idx) (V.get (cnext idx)) (V.get jdx) := hmem_conv idx
    change (0 : ℝ) < f (j : ℝ × ℝ)
    rw [← hjdx]
    dsimp only [f]
    by_cases hjn : jdx = cnext idx
    · subst hjn
      have hne1 : cnext idx ≠ cprev idx := cnext_ne_cprev hV.len_ge idx
      have hne2 : cnext idx ≠ cnext (cprev idx) := by
        rw [cnext_cprev]; exact cnext_ne_self (by have := hV.len_ge; omega) idx
      have hpos := hV.pos (cprev idx) (cnext idx) hne1 hne2
      rw [cnext_cprev] at hpos
      linarith
    · have hpos := hV.pos idx jdx hj_ne_idx hjn
      linarith
  have hfpos : (0 : ℝ) < f (i : ℝ × ℝ) := convexHull_min hsub hf_conv hcontra
  have hfzero : f (i : ℝ × ℝ) = 0 := by
    rw [← hidx]
    dsimp only [f]
    rw [ccw_self_right, ccw_self_outer, add_zero]
  linarith

private lemma hasEmptyPentagon_of_isConvexPoly {P : Finset (ℝ × ℝ)} {V : List (ℝ × ℝ)}
    (hV : IsConvexPoly V) (hlen : V.length = 5) (hsub : ∀ v ∈ V, v ∈ P)
    (hempty : ∀ p ∈ P, p ∈ convPoly V → p ∈ V) : HasEmptyPentagon P := by
  refine ⟨V.toFinset, ?_, ?_, hV.convexIndependent, ?_⟩
  · intro x hx
    exact hsub x (List.mem_toFinset.mp hx)
  · rw [List.toFinset_card_of_nodup hV.nodup, hlen]
  · intro p hp hconv
    rw [← hV.convPoly_eq_convexHull] at hconv
    exact List.mem_toFinset.mpr (hempty p hp hconv)

private lemma IsConvexPoly.intPoly_subset_convPoly {V : List (ℝ × ℝ)} :
    intPoly V ⊆ convPoly V :=
  fun _ hp i => le_of_lt (hp i)

private lemma IsConvexPoly.bdryPoly_subset_convPoly {V : List (ℝ × ℝ)} :
    bdryPoly V ⊆ convPoly V :=
  fun _ hp => hp.1

private lemma IsConvexPoly.not_mem_bdryPoly_of_intPoly {V : List (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ intPoly V) : p ∉ bdryPoly V := by
  rintro ⟨_, i, hi⟩
  exact ne_of_gt (hp i) hi

private lemma IsConvexPoly.mem_convPoly_iff {V : List (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ convPoly V ↔ p ∈ intPoly V ∨ p ∈ bdryPoly V := by
  constructor
  · intro hp
    by_cases h : ∀ i : Fin V.length, (0 : ℝ) < ccw (V.get i) (V.get (cnext i)) p
    · exact Or.inl h
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Or.inr ⟨hp, i, le_antisymm hi (hp i)⟩
  · rintro (h | h)
    · exact IsConvexPoly.intPoly_subset_convPoly h
    · exact h.1

private lemma IsConvexPoly.vert_mem_bdryPoly {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    (i : Fin V.length) : V.get i ∈ bdryPoly V :=
  ⟨hV.mem_convPoly_vert i, i, ccw_self_outer _ _⟩

private lemma IsConvexPoly.edge_ne {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    (i : Fin V.length) : V.get i ≠ V.get (cnext i) := by
  intro h
  have hne : cnext i ≠ i := cnext_ne_self (by have := hV.len_ge; omega) i
  have hinj := List.nodup_iff_injective_get.mp hV.nodup
  exact hne (hinj h.symm)

private lemma IsConvexPoly.ccw_cprev_self_cnext {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    (i : Fin V.length) : (0 : ℝ) < ccw (V.get (cprev i)) (V.get i) (V.get (cnext i)) := by
  have h1 : cnext i ≠ cprev i := cnext_ne_cprev hV.len_ge i
  have h2 : cnext i ≠ cnext (cprev i) := by
    rw [cnext_cprev]; exact cnext_ne_self (by have := hV.len_ge; omega) i
  have hpos := hV.pos (cprev i) (cnext i) h1 h2
  rwa [cnext_cprev] at hpos

private lemma ccw_on_line_scale {a b p q : ℝ × ℝ} (hab : a ≠ b)
    (hp : ccw a b p = 0) (hq : ccw a b q = 0) :
    ∃ s t : ℝ, (p = q ↔ s = t) ∧ ∀ x : ℝ × ℝ, ccw p q x = (t - s) * ccw a b x := by
  obtain ⟨s, hs1, hs2⟩ := exists_param_of_ccw_zero hab hp
  obtain ⟨t, ht1, ht2⟩ := exists_param_of_ccw_zero hab hq
  refine ⟨s, t, ?_, ?_⟩
  · constructor
    · intro hpq
      by_contra hst
      apply hab
      have h1 : (s - t) * (b.1 - a.1) = 0 := by
        have := congrArg Prod.fst hpq; linarith
      have h2 : (s - t) * (b.2 - a.2) = 0 := by
        have := congrArg Prod.snd hpq; linarith
      have hne : s - t ≠ 0 := sub_ne_zero.mpr hst
      have hb1 : b.1 - a.1 = 0 := (mul_eq_zero.mp h1).resolve_left hne
      have hb2 : b.2 - a.2 = 0 := (mul_eq_zero.mp h2).resolve_left hne
      ext <;> linarith
    · intro hst; subst hst; ext <;> linarith
  · intro x; unfold ccw; rw [hs1, hs2, ht1, ht2]; ring

/-- Two distinct edge lines of a strictly convex polygon meet in at most one point. -/
private lemma IsConvexPoly.two_edge_lines_eq {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    {i j : Fin V.length} (hij : i ≠ j) {p q : ℝ × ℝ}
    (hip : ccw (V.get i) (V.get (cnext i)) p = 0)
    (hiq : ccw (V.get i) (V.get (cnext i)) q = 0)
    (hjp : ccw (V.get j) (V.get (cnext j)) p = 0)
    (hjq : ccw (V.get j) (V.get (cnext j)) q = 0) :
    p = q := by
  by_contra hpq
  obtain ⟨si, ti, hsti, hscale_i⟩ := ccw_on_line_scale (hV.edge_ne i) hip hiq
  obtain ⟨sj, tj, hstj, hscale_j⟩ := ccw_on_line_scale (hV.edge_ne j) hjp hjq
  have hne_i : ti - si ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt hsti.mpr hpq))
  have hvj : ccw (V.get i) (V.get (cnext i)) (V.get j) = 0 := by
    have h1 := hscale_j (V.get j)
    rw [ccw_self_outer, mul_zero] at h1
    have h2 := hscale_i (V.get j)
    rw [h1] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left hne_i
  have hvjn : ccw (V.get i) (V.get (cnext i)) (V.get (cnext j)) = 0 := by
    have h1 := hscale_j (V.get (cnext j))
    rw [ccw_self_right, mul_zero] at h1
    have h2 := hscale_i (V.get (cnext j))
    rw [h1] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left hne_i
  have hj_or : j = i ∨ j = cnext i := by
    by_contra h
    push Not at h
    exact ne_of_gt (hV.pos i j h.1 h.2) hvj
  have hjn_or : cnext j = i ∨ cnext j = cnext i := by
    by_contra h
    push Not at h
    exact ne_of_gt (hV.pos i (cnext j) h.1 h.2) hvjn
  rcases hj_or with rfl | rfl
  · exact hij rfl
  · rcases hjn_or with h1 | h2
    · have := congrArg cprev h1
      rw [cprev_cnext] at this
      exact cnext_ne_cprev hV.len_ge i this
    · exact cnext_ne_self (by have := hV.len_ge; omega) (cnext i) h2

/-- Number of points of `P` on `bdryPoly V` is at most `V.length * k`. -/
private lemma IsConvexPoly.bdry_card_le {k : ℕ} {P : Finset (ℝ × ℝ)}
    (hcol : ¬ HasCollinear k P) {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) :
    #(P.filter (fun p => p ∈ bdryPoly V)) ≤ V.length * k := by
  have hsub : P.filter (fun p => p ∈ bdryPoly V) ⊆
      (Finset.univ : Finset (Fin V.length)).biUnion
        (fun i => P.filter (fun p => ccw (V.get i) (V.get (cnext i)) p = 0)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_biUnion]
    obtain ⟨_, i, hi⟩ := hp.2
    exact ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hp.1, hi⟩⟩
  calc #(P.filter (fun p => p ∈ bdryPoly V))
      ≤ #((Finset.univ : Finset (Fin V.length)).biUnion
            (fun i => P.filter (fun p => ccw (V.get i) (V.get (cnext i)) p = 0))) :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : Fin V.length, #(P.filter (fun p => ccw (V.get i) (V.get (cnext i)) p = 0)) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin V.length, k :=
        Finset.sum_le_sum fun i _ => le_of_lt (card_line_lt hcol (hV.edge_ne i))
    _ = V.length * k := by simp

private lemma hasMutuallyVisible_of_hasEmptyPentagon {P : Finset (ℝ × ℝ)}
    (h : HasEmptyPentagon P) : HasMutuallyVisible 5 P := by
  obtain ⟨S, hSP, hScard, hSconv, hSempty⟩ := h
  refine ⟨S, hSP, hScard, ?_⟩
  intro u hu v hv huv w hwP hwseg
  have hw_conv : w ∈ convexHull ℝ ({u, v} : Set (ℝ × ℝ)) := by
    rw [convexHull_pair]
    exact openSegment_subset_segment ℝ u v hwseg
  have hw_Sconv : w ∈ convexHull ℝ (S : Set (ℝ × ℝ)) :=
    convexHull_mono (by intro x hx; rcases hx with rfl | rfl <;> assumption) hw_conv
  have hwS : w ∈ S := hSempty w hwP hw_Sconv
  rcases hwseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have hwu : w ≠ u := by
    intro hEq; subst hEq
    apply huv
    ext
    · have h1 := congrArg Prod.fst hcomb
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
      have : b * (v.1 - w.1) = 0 := by linear_combination h1 - w.1 * hab
      have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hb)
      linarith
    · have h2 := congrArg Prod.snd hcomb
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
      have : b * (v.2 - w.2) = 0 := by linear_combination h2 - w.2 * hab
      have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hb)
      linarith
  have hwv : w ≠ v := by
    intro hEq; subst hEq
    apply huv
    ext
    · have h1 := congrArg Prod.fst hcomb
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
      have : a * (u.1 - w.1) = 0 := by linear_combination h1 - w.1 * hab
      have := (mul_eq_zero.mp this).resolve_left (ne_of_gt ha)
      linarith
    · have h2 := congrArg Prod.snd hcomb
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
      have : a * (u.2 - w.2) = 0 := by linear_combination h2 - w.2 * hab
      have := (mul_eq_zero.mp this).resolve_left (ne_of_gt ha)
      linarith
  rw [convexIndependent_iff_notMem_convexHull_sdiff] at hSconv
  apply hSconv ⟨w, hwS⟩ Set.univ
  refine convexHull_mono ?_ hw_conv
  intro x hx
  rcases hx with hxu | hxv
  · rw [hxu]
    exact ⟨⟨u, hu⟩, ⟨Set.mem_univ _, by intro heq; exact hwu (congrArg Subtype.val heq).symm⟩, rfl⟩
  · rw [hxv]
    exact ⟨⟨v, hv⟩, ⟨Set.mem_univ _, by intro heq; exact hwv (congrArg Subtype.val heq).symm⟩, rfl⟩


/-! ### Stage 2: Cyclic indexing, φ-unimodality, hullVerts, and Cone-Escape -/

private def cadd {n : ℕ} (i : Fin n) (k : ℕ) : Fin n :=
  ⟨(i.1 + k) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))⟩

private def cdist {n : ℕ} (i j : Fin n) : ℕ :=
  (j.1 + n - i.1) % n

private lemma cadd_zero {n : ℕ} (i : Fin n) : cadd i 0 = i := by
  ext; simp [cadd, Nat.mod_eq_of_lt i.2]

private lemma cadd_one {n : ℕ} (i : Fin n) : cadd i 1 = cnext i := by
  ext; simp [cadd, cnext]

private lemma cadd_add {n : ℕ} (i : Fin n) (a b : ℕ) : cadd (cadd i a) b = cadd i (a + b) := by
  ext; simp [cadd, Nat.add_assoc]

private lemma cadd_succ {n : ℕ} (i : Fin n) (k : ℕ) : cadd i (k + 1) = cnext (cadd i k) := by
  rw [← cadd_one, cadd_add]

private lemma cprev_cadd_succ {n : ℕ} (i : Fin n) (k : ℕ) : cprev (cadd i (k + 1)) = cadd i k := by
  rw [cadd_succ, cprev_cnext]

private lemma cadd_self {n : ℕ} (i : Fin n) : cadd i n = i := by
  ext; simp [cadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma cdist_lt {n : ℕ} (i j : Fin n) : cdist i j < n :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))

private lemma cadd_cdist {n : ℕ} (i j : Fin n) : cadd i (cdist i j) = j := by
  ext
  have hi : i.1 < n := i.2
  have hj : j.1 < n := j.2
  simp only [cadd, cdist]
  rw [Nat.add_mod_mod]
  have h : i.1 + (j.1 + n - i.1) = j.1 + n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma cdist_cadd_of_lt {n : ℕ} (i : Fin n) {k : ℕ} (hk : k < n) :
    cdist i (cadd i k) = k := by
  have hi : i.1 < n := i.2
  simp only [cdist, cadd]
  by_cases hlt : i.1 + k < n
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : i.1 + k + n - i.1 = k + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hmod : (i.1 + k) % n = i.1 + k - n := by
      have hsub : i.1 + k = (i.1 + k - n) + n := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h1 : i.1 + k - n + n - i.1 = k := by omega
    rw [h1, Nat.mod_eq_of_lt hk]

private lemma cadd_inj_of_lt {n : ℕ} (i : Fin n) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : cadd i a = cadd i b) : a = b := by
  have := congrArg (cdist i) h
  rwa [cdist_cadd_of_lt i ha, cdist_cadd_of_lt i hb] at this

private lemma cdist_eq_zero_iff {n : ℕ} (i j : Fin n) : cdist i j = 0 ↔ j = i := by
  constructor
  · intro h
    have := cadd_cdist i j
    rw [h, cadd_zero] at this
    exact this.symm
  · rintro rfl
    have hpos : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 j)
    have := cdist_cadd_of_lt j (k := 0) hpos
    rwa [cadd_zero] at this

private lemma cdist_add_symm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cdist i j + cdist j i = n := by
  have hi : i.1 < n := i.2
  have hj : j.1 < n := j.2
  have hval : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  simp only [cdist]
  by_cases hlt : i.1 < j.1
  · have h1 : (j.1 + n - i.1) % n = j.1 - i.1 := by
      have : j.1 + n - i.1 = (j.1 - i.1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (i.1 + n - j.1) % n = i.1 + n - j.1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  · have hgt : j.1 < i.1 := by omega
    have h1 : (j.1 + n - i.1) % n = j.1 + n - i.1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (i.1 + n - j.1) % n = i.1 - j.1 := by
      have : i.1 + n - j.1 = (i.1 - j.1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega

private lemma cdist_self_cprev {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    cdist i (cprev i) = n - 1 := by
  have h1 : cadd i (n - 1) = cprev i := by
    have hcn : cnext (cadd i (n - 1)) = i := by
      rw [← cadd_succ, Nat.sub_add_cancel (by omega : 1 ≤ n), cadd_self]
    have := congrArg cprev hcn
    rwa [cprev_cnext] at this
  rw [← h1, cdist_cadd_of_lt i (by omega)]

private lemma cdist_triangle_of_lt {n : ℕ} (i j k : Fin n) (h : cdist i j ≤ cdist i k) :
    cdist i j + cdist j k = cdist i k := by
  have h1 : cadd j (cdist i k - cdist i j) = k := by
    calc cadd j (cdist i k - cdist i j)
        = cadd (cadd i (cdist i j)) (cdist i k - cdist i j) := by rw [cadd_cdist]
      _ = cadd i (cdist i j + (cdist i k - cdist i j)) := cadd_add _ _ _
      _ = cadd i (cdist i k) := by rw [Nat.add_sub_cancel' h]
      _ = k := cadd_cdist i k
  have hlt : cdist i k - cdist i j < n := lt_of_le_of_lt (Nat.sub_le _ _) (cdist_lt i k)
  have h2 : cdist j k = cdist i k - cdist i j := by
    conv_lhs => rw [← h1]
    exact cdist_cadd_of_lt j hlt
  omega

/-- Five-point Cramer identity for `ccw`. -/
private lemma ccw_cramer (a p q s r : ℝ × ℝ) :
    ccw p q s * ccw a q r = ccw p q r * ccw a q s + ccw q s r * ccw a q p := by
  unfold ccw; ring

private def phiL (V : List (ℝ × ℝ)) (a : ℝ × ℝ) (m : Fin V.length) (x : ℝ × ℝ) : ℝ :=
  ccw (V.get (m)) (V.get (cnext m)) x - ccw (V.get (m)) (V.get (cnext m)) a

private def phiN (V : List (ℝ × ℝ)) (a : ℝ × ℝ) (m : Fin V.length) (x : ℝ × ℝ) : ℝ :=
  ((V.get (cnext m)).1 - (V.get (m)).1) * (x.1 - a.1) + ((V.get (cnext m)).2 - (V.get (m)).2) * (x.2 - a.2)

private noncomputable def phiVal (V : List (ℝ × ℝ)) (a : ℝ × ℝ) (m : Fin V.length) (x : ℝ × ℝ) : ℝ :=
  phiN V a m x / phiL V a m x

private def edgeSq (V : List (ℝ × ℝ)) (m : Fin V.length) : ℝ :=
  ((V.get (cnext m)).1 - (V.get (m)).1) ^ 2 + ((V.get (cnext m)).2 - (V.get (m)).2) ^ 2

private lemma IsConvexPoly.edgeSq_pos {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) (m : Fin V.length) :
    0 < edgeSq V m := by
  unfold edgeSq
  have hne := hV.edge_ne m
  have h1 : 0 ≤ ((V.get (cnext m)).1 - (V.get (m)).1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ((V.get (cnext m)).2 - (V.get (m)).2) ^ 2 := sq_nonneg _
  by_contra hle
  push Not at hle
  have hz1 : (V.get (cnext m)).1 - (V.get (m)).1 = 0 := by nlinarith
  have hz2 : (V.get (cnext m)).2 - (V.get (m)).2 = 0 := by nlinarith
  apply hne; ext <;> linarith

private lemma phiL_pos_of_mem_convPoly {V : List (ℝ × ℝ)} {a x : ℝ × ℝ} {m : Fin V.length}
    (hm : ccw (V.get (m)) (V.get (cnext m)) a < 0) (hx : x ∈ convPoly V) :
    0 < phiL V a m x := by
  unfold phiL
  have := hx m
  linarith

private lemma ccw_eq_phi_diff (V : List (ℝ × ℝ)) (a : ℝ × ℝ) (m : Fin V.length) {x y : ℝ × ℝ}
    (hx : phiL V a m x ≠ 0) (hy : phiL V a m y ≠ 0) :
    edgeSq V m * ccw a x y =
      phiL V a m x * phiL V a m y * (phiVal V a m x - phiVal V a m y) := by
  unfold phiVal
  have h1 : phiL V a m x * phiL V a m y * (phiN V a m x / phiL V a m x - phiN V a m y / phiL V a m y) =
      phiN V a m x * phiL V a m y - phiN V a m y * phiL V a m x := by
    field_simp [hx, hy]
  rw [h1]
  unfold edgeSq phiN phiL ccw
  ring

private lemma ccw_pos_iff_phi {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) {a x y : ℝ × ℝ}
    {m : Fin V.length} (hm : ccw (V.get (m)) (V.get (cnext m)) a < 0)
    (hx : x ∈ convPoly V) (hy : y ∈ convPoly V) :
    0 < ccw a x y ↔ phiVal V a m y < phiVal V a m x := by
  have hE := hV.edgeSq_pos m
  have hLx := phiL_pos_of_mem_convPoly hm hx
  have hLy := phiL_pos_of_mem_convPoly hm hy
  have hid := ccw_eq_phi_diff V a m (ne_of_gt hLx) (ne_of_gt hLy)
  have hL : (0 : ℝ) < phiL V a m x * phiL V a m y := mul_pos hLx hLy
  constructor <;> intro h <;> nlinarith

private lemma ccw_neg_iff_phi {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) {a x y : ℝ × ℝ}
    {m : Fin V.length} (hm : ccw (V.get (m)) (V.get (cnext m)) a < 0)
    (hx : x ∈ convPoly V) (hy : y ∈ convPoly V) :
    ccw a x y < 0 ↔ phiVal V a m x < phiVal V a m y := by
  have hE := hV.edgeSq_pos m
  have hLx := phiL_pos_of_mem_convPoly hm hx
  have hLy := phiL_pos_of_mem_convPoly hm hy
  have hid := ccw_eq_phi_diff V a m (ne_of_gt hLx) (ne_of_gt hLy)
  have hL : (0 : ℝ) < phiL V a m x * phiL V a m y := mul_pos hLx hLy
  constructor <;> intro h <;> nlinarith

private lemma ccw_nonneg_iff_phi {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) {a x y : ℝ × ℝ}
    {m : Fin V.length} (hm : ccw (V.get (m)) (V.get (cnext m)) a < 0)
    (hx : x ∈ convPoly V) (hy : y ∈ convPoly V) :
    0 ≤ ccw a x y ↔ phiVal V a m y ≤ phiVal V a m x := by
  have hE := hV.edgeSq_pos m
  have hLx := phiL_pos_of_mem_convPoly hm hx
  have hLy := phiL_pos_of_mem_convPoly hm hy
  have hid := ccw_eq_phi_diff V a m (ne_of_gt hLx) (ne_of_gt hLy)
  have hL : (0 : ℝ) < phiL V a m x * phiL V a m y := mul_pos hLx hLy
  constructor <;> intro h <;> nlinarith

private lemma ccw_nonpos_iff_phi {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) {a x y : ℝ × ℝ}
    {m : Fin V.length} (hm : ccw (V.get (m)) (V.get (cnext m)) a < 0)
    (hx : x ∈ convPoly V) (hy : y ∈ convPoly V) :
    ccw a x y ≤ 0 ↔ phiVal V a m x ≤ phiVal V a m y := by
  have hE := hV.edgeSq_pos m
  have hLx := phiL_pos_of_mem_convPoly hm hx
  have hLy := phiL_pos_of_mem_convPoly hm hy
  have hid := ccw_eq_phi_diff V a m (ne_of_gt hLx) (ne_of_gt hLy)
  have hL : (0 : ℝ) < phiL V a m x * phiL V a m y := mul_pos hLx hLy
  constructor <;> intro h <;> nlinarith

private lemma ccw_zero_iff_phi {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) {a x y : ℝ × ℝ}
    {m : Fin V.length} (hm : ccw (V.get (m)) (V.get (cnext m)) a < 0)
    (hx : x ∈ convPoly V) (hy : y ∈ convPoly V) :
    ccw a x y = 0 ↔ phiVal V a m x = phiVal V a m y := by
  have hE := hV.edgeSq_pos m
  have hLx := phiL_pos_of_mem_convPoly hm hx
  have hLy := phiL_pos_of_mem_convPoly hm hy
  have hid := ccw_eq_phi_diff V a m (ne_of_gt hLx) (ne_of_gt hLy)
  have hL : (0 : ℝ) < phiL V a m x * phiL V a m y := mul_pos hLx hLy
  constructor <;> intro h <;> nlinarith

private lemma phi_local_min_is_global {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) {a : ℝ × ℝ}
    {m : Fin V.length} (hm : ccw (V.get (m)) (V.get (cnext m)) a < 0) (k : Fin V.length)
    (hprev : phiVal V a m (V.get (k)) ≤ phiVal V a m (V.get (cprev k)))
    (hnext : phiVal V a m (V.get (k)) ≤ phiVal V a m (V.get (cnext k))) :
    ∀ r : Fin V.length, phiVal V a m (V.get (k)) ≤ phiVal V a m (V.get (r)) := by
  intro r
  rw [← ccw_nonpos_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert r)]
  have h1 : ccw a (V.get (k)) (V.get (cprev k)) ≤ 0 :=
    (ccw_nonpos_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cprev k))).mpr hprev
  have h2 : ccw a (V.get (k)) (V.get (cnext k)) ≤ 0 :=
    (ccw_nonpos_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cnext k))).mpr hnext
  have hD : 0 < ccw (V.get (cprev k)) (V.get (k)) (V.get (cnext k)) := hV.ccw_cprev_self_cnext k
  have hα : 0 ≤ ccw (V.get (cprev k)) (V.get (k)) (V.get (r)) := by
    have := hV.mem_convPoly_vert r (cprev k); rwa [cnext_cprev] at this
  have hβ : 0 ≤ ccw (V.get (k)) (V.get (cnext k)) (V.get (r)) := hV.mem_convPoly_vert r k
  have hid := ccw_cramer a (V.get (cprev k)) (V.get (k)) (V.get (cnext k)) (V.get (r))
  nlinarith

private lemma phi_local_max_is_global {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) {a : ℝ × ℝ}
    {m : Fin V.length} (hm : ccw (V.get (m)) (V.get (cnext m)) a < 0) (k : Fin V.length)
    (hprev : phiVal V a m (V.get (cprev k)) ≤ phiVal V a m (V.get (k)))
    (hnext : phiVal V a m (V.get (cnext k)) ≤ phiVal V a m (V.get (k))) :
    ∀ r : Fin V.length, phiVal V a m (V.get (r)) ≤ phiVal V a m (V.get (k)) := by
  intro r
  rw [← ccw_nonneg_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert r)]
  have h1 : 0 ≤ ccw a (V.get (k)) (V.get (cprev k)) :=
    (ccw_nonneg_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cprev k))).mpr hprev
  have h2 : 0 ≤ ccw a (V.get (k)) (V.get (cnext k)) :=
    (ccw_nonneg_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cnext k))).mpr hnext
  have hD : 0 < ccw (V.get (cprev k)) (V.get (k)) (V.get (cnext k)) := hV.ccw_cprev_self_cnext k
  have hα : 0 ≤ ccw (V.get (cprev k)) (V.get (k)) (V.get (r)) := by
    have := hV.mem_convPoly_vert r (cprev k); rwa [cnext_cprev] at this
  have hβ : 0 ≤ ccw (V.get (k)) (V.get (cnext k)) (V.get (r)) := hV.mem_convPoly_vert r k
  have hid := ccw_cramer a (V.get (cprev k)) (V.get (k)) (V.get (cnext k)) (V.get (r))
  nlinarith

private lemma phi_not_three_equal {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) {a : ℝ × ℝ}
    {m : Fin V.length} (hm : ccw (V.get (m)) (V.get (cnext m)) a < 0) (k : Fin V.length) :
    ¬ (phiVal V a m (V.get (cprev k)) = phiVal V a m (V.get (k)) ∧
       phiVal V a m (V.get (k)) = phiVal V a m (V.get (cnext k))) := by
  rintro ⟨h1, h2⟩
  have hne : a ≠ (V.get (k)) := by
    intro h; subst h
    have := hV.mem_convPoly_vert k m; linarith
  have hc1 : ccw a (V.get (k)) (V.get (cprev k)) = 0 :=
    (ccw_zero_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cprev k))).mpr h1.symm
  have hc2 : ccw a (V.get (k)) (V.get (cnext k)) = 0 :=
    (ccw_zero_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cnext k))).mpr h2
  obtain ⟨s, hs1, hs2⟩ := exists_param_of_ccw_zero hne hc1
  obtain ⟨t, ht1, ht2⟩ := exists_param_of_ccw_zero hne hc2
  have hD0 : ccw (V.get (cprev k)) (V.get (k)) (V.get (cnext k)) = 0 := by
    unfold ccw; rw [hs1, hs2, ht1, ht2]; ring
  exact ne_of_gt (hV.ccw_cprev_self_cnext k) hD0

private lemma phi_global_min_adj {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) {a : ℝ × ℝ}
    {m : Fin V.length} (hm : ccw (V.get (m)) (V.get (cnext m)) a < 0) {k r : Fin V.length}
    (hk : ∀ j : Fin V.length, phiVal V a m (V.get (k)) ≤ phiVal V a m (V.get (j)))
    (hr : phiVal V a m (V.get (r)) = phiVal V a m (V.get (k))) :
    r = k ∨ r = cprev k ∨ r = cnext k := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3⟩
  have hα : 0 < ccw (V.get (cprev k)) (V.get (k)) (V.get (r)) := by
    have := hV.pos (cprev k) r h2 (by rwa [cnext_cprev])
    rwa [cnext_cprev] at this
  have hβ : 0 < ccw (V.get (k)) (V.get (cnext k)) (V.get (r)) := hV.pos k r h1 h3
  have hc1 : ccw a (V.get (k)) (V.get (cprev k)) ≤ 0 :=
    (ccw_nonpos_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cprev k))).mpr (hk (cprev k))
  have hc2 : ccw a (V.get (k)) (V.get (cnext k)) ≤ 0 :=
    (ccw_nonpos_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cnext k))).mpr (hk (cnext k))
  have hcr : ccw a (V.get (k)) (V.get (r)) = 0 :=
    (ccw_zero_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert r)).mpr hr.symm
  have hid := ccw_cramer a (V.get (cprev k)) (V.get (k)) (V.get (cnext k)) (V.get (r))
  rw [hcr, mul_zero] at hid
  have hz1 : ccw a (V.get (k)) (V.get (cnext k)) = 0 := by nlinarith
  have hz2 : ccw a (V.get (k)) (V.get (cprev k)) = 0 := by nlinarith
  have hp1 : phiVal V a m (V.get (cprev k)) = phiVal V a m (V.get (k)) :=
    ((ccw_zero_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cprev k))).mp hz2).symm
  have hp2 : phiVal V a m (V.get (k)) = phiVal V a m (V.get (cnext k)) :=
    (ccw_zero_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cnext k))).mp hz1
  exact phi_not_three_equal hV hm k ⟨hp1, hp2⟩

private lemma phi_global_max_adj {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) {a : ℝ × ℝ}
    {m : Fin V.length} (hm : ccw (V.get (m)) (V.get (cnext m)) a < 0) {k r : Fin V.length}
    (hk : ∀ j : Fin V.length, phiVal V a m (V.get (j)) ≤ phiVal V a m (V.get (k)))
    (hr : phiVal V a m (V.get (r)) = phiVal V a m (V.get (k))) :
    r = k ∨ r = cprev k ∨ r = cnext k := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3⟩
  have hα : 0 < ccw (V.get (cprev k)) (V.get (k)) (V.get (r)) := by
    have := hV.pos (cprev k) r h2 (by rwa [cnext_cprev])
    rwa [cnext_cprev] at this
  have hβ : 0 < ccw (V.get (k)) (V.get (cnext k)) (V.get (r)) := hV.pos k r h1 h3
  have hc1 : 0 ≤ ccw a (V.get (k)) (V.get (cprev k)) :=
    (ccw_nonneg_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cprev k))).mpr (hk (cprev k))
  have hc2 : 0 ≤ ccw a (V.get (k)) (V.get (cnext k)) :=
    (ccw_nonneg_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cnext k))).mpr (hk (cnext k))
  have hcr : ccw a (V.get (k)) (V.get (r)) = 0 :=
    (ccw_zero_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert r)).mpr hr.symm
  have hid := ccw_cramer a (V.get (cprev k)) (V.get (k)) (V.get (cnext k)) (V.get (r))
  rw [hcr, mul_zero] at hid
  have hz1 : ccw a (V.get (k)) (V.get (cnext k)) = 0 := by nlinarith
  have hz2 : ccw a (V.get (k)) (V.get (cprev k)) = 0 := by nlinarith
  have hp1 : phiVal V a m (V.get (cprev k)) = phiVal V a m (V.get (k)) :=
    ((ccw_zero_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cprev k))).mp hz2).symm
  have hp2 : phiVal V a m (V.get (k)) = phiVal V a m (V.get (cnext k)) :=
    (ccw_zero_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cnext k))).mp hz1
  exact phi_not_three_equal hV hm k ⟨hp1, hp2⟩

/-- Full 4-arc unimodality structure of `phiVal` on a convex polygon from an exterior point `a`. -/
private lemma phi_structure {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) {a : ℝ × ℝ}
    {m : Fin V.length} (hm : ccw (V.get (m)) (V.get (cnext m)) a < 0) :
    ∃ (p_far p_near q_near q_far : Fin V.length),
      (∀ r, phiVal V a m (V.get (p_far)) ≤ phiVal V a m (V.get (r))) ∧
      (∀ r, phiVal V a m (V.get (r)) ≤ phiVal V a m (V.get (q_far))) ∧
      phiVal V a m (V.get (p_far)) = phiVal V a m (V.get (p_near)) ∧
      phiVal V a m (V.get (q_near)) = phiVal V a m (V.get (q_far)) ∧
      phiVal V a m (V.get (p_far)) < phiVal V a m (V.get (q_far)) ∧
      (∀ s < cdist q_far p_far,
        phiVal V a m (V.get (cadd q_far (s + 1))) < phiVal V a m (V.get (cadd q_far s))) ∧
      (∀ k : Fin V.length,
        ccw (V.get (k)) (V.get (cnext k)) a < 0 ↔ cdist p_near k < cdist p_near q_near) := by
  let φ : Fin V.length → ℝ := fun r => phiVal V a m (V.get (r))
  have hne : (Finset.univ : Finset (Fin V.length)).Nonempty := ⟨m, Finset.mem_univ m⟩
  -- Construct p_far, p_near
  obtain ⟨r0, _, hr0_min⟩ := Finset.exists_min_image Finset.univ φ hne
  have hr0 : ∀ j, φ r0 ≤ φ j := fun j => hr0_min j (Finset.mem_univ j)
  have hex_p : ∃ p_far p_near : Fin V.length,
      (∀ j, φ p_far ≤ φ j) ∧ φ p_far = φ p_near ∧
      (p_near = p_far ∨ p_near = cnext p_far) ∧
      φ p_far < φ (cprev p_far) ∧ φ p_near < φ (cnext p_near) ∧
      (∀ j, φ j = φ p_far → j = p_far ∨ j = p_near) := by
    by_cases hp1 : φ (cprev r0) = φ r0
    · refine ⟨cprev r0, r0, ?_, hp1, Or.inr (cnext_cprev r0).symm, ?_, ?_, ?_⟩
      · intro j; rw [hp1]; exact hr0 j
      · have hle := hr0 (cprev (cprev r0))
        rw [← hp1] at hle
        exact lt_of_le_of_ne hle (fun heq =>
          phi_not_three_equal hV hm (cprev r0) ⟨heq.symm, by rw [cnext_cprev]; exact hp1⟩)
      · have hle := hr0 (cnext r0)
        exact lt_of_le_of_ne hle (fun heq =>
          phi_not_three_equal hV hm r0 ⟨hp1, heq⟩)
      · intro j hj
        rw [hp1] at hj
        rcases phi_global_min_adj hV hm hr0 hj with rfl | rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exfalso; exact phi_not_three_equal hV hm r0 ⟨hp1, hj.symm⟩
    · have hprev_gt : φ r0 < φ (cprev r0) := lt_of_le_of_ne (hr0 (cprev r0)) (Ne.symm hp1)
      by_cases hp2 : φ (cnext r0) = φ r0
      · refine ⟨r0, cnext r0, hr0, hp2.symm, Or.inr rfl, hprev_gt, ?_, ?_⟩
        · have hle := hr0 (cnext (cnext r0))
          rw [← hp2] at hle
          exact lt_of_le_of_ne hle (fun heq =>
            phi_not_three_equal hV hm (cnext r0) ⟨by rw [cprev_cnext]; exact hp2.symm, heq⟩)
        · intro j hj
          rcases phi_global_min_adj hV hm hr0 hj with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hj hp1
          · exact Or.inr rfl
      · refine ⟨r0, r0, hr0, rfl, Or.inl rfl, hprev_gt,
          lt_of_le_of_ne (hr0 (cnext r0)) (Ne.symm hp2), ?_⟩
        intro j hj
        rcases phi_global_min_adj hV hm hr0 hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hj hp1
        · exact absurd hj hp2
  obtain ⟨p_far, p_near, hp_min, hp_eq, hp_adj, hp_prev, hp_next, hp_uniq⟩ := hex_p
  -- Construct q_near, q_far
  obtain ⟨s0, _, hs0_max⟩ := Finset.exists_max_image Finset.univ φ hne
  have hs0 : ∀ j, φ j ≤ φ s0 := fun j => hs0_max j (Finset.mem_univ j)
  have hex_q : ∃ q_near q_far : Fin V.length,
      (∀ j, φ j ≤ φ q_far) ∧ φ q_near = φ q_far ∧
      (q_far = q_near ∨ q_far = cnext q_near) ∧
      φ (cprev q_near) < φ q_near ∧ φ (cnext q_far) < φ q_far ∧
      (∀ j, φ j = φ q_far → j = q_near ∨ j = q_far) := by
    by_cases hq1 : φ (cprev s0) = φ s0
    · refine ⟨cprev s0, s0, hs0, hq1, Or.inr (cnext_cprev s0).symm, ?_, ?_, ?_⟩
      · have hle := hs0 (cprev (cprev s0))
        rw [← hq1] at hle
        exact lt_of_le_of_ne hle (fun heq =>
          phi_not_three_equal hV hm (cprev s0) ⟨heq, by rw [cnext_cprev]; exact hq1⟩)
      · have hle := hs0 (cnext s0)
        exact lt_of_le_of_ne hle (fun heq =>
          phi_not_three_equal hV hm s0 ⟨hq1, heq.symm⟩)
      · intro j hj
        rcases phi_global_max_adj hV hm hs0 hj with rfl | rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exfalso; exact phi_not_three_equal hV hm s0 ⟨hq1, hj.symm⟩
    · have hprev_lt : φ (cprev s0) < φ s0 := lt_of_le_of_ne (hs0 (cprev s0)) hq1
      by_cases hq2 : φ (cnext s0) = φ s0
      · refine ⟨s0, cnext s0, ?_, hq2.symm, Or.inr rfl, hprev_lt, ?_, ?_⟩
        · intro j; rw [hq2]; exact hs0 j
        · have hle := hs0 (cnext (cnext s0))
          rw [← hq2] at hle
          exact lt_of_le_of_ne hle (fun heq =>
            phi_not_three_equal hV hm (cnext s0) ⟨by rw [cprev_cnext]; exact hq2.symm, heq.symm⟩)
        · intro j hj
          rw [hq2] at hj
          rcases phi_global_max_adj hV hm hs0 hj with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hj hq1
          · exact Or.inr rfl
      · refine ⟨s0, s0, hs0, rfl, Or.inl rfl, hprev_lt,
          lt_of_le_of_ne (hs0 (cnext s0)) hq2, ?_⟩
        intro j hj
        rcases phi_global_max_adj hV hm hs0 hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hj hq1
        · exact absurd hj hq2
  obtain ⟨q_near, q_far, hq_max, hq_eq, hq_adj, hq_prev, hq_next, hq_uniq⟩ := hex_q
  -- Strict inequality φ p_far < φ q_far (since φ m < φ (cnext m))
  have hm_lt : φ m < φ (cnext m) := by
    have h1 : ccw a (V.get (m)) (V.get (cnext m)) < 0 := by rw [ccw_cycle]; exact hm
    exact (ccw_neg_iff_phi hV hm (hV.mem_convPoly_vert m) (hV.mem_convPoly_vert (cnext m))).mp h1
  have hpq_lt : φ p_far < φ q_far := lt_of_le_of_lt (hp_min m) (lt_of_lt_of_le hm_lt (hq_max (cnext m)))
  -- Strictly decreasing on [q_far, p_far)
  have hdecr : ∀ s < cdist q_far p_far, φ (cadd q_far (s + 1)) < φ (cadd q_far s) := by
    intro s
    induction s with
    | zero =>
      intro _
      rw [cadd_zero, cadd_one]
      exact hq_next
    | succ s ih =>
      intro hs
      have hprev_step : φ (cadd q_far (s + 1)) < φ (cadd q_far s) := ih (by omega)
      set k := cadd q_far (s + 1)
      have hk_prev : φ k < φ (cprev k) := by
        simpa only [k, cprev_cadd_succ] using hprev_step
      by_contra hle
      push Not at hle
      have hk_le_next : φ k ≤ φ (cnext k) := by
        simpa only [k, cadd_succ] using hle
      have hk_min : ∀ j, φ k ≤ φ j := phi_local_min_is_global hV hm k (le_of_lt hk_prev) hk_le_next
      have hk_eq : φ k = φ p_far := le_antisymm (hk_min p_far) (hp_min k)
      rcases hp_uniq k hk_eq with hk_pfar | hk_pnear
      · have hdist : cdist q_far p_far = s + 1 := by
          rw [← hk_pfar]
          exact cdist_cadd_of_lt q_far (lt_trans hs (cdist_lt q_far p_far))
        omega
      · rcases hp_adj with hpeq | hpstep
        · rw [hpeq] at hk_pnear
          have hdist : cdist q_far p_far = s + 1 := by
            rw [← hk_pnear]
            exact cdist_cadd_of_lt q_far (lt_trans hs (cdist_lt q_far p_far))
          omega
        · rw [hk_pnear, hpstep, cprev_cnext] at hk_prev
          rw [hpstep] at hp_eq; linarith
  -- Strictly increasing on [p_near, q_near)
  have hincr : ∀ s < cdist p_near q_near, φ (cadd p_near s) < φ (cadd p_near (s + 1)) := by
    intro s
    induction s with
    | zero =>
      intro _
      rw [cadd_zero, cadd_one]
      exact hp_next
    | succ s ih =>
      intro hs
      have hprev_step : φ (cadd p_near s) < φ (cadd p_near (s + 1)) := ih (by omega)
      set k := cadd p_near (s + 1)
      have hk_prev : φ (cprev k) < φ k := by
        simpa only [k, cprev_cadd_succ] using hprev_step
      by_contra hge
      push Not at hge
      have hk_next_le : φ (cnext k) ≤ φ k := by
        simpa only [k, cadd_succ] using hge
      have hk_max : ∀ j, φ j ≤ φ k := phi_local_max_is_global hV hm k (le_of_lt hk_prev) hk_next_le
      have hk_eq : φ k = φ q_far := le_antisymm (hq_max k) (hk_max q_far)
      rcases hq_uniq k hk_eq with hk_qnear | hk_qfar
      · have hdist : cdist p_near q_near = s + 1 := by
          rw [← hk_qnear]
          exact cdist_cadd_of_lt p_near (lt_trans hs (cdist_lt p_near q_near))
        omega
      · rcases hq_adj with hqeq | hqstep
        · rw [hqeq] at hk_qfar
          have hdist : cdist p_near q_near = s + 1 := by
            rw [← hk_qfar]
            exact cdist_cadd_of_lt p_near (lt_trans hs (cdist_lt p_near q_near))
          omega
        · rw [hk_qfar, hqstep, cprev_cnext] at hk_prev
          rw [hqstep] at hq_eq; linarith
  -- Now prove the exact characterization of `ccw (V.get (k)) (V.get (cnext k)) a < 0`
  have hchar : ∀ k : Fin V.length,
      ccw (V.get (k)) (V.get (cnext k)) a < 0 ↔ cdist p_near k < cdist p_near q_near := by
    intro k
    have hiff : ccw (V.get (k)) (V.get (cnext k)) a < 0 ↔ φ k < φ (cnext k) := by
      rw [← ccw_cycle]
      exact ccw_neg_iff_phi hV hm (hV.mem_convPoly_vert k) (hV.mem_convPoly_vert (cnext k))
    rw [hiff]
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      -- k is NOT in [p_near, q_near); check the remaining 3 arcs
      -- First: cdist p_near q_near ≤ cdist p_near k < V.length
      -- Check if k = q_near (when q_far = cnext q_near)
      by_cases hkq : k = q_near
      · subst hkq
        rcases hq_adj with hqeq | hqstep
        · rw [hqeq] at hq_next; linarith
        · rw [← hqstep] at hlt; linarith
      · -- Check if k = p_far (when p_near = cnext p_far)
        by_cases hkp : k = p_far
        · subst hkp
          rcases hp_adj with hpeq | hpstep
          · rw [← hpeq] at hge
            have h0 : cdist p_near p_near = 0 := (cdist_eq_zero_iff p_near p_near).mpr rfl
            have hne_pq : p_near ≠ q_near := by intro h; rw [h] at hp_eq; linarith
            have hpos : 0 < cdist p_near q_near :=
              Nat.pos_of_ne_zero (fun h => hne_pq ((cdist_eq_zero_iff _ _).mp h).symm)
            omega
          · rw [← hpstep] at hlt; linarith
        · -- Otherwise k lies strictly on [q_far, p_far)!
          -- Show cdist p_near q_far ≤ cdist p_near k < cdist p_near p_far (if p_far ≠ p_near)
          -- Equivalently, cdist q_far k < cdist q_far p_far!
          have hqfar_ne_pnear : q_far ≠ p_near := by intro h; rw [h] at hpq_lt; linarith
          have hle_qf : cdist p_near q_far ≤ cdist p_near k := by
            rcases hq_adj with hqeq | hqstep
            · rw [hqeq]; exact hge
            · have hne_k : cdist p_near k ≠ cdist p_near q_near := by
                intro heq; apply hkq
                have := cadd_cdist p_near k; rw [heq, cadd_cdist] at this; exact this.symm
              have hq_next_dist : cdist p_near q_far = cdist p_near q_near + 1 := by
                have hlt_n : cdist p_near q_near + 1 < V.length := by
                  have := cdist_lt p_near q_near
                  by_contra hbig
                  have heq_n : cdist p_near q_near + 1 = V.length := by omega
                  have : q_far = p_near := by
                    calc q_far = cnext q_near := hqstep
                      _ = cadd p_near (cdist p_near q_near + 1) := by rw [cadd_succ, cadd_cdist]
                      _ = cadd p_near V.length := by rw [heq_n]
                      _ = p_near := cadd_self p_near
                  exact hqfar_ne_pnear this
                calc cdist p_near q_far
                    = cdist p_near (cadd p_near (cdist p_near q_near + 1)) := by rw [hqstep, cadd_succ, cadd_cdist]
                  _ = cdist p_near q_near + 1 := cdist_cadd_of_lt p_near hlt_n
              omega
          have hdist_k : cdist q_far k < cdist q_far p_far := by
            have htri_k := cdist_triangle_of_lt p_near q_far k hle_qf
            rcases hp_adj with hpeq | hpstep
            · rw [← hpeq]
              have hsym := cdist_add_symm hqfar_ne_pnear.symm
              have hklt := cdist_lt p_near k
              omega
            · have hpf_dist : cdist p_near p_far = V.length - 1 := by
                have : p_far = cprev p_near := by rw [hpstep, cprev_cnext]
                rw [this]; exact cdist_self_cprev (by have := hV.len_ge; omega) p_near
              have hpf_ne_k : cdist p_near k ≠ V.length - 1 := by
                intro heq; apply hkp
                have := cadd_cdist p_near k; rw [heq, ← hpf_dist, cadd_cdist] at this; exact this.symm
              have hqf_le_pf : cdist p_near q_far ≤ cdist p_near p_far := by
                have := cdist_lt p_near q_far; omega
              have htri_pf := cdist_triangle_of_lt p_near q_far p_far hqf_le_pf
              have hklt := cdist_lt p_near k
              omega
          have hstep := hdecr (cdist q_far k) hdist_k
          rw [cadd_succ, cadd_cdist] at hstep
          linarith
    · intro hlt
      have hstep := hincr (cdist p_near k) hlt
      rw [cadd_succ, cadd_cdist] at hstep
      exact hstep
  exact ⟨p_far, p_near, q_near, q_far, hp_min, hq_max, hp_eq, hq_eq, hpq_lt, hdecr, hchar⟩

private lemma cdist_from_cadd {n : ℕ} (i p : Fin n) {u : ℕ} (hu : u < n) :
    cdist p (cadd i u) = if cdist i p ≤ u then u - cdist i p else u + n - cdist i p := by
  have hp : cdist i p < n := cdist_lt i p
  split_ifs with hle
  · have htri := cdist_triangle_of_lt i p (cadd i u) (by rwa [cdist_cadd_of_lt i hu])
    rw [cdist_cadd_of_lt i hu] at htri
    omega
  · push Not at hle
    have hne : p ≠ cadd i u := by
      intro h; subst h; rw [cdist_cadd_of_lt i hu] at hle; omega
    have hsym := cdist_add_symm hne
    have htri := cdist_triangle_of_lt i (cadd i u) p (by rw [cdist_cadd_of_lt i hu]; omega)
    rw [cdist_cadd_of_lt i hu] at htri
    omega

/-- Adding an exterior point `a ∉ convPoly V` to a convex polygon `V` yields a strictly convex
    polygon `V'` whose vertices lie in `{a} ∪ V` and whose hull contains `{a} ∪ convPoly V`. -/
private lemma insert_convexPoly {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) {a : ℝ × ℝ}
    (ha : a ∉ convPoly V) :
    ∃ V' : List (ℝ × ℝ), IsConvexPoly V' ∧
      (∀ v ∈ V', v = a ∨ v ∈ V) ∧
      convPoly V ⊆ convPoly V' ∧ a ∈ convPoly V' := by
  have hex_m : ∃ m : Fin V.length, ccw (V.get (m)) (V.get (cnext m)) a < 0 := by
    by_contra h
    push Not at h
    exact ha h
  obtain ⟨m, hm⟩ := hex_m
  obtain ⟨p_far, _p_near, _q_near, q_far, hp_min, hq_max, _hp_eq, _hq_eq, hpq_lt, hdecr, _hchar⟩ :=
    phi_structure hV hm
  set d := cdist q_far p_far
  have hd_lt : d < V.length := cdist_lt q_far p_far
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have heq : p_far = q_far := (cdist_eq_zero_iff q_far p_far).mp hd0
    rw [heq] at hpq_lt
    exact lt_irrefl _ hpq_lt
  have hdecr_trans : ∀ {s t : ℕ}, s < t → t ≤ d →
      phiVal V a m (V.get (cadd q_far t)) < phiVal V a m (V.get (cadd q_far s)) := by
    intro s t hst ht
    induction t with
    | zero => omega
    | succ t ih =>
      have hstep := hdecr t (by omega)
      by_cases hEq : s = t
      · subst hEq; exact hstep
      · exact lt_trans hstep (ih (by omega) (by omega))
  let arc : List (ℝ × ℝ) := (List.range (d + 1)).map (fun s => (V.get (cadd q_far s)))
  let V' : List (ℝ × ℝ) := a :: arc
  have hlen : V'.length = d + 2 := by simp [V', arc]
  have hget0 : ∀ (h0 : 0 < V'.length), (V'.get ⟨0, h0⟩) = a := fun _ => rfl
  have hget_succ : ∀ (s : ℕ) (hs : s + 1 < V'.length),
      (V'.get ⟨s + 1, hs⟩) = (V.get (cadd q_far s)) := by
    intro s hs
    simp [V', arc]
  have hV' : IsConvexPoly V' := by
    refine ⟨by omega, ?_⟩
    intro i j hij1 hij2
    have hi : i.1 < d + 2 := by omega
    have hj : j.1 < d + 2 := by omega
    by_cases hi0 : i.1 = 0
    · -- Edge a → (V.get (q_far))
      have hVi : (V'.get (i)) = a := by
        have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this]; rfl
      have hcn : cnext i = ⟨1, by omega⟩ := by
        ext; simp [cnext, hi0, hlen, Nat.mod_eq_of_lt (by omega : 1 < d + 2)]
      have hVcn : (V'.get (cnext i)) = (V.get (q_far)) := by
        rw [hcn, hget_succ 0 (by omega), cadd_zero]
      have hj_ge2 : 2 ≤ j.1 := by
        have h1 : j.1 ≠ 0 := fun h => hij1 (Fin.ext (by omega))
        have h2 : j.1 ≠ 1 := fun h => hij2 (by rw [hcn]; exact Fin.ext h)
        omega
      set s := j.1 - 1
      have hjs : j.1 = s + 1 := by omega
      have hVj : (V'.get (j)) = (V.get (cadd q_far s)) := by
        have : j = ⟨s + 1, by omega⟩ := Fin.ext (by show j.1 = s + 1; omega)
        rw [this]; exact hget_succ s (by omega)
      rw [hVi, hVcn, hVj]
      rw [ccw_pos_iff_phi hV hm (hV.mem_convPoly_vert q_far) (hV.mem_convPoly_vert (cadd q_far s))]
      simpa only [cadd_zero] using hdecr_trans (s := 0) (t := s) (by omega) (by omega)
    · by_cases hilast : i.1 = d + 1
      · -- Edge (V.get (p_far)) → a
        have hVi : (V'.get (i)) = (V.get (p_far)) := by
          have : i = ⟨d + 1, by omega⟩ := Fin.ext hilast
          rw [this, hget_succ d (by omega), cadd_cdist]
        have hcn : cnext i = ⟨0, by omega⟩ := by
          ext; simp [cnext, hilast, hlen]
        have hVcn : (V'.get (cnext i)) = a := by
          rw [hcn]; rfl
        have hj_pos : 1 ≤ j.1 := by
          have h2 : j.1 ≠ 0 := fun h => hij2 (by rw [hcn]; exact Fin.ext h)
          omega
        have hj_lt : j.1 < d + 1 := by
          have h1 : j.1 ≠ d + 1 := fun h => hij1 (Fin.ext (by omega))
          omega
        set s := j.1 - 1
        have hVj : (V'.get (j)) = (V.get (cadd q_far s)) := by
          have : j = ⟨s + 1, by omega⟩ := Fin.ext (by show j.1 = s + 1; omega)
          rw [this]; exact hget_succ s (by omega)
        rw [hVi, hVcn, hVj, ccw_swap_first]
        have hlt : ccw a (V.get (p_far)) (V.get (cadd q_far s)) < 0 := by
          rw [ccw_neg_iff_phi hV hm (hV.mem_convPoly_vert p_far) (hV.mem_convPoly_vert (cadd q_far s))]
          have hdec := hdecr_trans (s := s) (t := d) (by omega) le_rfl
          rwa [cadd_cdist] at hdec
        linarith
      · -- Interior arc edge (V.get (cadd q_far s)) → (V.get (cadd q_far (s + 1)))
        set s := i.1 - 1
        have hs_lt : s < d := by omega
        have hVi : (V'.get (i)) = (V.get (cadd q_far s)) := by
          have : i = ⟨s + 1, by omega⟩ := Fin.ext (by show i.1 = s + 1; omega)
          rw [this]; exact hget_succ s (by omega)
        have hcn : cnext i = ⟨s + 2, by omega⟩ := by
          ext; simp [cnext, hlen, Nat.mod_eq_of_lt (by omega : i.1 + 1 < d + 2)]; omega
        have hVcn : (V'.get (cnext i)) = (V.get (cnext (cadd q_far s))) := by
          rw [hcn, hget_succ (s + 1) (by omega), cadd_succ]
        rw [hVi, hVcn]
        by_cases hj0 : j.1 = 0
        · have hVj : (V'.get (j)) = a := by
            have : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [this]; rfl
          rw [hVj, ← ccw_cycle]
          rw [ccw_pos_iff_phi hV hm (hV.mem_convPoly_vert (cadd q_far s))
                (hV.mem_convPoly_vert (cnext (cadd q_far s)))]
          simpa only [cadd_succ] using hdecr s hs_lt
        · set t := j.1 - 1
          have ht_le : t ≤ d := by omega
          have hVj : (V'.get (j)) = (V.get (cadd q_far t)) := by
            have : j = ⟨t + 1, by omega⟩ := Fin.ext (by show j.1 = t + 1; omega)
            rw [this]; exact hget_succ t (by omega)
          rw [hVj]
          have ht_ne_s : t ≠ s := fun h => hij1 (Fin.ext (by omega))
          have ht_ne_s1 : t ≠ s + 1 := fun h => hij2 (by rw [hcn]; exact Fin.ext (by show j.1 = s + 2; omega))
          have hne1 : cadd q_far t ≠ cadd q_far s :=
            fun h => ht_ne_s (cadd_inj_of_lt q_far (by omega) (by omega) h)
          have hne2 : cadd q_far t ≠ cnext (cadd q_far s) := by
            rw [← cadd_succ]
            exact fun h => ht_ne_s1 (cadd_inj_of_lt q_far (by omega) (by omega) h)
          exact hV.pos (cadd q_far s) (cadd q_far t) hne1 hne2
  refine ⟨V', hV', ?_, ?_, ?_⟩
  · intro v hv
    simp only [V', arc, List.mem_cons, List.mem_map, List.mem_range] at hv
    rcases hv with rfl | ⟨s, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (List.get_mem _ _)
  · rw [hV.convPoly_eq_convexHull]
    refine convexHull_min ?_ (convex_convPoly V')
    intro p hp
    simp only [Finset.mem_coe, List.mem_toFinset] at hp
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hp
    intro i
    have hi : i.1 < d + 2 := by omega
    by_cases hi0 : i.1 = 0
    · have hVi : (V'.get (i)) = a := by
        have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; rfl
      have hcn : cnext i = ⟨1, by omega⟩ := by
        ext; simp [cnext, hi0, hlen, Nat.mod_eq_of_lt (by omega : 1 < d + 2)]
      have hVcn : (V'.get (cnext i)) = (V.get (q_far)) := by
        rw [hcn, hget_succ 0 (by omega), cadd_zero]
      rw [hVi, hVcn]
      exact (ccw_nonneg_iff_phi hV hm (hV.mem_convPoly_vert q_far) (hV.mem_convPoly_vert r)).mpr (hq_max r)
    · by_cases hilast : i.1 = d + 1
      · have hVi : (V'.get (i)) = (V.get (p_far)) := by
          have : i = ⟨d + 1, by omega⟩ := Fin.ext hilast
          rw [this, hget_succ d (by omega), cadd_cdist]
        have hcn : cnext i = ⟨0, by omega⟩ := by
          ext; simp [cnext, hilast, hlen]
        have hVcn : (V'.get (cnext i)) = a := by rw [hcn]; rfl
        rw [hVi, hVcn, ccw_swap_first]
        have hle : ccw a (V.get (p_far)) (V.get (r)) ≤ 0 :=
          (ccw_nonpos_iff_phi hV hm (hV.mem_convPoly_vert p_far) (hV.mem_convPoly_vert r)).mpr (hp_min r)
        linarith
      · set s := i.1 - 1
        have hVi : (V'.get (i)) = (V.get (cadd q_far s)) := by
          have : i = ⟨s + 1, by omega⟩ := Fin.ext (by show i.1 = s + 1; omega)
          rw [this]; exact hget_succ s (by omega)
        have hcn : cnext i = ⟨s + 2, by omega⟩ := by
          ext; simp [cnext, hlen, Nat.mod_eq_of_lt (by omega : i.1 + 1 < d + 2)]; omega
        have hVcn : (V'.get (cnext i)) = (V.get (cnext (cadd q_far s))) := by
          rw [hcn, hget_succ (s + 1) (by omega), cadd_succ]
        rw [hVi, hVcn]
        exact hV.mem_convPoly_vert r (cadd q_far s)
  · have hmem := hV'.mem_convPoly_vert ⟨0, by omega⟩
    simpa [V'] using hmem

private lemma exists_noncollinear_triple {S : Finset (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ (S : Set (ℝ × ℝ))) :
    ∃ a b c : ℝ × ℝ, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ 0 < ccw a b c := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    exact hnc (by simp [collinear_empty])
  obtain ⟨a, ha⟩ := hne
  have hne2 : ∃ b ∈ S, b ≠ a := by
    by_contra h
    push Not at h
    have hsub : (S : Set (ℝ × ℝ)) ⊆ {a} := fun x hx => h x hx
    exact hnc ((collinear_singleton ℝ a).subset hsub)
  obtain ⟨b, hb, hba⟩ := hne2
  have hne3 : ∃ c ∈ S, ccw a b c ≠ 0 := by
    by_contra h
    push Not at h
    exact hnc (collinear_of_subset_line hba.symm h)
  obtain ⟨c, hc, hccw⟩ := hne3
  rcases lt_or_gt_of_ne hccw with hlt | hgt
  · refine ⟨a, c, b, ha, hc, hb, ?_⟩
    rw [ccw_swap]; linarith
  · exact ⟨a, b, c, ha, hb, hc, hgt⟩

private lemma isConvexPoly_triple {a b c : ℝ × ℝ} (h : 0 < ccw a b c) :
    IsConvexPoly [a, b, c] := by
  refine ⟨le_rfl, ?_⟩
  intro i j h1 h2
  fin_cases i <;> fin_cases j <;> simp [cnext] at h1 h2 ⊢
  · exact h
  · rw [← ccw_cycle]; exact h
  · rw [ccw_cycle]; exact h

private lemma extend_convexPoly (T : Finset (ℝ × ℝ)) {V : List (ℝ × ℝ)} (hV : IsConvexPoly V) :
    ∃ V' : List (ℝ × ℝ), IsConvexPoly V' ∧
      (∀ v ∈ V', v ∈ V ∨ v ∈ T) ∧
      convPoly V ⊆ convPoly V' ∧ (∀ p ∈ T, p ∈ convPoly V') := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨V, hV, fun v hv => Or.inl hv, Set.Subset.rfl, fun _ h => by simp at h⟩
  | insert p T _ ih =>
    obtain ⟨V1, hV1, hsub1, hconv1, hT1⟩ := ih
    by_cases hp : p ∈ convPoly V1
    · refine ⟨V1, hV1, fun v hv => ?_, hconv1, fun q hq => ?_⟩
      · rcases hsub1 v hv with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_insert_of_mem h)
      · rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hp
        · exact hT1 q hq'
    · obtain ⟨V2, hV2, hsub2, hconv2, hp2⟩ := insert_convexPoly hV1 hp
      refine ⟨V2, hV2, fun v hv => ?_, hconv1.trans hconv2, fun q hq => ?_⟩
      · rcases hsub2 v hv with rfl | hv1
        · exact Or.inr (Finset.mem_insert_self _ _)
        · rcases hsub1 v hv1 with h | h
          · exact Or.inl h
          · exact Or.inr (Finset.mem_insert_of_mem h)
      · rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hp2
        · exact hconv2 (hT1 q hq')

/-- Convex hull polygon constructor: any non-collinear finite set `S` has a strictly convex
    polygon `V` with vertices in `S` whose hull contains `S`. -/
private lemma exists_convexPoly_hull {S : Finset (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ (S : Set (ℝ × ℝ))) :
    ∃ V : List (ℝ × ℝ), IsConvexPoly V ∧ (∀ v ∈ V, v ∈ S) ∧ (∀ p ∈ S, p ∈ convPoly V) := by
  obtain ⟨a, b, c, ha, hb, hc, hpos⟩ := exists_noncollinear_triple hnc
  obtain ⟨V, hV, hsub, _, hS⟩ := extend_convexPoly S (isConvexPoly_triple hpos)
  refine ⟨V, hV, fun v hv => ?_, hS⟩
  rcases hsub v hv with htri | hmem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htri
    rcases htri with rfl | rfl | rfl <;> assumption
  · exact hmem

/-- Cone-Escape Lemma: if `a` lies strictly outside some edge of a contiguous arc `E`
    of length `d` (`1 ≤ d`, `d + 2 ≤ V.length`) starting at `i`, and NOT strictly outside
    the two flanking edges `cprev i` and `cadd i d`, then for any vertex `(V.get (r))` outside
    the closed vertex arc `[i, cadd i d]`, `0 ≤ ccw (V.get (r)) (V.get (i)) a` and `ccw (V.get (r)) (V.get (cadd i d)) a ≤ 0`. -/
private lemma cone_escape {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    (i : Fin V.length) (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d + 2 ≤ V.length)
    (r : Fin V.length) (hr : d < cdist i r)
    (a : ℝ × ℝ)
    (hm : ∃ s < d, ccw (V.get (cadd i s)) (V.get (cnext (cadd i s))) a < 0)
    (hleft : 0 ≤ ccw (V.get (cprev i)) (V.get (i)) a)
    (hright : 0 ≤ ccw (V.get (cadd i d)) (V.get (cnext (cadd i d))) a) :
    0 ≤ ccw (V.get (r)) (V.get (i)) a ∧ ccw (V.get (r)) (V.get (cadd i d)) a ≤ 0 := by
  obtain ⟨s0, hs0_lt, hm0⟩ := hm
  set m := cadd i s0
  obtain ⟨_p_far, p_near, q_near, _q_far, _, _, _, _, _, _, hchar⟩ := phi_structure hV hm0
  let φ : Fin V.length → ℝ := fun x => phiVal V a m (V.get (x))
  let n := V.length
  let L := cdist p_near q_near
  have hn : 3 ≤ n := hV.len_ge
  have hs0_in : cdist p_near (cadd i s0) < L := (hchar m).mp hm0
  have hd_out : L ≤ cdist p_near (cadd i d) := by
    by_contra hlt; push Not at hlt
    have := (hchar (cadd i d)).mpr hlt
    linarith
  have hprev_eq : cadd i (n - 1) = cprev i := by
    rw [← cdist_self_cprev (by omega) i, cadd_cdist]
  have hprev_out : L ≤ cdist p_near (cadd i (n - 1)) := by
    rw [hprev_eq]
    by_contra hlt; push Not at hlt
    have := (hchar (cprev i)).mpr hlt
    rw [cnext_cprev] at this
    linarith
  -- For every u with d ≤ u < n, edge `cadd i u` is NOT in [p_near, q_near), so φ decreases!
  have hstep : ∀ u, d ≤ u → u < n → φ (cadd i (u + 1)) ≤ φ (cadd i u) := by
    intro u hdu hun
    have hu_out : L ≤ cdist p_near (cadd i u) := by
      have h1 := cdist_from_cadd i p_near (by omega : s0 < n)
      have h2 := cdist_from_cadd i p_near (by omega : d < n)
      have h3 := cdist_from_cadd i p_near (by omega : n - 1 < n)
      have h4 := cdist_from_cadd i p_near hun
      have hp_lt : cdist i p_near < n := cdist_lt i p_near
      split_ifs at h1 h2 h3 h4 <;> omega
    have hnot : ¬ (ccw (V.get (cadd i u)) (V.get (cnext (cadd i u))) a < 0) := by
      intro hlt
      have := (hchar (cadd i u)).mp hlt
      omega
    push Not at hnot
    rw [← ccw_cycle] at hnot
    have hle := (ccw_nonneg_iff_phi hV hm0 (hV.mem_convPoly_vert (cadd i u))
      (hV.mem_convPoly_vert (cnext (cadd i u)))).mp hnot
    simpa only [φ, cadd_succ] using hle
  -- Chain monotonicity along [d, n]
  have hmono : ∀ u v, d ≤ u → u ≤ v → v ≤ n → φ (cadd i v) ≤ φ (cadd i u) := by
    intro u v hdu huv hvn
    induction v with
    | zero =>
      have : u = 0 := by omega
      subst this; exact le_rfl
    | succ v ih =>
      by_cases heq : u = v + 1
      · subst heq; exact le_rfl
      · exact le_trans (hstep v (by omega) (by omega)) (ih (by omega) (by omega))
  have hr_lt : cdist i r < n := cdist_lt i r
  have h1 : φ i ≤ φ r := by
    have := hmono (cdist i r) n (by omega) (le_of_lt hr_lt) le_rfl
    rwa [cadd_self, cadd_cdist] at this
  have h2 : φ r ≤ φ (cadd i d) := by
    have := hmono d (cdist i r) le_rfl (by omega) (le_of_lt hr_lt)
    rwa [cadd_cdist] at this
  constructor
  · rw [← ccw_cycle]
    exact (ccw_nonneg_iff_phi hV hm0 (hV.mem_convPoly_vert r) (hV.mem_convPoly_vert i)).mpr h1
  · rw [← ccw_cycle]
    exact (ccw_nonpos_iff_phi hV hm0 (hV.mem_convPoly_vert r) (hV.mem_convPoly_vert (cadd i d))).mpr h2


/-! ### Stage 3: Greedy General Position and Erdős–Szekeres Cup–Cap -/

private def InGeneralPosition (Q : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a ≠ b → a ≠ c → b ≠ c → ccw a b c ≠ 0

private lemma exists_general_position_subset {k : ℕ} {P : Finset (ℝ × ℝ)}
    (hcol : ¬ HasCollinear k P) (N : ℕ) (hcard : N + N * N * k ≤ #P) :
    ∃ Q ⊆ P, #Q = N ∧ InGeneralPosition Q := by
  let C : Finset (Finset (ℝ × ℝ)) := P.powerset.filter InGeneralPosition
  have hempty : (∅ : Finset (ℝ × ℝ)) ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset P, fun a ha => by simp at ha⟩
  obtain ⟨Q, hQmem, hQmax⟩ := Finset.exists_max_image C Finset.card ⟨∅, hempty⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hQmem
  rcases hQmem with ⟨hQP, hQgp⟩
  have hPsub : P ⊆ Q ∪ (Q ×ˢ Q).biUnion
      (fun ab => if ab.1 ≠ ab.2 then P.filter (fun p => ccw ab.1 ab.2 p = 0) else ∅) := by
    intro p hpP
    rw [Finset.mem_union]
    by_cases hpQ : p ∈ Q
    · exact Or.inl hpQ
    · right
      have hnotC : insert p Q ∉ C := by
        intro hmem
        have hle := hQmax (insert p Q) hmem
        rw [Finset.card_insert_of_notMem hpQ] at hle
        omega
      have hnotgp : ¬ InGeneralPosition (insert p Q) := by
        intro hgp
        apply hnotC
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset hpP hQP, hgp⟩
      unfold InGeneralPosition at hnotgp
      push Not at hnotgp
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hccw⟩ := hnotgp
      rw [Finset.mem_biUnion]
      rcases Finset.mem_insert.mp ha with rfl | haQ
      · have hbQ : b ∈ Q := (Finset.mem_insert.mp hb).resolve_left hab.symm
        have hcQ : c ∈ Q := (Finset.mem_insert.mp hc).resolve_left hac.symm
        refine ⟨(b, c), Finset.mem_product.mpr ⟨hbQ, hcQ⟩, ?_⟩
        simp only [hbc, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mem_filter]
        exact ⟨hpP, by rw [← ccw_cycle]; exact hccw⟩
      · rcases Finset.mem_insert.mp hb with rfl | hbQ
        · have hcQ : c ∈ Q := (Finset.mem_insert.mp hc).resolve_left hbc.symm
          refine ⟨(c, a), Finset.mem_product.mpr ⟨hcQ, haQ⟩, ?_⟩
          simp only [hac.symm, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mem_filter]
          exact ⟨hpP, by rw [ccw_cycle]; exact hccw⟩
        · rcases Finset.mem_insert.mp hc with rfl | hcQ
          · refine ⟨(a, b), Finset.mem_product.mpr ⟨haQ, hbQ⟩, ?_⟩
            simp only [hab, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mem_filter]
            exact ⟨hpP, hccw⟩
          · exact absurd hccw (hQgp a haQ b hbQ c hcQ hab hac hbc)
  have hbound : #P ≤ #Q + #Q * #Q * k := by
    calc #P
        ≤ #(Q ∪ (Q ×ˢ Q).biUnion
              (fun ab => if ab.1 ≠ ab.2 then P.filter (fun p => ccw ab.1 ab.2 p = 0) else ∅)) :=
          Finset.card_le_card hPsub
      _ ≤ #Q + #((Q ×ˢ Q).biUnion
              (fun ab => if ab.1 ≠ ab.2 then P.filter (fun p => ccw ab.1 ab.2 p = 0) else ∅)) :=
          Finset.card_union_le _ _
      _ ≤ #Q + ∑ ab ∈ Q ×ˢ Q,
              #(if ab.1 ≠ ab.2 then P.filter (fun p => ccw ab.1 ab.2 p = 0) else ∅) :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ #Q + ∑ _ab ∈ Q ×ˢ Q, k := by
          refine Nat.add_le_add_left (Finset.sum_le_sum fun ab _ => ?_) _
          split_ifs with hne
          · exact le_of_lt (card_line_lt hcol hne)
          · simp
      _ = #Q + #Q * #Q * k := by simp [Finset.card_product]
  have hNQ : N ≤ #Q := by
    by_contra hlt
    push Not at hlt
    have hmul : #Q * #Q * k ≤ N * N * k :=
      Nat.mul_le_mul_right k (Nat.mul_le_mul (le_of_lt hlt) (le_of_lt hlt))
    omega
  obtain ⟨Q', hQ'sub, hQ'card⟩ := Finset.exists_subset_card_eq hNQ
  refine ⟨Q', hQ'sub.trans hQP, hQ'card, fun a ha b hb c hc => hQgp a (hQ'sub ha) b (hQ'sub hb) c (hQ'sub hc)⟩

private def xProj (c : ℝ) (p : ℝ × ℝ) : ℝ := p.1 + c * p.2

private noncomputable def slopeC (c : ℝ) (a b : ℝ × ℝ) : ℝ := (b.2 - a.2) / (xProj c b - xProj c a)

private lemma exists_xProj_injOn (Q : Finset (ℝ × ℝ)) :
    ∃ c : ℝ, Set.InjOn (xProj c) (Q : Set (ℝ × ℝ)) := by
  let bad : Finset ℝ := (Q ×ˢ Q).image (fun pq => (pq.2.1 - pq.1.1) / (pq.1.2 - pq.2.2))
  let c : ℝ := (∑ r ∈ bad, |r|) + 1
  have hc_not : c ∉ bad := by
    intro hmem
    have hle : |c| ≤ ∑ r ∈ bad, |r| :=
      Finset.single_le_sum (fun r _ => abs_nonneg r) hmem
    have h1 : c ≤ |c| := le_abs_self c
    dsimp only [c] at h1 hle
    linarith
  refine ⟨c, ?_⟩
  intro p hp q hq heq
  by_contra hpq
  have h1 : p.1 + c * p.2 = q.1 + c * q.2 := heq
  by_cases hy : p.2 = q.2
  · apply hpq; ext
    · rw [hy] at h1; linarith
    · exact hy
  · have hyne : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hy
    have hc_eq : c = (q.1 - p.1) / (p.2 - q.2) := by
      rw [eq_div_iff hyne]; linarith
    apply hc_not
    rw [hc_eq]
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

private lemma exists_sorted_list_of_injOn_gen (f : ℝ × ℝ → ℝ) (Q : Finset (ℝ × ℝ))
    (hinj : Set.InjOn f (Q : Set (ℝ × ℝ))) :
    ∃ L : List (ℝ × ℝ), L.length = #Q ∧ (∀ x ∈ L, x ∈ Q) ∧
      L.Pairwise (fun a b => f a < f b) := by
  suffices h : ∀ n (S : Finset (ℝ × ℝ)), #S = n → Set.InjOn f (S : Set (ℝ × ℝ)) →
      ∃ L : List (ℝ × ℝ), L.length = n ∧ (∀ x ∈ L, x ∈ S) ∧
        L.Pairwise (fun a b => f a < f b) from h #Q Q rfl hinj
  intro n
  induction n with
  | zero =>
    intro S hS _
    exact ⟨[], rfl, fun _ h => by simp at h, List.Pairwise.nil⟩
  | succ n ih =>
    intro S hS hSinj
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hpS, hpmin⟩ := Finset.exists_min_image S f hne
    have hcard : #(S.erase p) = n := by rw [Finset.card_erase_of_mem hpS]; omega
    have hsub_inj : Set.InjOn f ((S.erase p : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
      hSinj.mono (by intro x hx; exact Finset.mem_of_mem_erase hx)
    obtain ⟨L', hlen', hmem', hpw'⟩ := ih (S.erase p) hcard hsub_inj
    refine ⟨p :: L', by simp [hlen'], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hpS
      · exact Finset.mem_of_mem_erase (hmem' x hx')
    · rw [List.pairwise_cons]
      refine ⟨fun q hq => ?_, hpw'⟩
      have hqE := hmem' q hq
      have hqS : q ∈ S := Finset.mem_of_mem_erase hqE
      have hqne : q ≠ p := Finset.ne_of_mem_erase hqE
      exact lt_of_le_of_ne (hpmin q hqS) (fun heq => hqne (hSinj hqS hpS heq.symm))

private lemma exists_sorted_list_of_injOn (c : ℝ) (Q : Finset (ℝ × ℝ))
    (hinj : Set.InjOn (xProj c) (Q : Set (ℝ × ℝ))) :
    ∃ L : List (ℝ × ℝ), L.length = #Q ∧ (∀ x ∈ L, x ∈ Q) ∧
      L.Pairwise (fun a b => xProj c a < xProj c b) :=
  exists_sorted_list_of_injOn_gen (xProj c) Q hinj

private lemma ccw_eq_slopeC_diff (c : ℝ) {a b d : ℝ × ℝ}
    (hab : xProj c a < xProj c b) (hbd : xProj c b < xProj c d) :
    ccw a b d = (xProj c b - xProj c a) * (xProj c d - xProj c b) *
      (slopeC c b d - slopeC c a b) := by
  have h1 : xProj c b - xProj c a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have h2 : xProj c d - xProj c b ≠ 0 := ne_of_gt (sub_pos.mpr hbd)
  unfold slopeC
  have hmul : (xProj c b - xProj c a) * (xProj c d - xProj c b) *
      ((d.2 - b.2) / (xProj c d - xProj c b) - (b.2 - a.2) / (xProj c b - xProj c a)) =
      (xProj c b - xProj c a) * (d.2 - b.2) - (xProj c d - xProj c b) * (b.2 - a.2) := by
    field_simp [h1, h2]
  rw [hmul]
  unfold xProj ccw
  ring

private lemma slopeC_between_of_lt (c : ℝ) {a b d : ℝ × ℝ}
    (hab : xProj c a < xProj c b) (hbd : xProj c b < xProj c d)
    (hsl : slopeC c a b < slopeC c b d) :
    slopeC c a b < slopeC c a d ∧ slopeC c a d < slopeC c b d := by
  have h1 : (0 : ℝ) < xProj c b - xProj c a := sub_pos.mpr hab
  have h2 : (0 : ℝ) < xProj c d - xProj c b := sub_pos.mpr hbd
  have h3 : (0 : ℝ) < xProj c d - xProj c a := by linarith
  have hnum : d.2 - a.2 =
      (xProj c b - xProj c a) * slopeC c a b + (xProj c d - xProj c b) * slopeC c b d := by
    unfold slopeC
    rw [mul_div_cancel₀ _ (ne_of_gt h1), mul_div_cancel₀ _ (ne_of_gt h2)]
    ring
  unfold slopeC
  constructor
  · rw [lt_div_iff₀ h3]
    unfold slopeC at hnum hsl
    have hmul1 : (xProj c b - xProj c a) * ((b.2 - a.2) / (xProj c b - xProj c a)) = b.2 - a.2 :=
      mul_div_cancel₀ _ (ne_of_gt h1)
    have hmul2 : (xProj c d - xProj c b) * ((d.2 - b.2) / (xProj c d - xProj c b)) = d.2 - b.2 :=
      mul_div_cancel₀ _ (ne_of_gt h2)
    nlinarith
  · rw [div_lt_iff₀ h3]
    unfold slopeC at hnum hsl
    have hmul1 : (xProj c b - xProj c a) * ((b.2 - a.2) / (xProj c b - xProj c a)) = b.2 - a.2 :=
      mul_div_cancel₀ _ (ne_of_gt h1)
    have hmul2 : (xProj c d - xProj c b) * ((d.2 - b.2) / (xProj c d - xProj c b)) = d.2 - b.2 :=
      mul_div_cancel₀ _ (ne_of_gt h2)
    nlinarith

private lemma slopeC_between_of_gt (c : ℝ) {a b d : ℝ × ℝ}
    (hab : xProj c a < xProj c b) (hbd : xProj c b < xProj c d)
    (hsl : slopeC c b d < slopeC c a b) :
    slopeC c b d < slopeC c a d ∧ slopeC c a d < slopeC c a b := by
  have h1 : (0 : ℝ) < xProj c b - xProj c a := sub_pos.mpr hab
  have h2 : (0 : ℝ) < xProj c d - xProj c b := sub_pos.mpr hbd
  have h3 : (0 : ℝ) < xProj c d - xProj c a := by linarith
  unfold slopeC at hsl ⊢
  have hmul1 : (xProj c b - xProj c a) * ((b.2 - a.2) / (xProj c b - xProj c a)) = b.2 - a.2 :=
    mul_div_cancel₀ _ (ne_of_gt h1)
  have hmul2 : (xProj c d - xProj c b) * ((d.2 - b.2) / (xProj c d - xProj c b)) = d.2 - b.2 :=
    mul_div_cancel₀ _ (ne_of_gt h2)
  constructor
  · rw [lt_div_iff₀ h3]; nlinarith
  · rw [div_lt_iff₀ h3]; nlinarith

private def IsCup (c : ℝ) (C : List (ℝ × ℝ)) : Prop :=
  C.Pairwise (fun a b => xProj c a < xProj c b) ∧
  ∀ (i : ℕ) (h : i + 2 < C.length),
    (0 : ℝ) < ccw (C.get ⟨i, by omega⟩) (C.get ⟨i + 1, by omega⟩) (C.get ⟨i + 2, h⟩)

private def IsCap (c : ℝ) (C : List (ℝ × ℝ)) : Prop :=
  C.Pairwise (fun a b => xProj c a < xProj c b) ∧
  ∀ (i : ℕ) (h : i + 2 < C.length),
    ccw (C.get ⟨i, by omega⟩) (C.get ⟨i + 1, by omega⟩) (C.get ⟨i + 2, h⟩) < (0 : ℝ)

private lemma pairwise_get_lt {c : ℝ} {C : List (ℝ × ℝ)}
    (hpw : C.Pairwise (fun a b => xProj c a < xProj c b))
    {i j : ℕ} (hij : i < j) (hj : j < C.length) :
    xProj c (C.get ⟨i, by omega⟩) < xProj c (C.get ⟨j, hj⟩) := by
  have := List.pairwise_iff_get.mp hpw
  exact this ⟨i, by omega⟩ ⟨j, hj⟩ hij

private lemma IsCup.slope_bounds {c : ℝ} {C : List (ℝ × ℝ)} (hC : IsCup c C)
    {i j : ℕ} (hij : i < j) (hj : j < C.length) :
    slopeC c (C.get ⟨i, by omega⟩) (C.get ⟨i + 1, by omega⟩) ≤
      slopeC c (C.get ⟨i, by omega⟩) (C.get ⟨j, hj⟩) ∧
    slopeC c (C.get ⟨i, by omega⟩) (C.get ⟨j, hj⟩) ≤
      slopeC c (C.get ⟨j - 1, by omega⟩) (C.get ⟨j, hj⟩) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i = j
    · subst heq
      simp only [Nat.add_sub_cancel]
      exact ⟨le_rfl, le_rfl⟩
    · have hij' : i < j := by omega
      obtain ⟨hlo, hhi⟩ := ih hij' (by omega)
      have hstep_ccw : (0 : ℝ) < ccw (C.get ⟨j - 1, by omega⟩) (C.get ⟨j, by omega⟩) (C.get ⟨j + 1, hj⟩) := by
        have h := hC.2 (j - 1) (by omega)
        have e1 : (⟨j - 1 + 1, by omega⟩ : Fin C.length) = ⟨j, by omega⟩ := Fin.ext (by show j - 1 + 1 = j; omega)
        have e2 : (⟨j - 1 + 2, by omega⟩ : Fin C.length) = ⟨j + 1, hj⟩ := Fin.ext (by show j - 1 + 2 = j + 1; omega)
        rwa [e1, e2] at h
      have hx1 : xProj c (C.get ⟨j - 1, by omega⟩) < xProj c (C.get ⟨j, by omega⟩) :=
        pairwise_get_lt hC.1 (by omega) (by omega)
      have hx2 : xProj c (C.get ⟨j, by omega⟩) < xProj c (C.get ⟨j + 1, hj⟩) :=
        pairwise_get_lt hC.1 (by omega) hj
      have hstep_sl : slopeC c (C.get ⟨j - 1, by omega⟩) (C.get ⟨j, by omega⟩) <
          slopeC c (C.get ⟨j, by omega⟩) (C.get ⟨j + 1, hj⟩) := by
        have hid := ccw_eq_slopeC_diff c hx1 hx2
        have hp1 : (0 : ℝ) < xProj c (C.get ⟨j, by omega⟩) - xProj c (C.get ⟨j - 1, by omega⟩) :=
          sub_pos.mpr hx1
        have hp2 : (0 : ℝ) < xProj c (C.get ⟨j + 1, hj⟩) - xProj c (C.get ⟨j, by omega⟩) :=
          sub_pos.mpr hx2
        have hpp := mul_pos hp1 hp2
        nlinarith
      have hx_ij : xProj c (C.get ⟨i, by omega⟩) < xProj c (C.get ⟨j, by omega⟩) :=
        pairwise_get_lt hC.1 hij' (by omega)
      have hlt_sl : slopeC c (C.get ⟨i, by omega⟩) (C.get ⟨j, by omega⟩) <
          slopeC c (C.get ⟨j, by omega⟩) (C.get ⟨j + 1, hj⟩) := lt_of_le_of_lt hhi hstep_sl
      obtain ⟨hb1, hb2⟩ := slopeC_between_of_lt c hx_ij hx2 hlt_sl
      simp only [Nat.add_sub_cancel]
      exact ⟨le_trans hlo (le_of_lt hb1), le_of_lt hb2⟩

private lemma IsCap.slope_bounds {c : ℝ} {C : List (ℝ × ℝ)} (hC : IsCap c C)
    {i j : ℕ} (hij : i < j) (hj : j < C.length) :
    slopeC c (C.get ⟨j - 1, by omega⟩) (C.get ⟨j, hj⟩) ≤
      slopeC c (C.get ⟨i, by omega⟩) (C.get ⟨j, hj⟩) ∧
    slopeC c (C.get ⟨i, by omega⟩) (C.get ⟨j, hj⟩) ≤
      slopeC c (C.get ⟨i, by omega⟩) (C.get ⟨i + 1, by omega⟩) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i = j
    · subst heq
      simp only [Nat.add_sub_cancel]
      exact ⟨le_rfl, le_rfl⟩
    · have hij' : i < j := by omega
      obtain ⟨hlo, hhi⟩ := ih hij' (by omega)
      have hstep_ccw : ccw (C.get ⟨j - 1, by omega⟩) (C.get ⟨j, by omega⟩) (C.get ⟨j + 1, hj⟩) < (0 : ℝ) := by
        have h := hC.2 (j - 1) (by omega)
        have e1 : (⟨j - 1 + 1, by omega⟩ : Fin C.length) = ⟨j, by omega⟩ := Fin.ext (by show j - 1 + 1 = j; omega)
        have e2 : (⟨j - 1 + 2, by omega⟩ : Fin C.length) = ⟨j + 1, hj⟩ := Fin.ext (by show j - 1 + 2 = j + 1; omega)
        rwa [e1, e2] at h
      have hx1 : xProj c (C.get ⟨j - 1, by omega⟩) < xProj c (C.get ⟨j, by omega⟩) :=
        pairwise_get_lt hC.1 (by omega) (by omega)
      have hx2 : xProj c (C.get ⟨j, by omega⟩) < xProj c (C.get ⟨j + 1, hj⟩) :=
        pairwise_get_lt hC.1 (by omega) hj
      have hstep_sl : slopeC c (C.get ⟨j, by omega⟩) (C.get ⟨j + 1, hj⟩) <
          slopeC c (C.get ⟨j - 1, by omega⟩) (C.get ⟨j, by omega⟩) := by
        have hid := ccw_eq_slopeC_diff c hx1 hx2
        have hp1 : (0 : ℝ) < xProj c (C.get ⟨j, by omega⟩) - xProj c (C.get ⟨j - 1, by omega⟩) :=
          sub_pos.mpr hx1
        have hp2 : (0 : ℝ) < xProj c (C.get ⟨j + 1, hj⟩) - xProj c (C.get ⟨j, by omega⟩) :=
          sub_pos.mpr hx2
        have hpp := mul_pos hp1 hp2
        nlinarith
      have hx_ij : xProj c (C.get ⟨i, by omega⟩) < xProj c (C.get ⟨j, by omega⟩) :=
        pairwise_get_lt hC.1 hij' (by omega)
      have hgt_sl : slopeC c (C.get ⟨j, by omega⟩) (C.get ⟨j + 1, hj⟩) <
          slopeC c (C.get ⟨i, by omega⟩) (C.get ⟨j, by omega⟩) := lt_of_lt_of_le hstep_sl hlo
      obtain ⟨hb1, hb2⟩ := slopeC_between_of_gt c hx_ij hx2 hgt_sl
      simp only [Nat.add_sub_cancel]
      exact ⟨le_of_lt hb1, le_trans (le_of_lt hb2) hhi⟩

private lemma isConvexPoly_of_all_triples_pos {V : List (ℝ × ℝ)} (hlen : 3 ≤ V.length)
    (htri : ∀ (i j k : ℕ) (_ : i < j) (_ : j < k) (hk : k < V.length),
      (0 : ℝ) < ccw (V.get ⟨i, by omega⟩) (V.get ⟨j, by omega⟩) (V.get ⟨k, hk⟩)) :
    IsConvexPoly V := by
  refine ⟨hlen, ?_⟩
  intro i j h1 h2
  have hi : i.1 < V.length := i.2
  have hj : j.1 < V.length := j.2
  have hjne : j.1 ≠ i.1 := fun h => h1 (Fin.ext h)
  by_cases hlast : i.1 + 1 = V.length
  · have hcn : cnext i = ⟨0, by omega⟩ := by
      ext; simp [cnext, hlast]
    rw [hcn]
    have hj0 : 0 < j.1 := by
      have : j.1 ≠ 0 := fun h => h2 (by rw [hcn]; exact Fin.ext h)
      omega
    have hpos := htri 0 j.1 i.1 hj0 (by omega) hi
    rw [ccw_cycle, ccw_cycle] at hpos
    exact hpos
  · have hcn : cnext i = ⟨i.1 + 1, by omega⟩ := by
      ext; simp [cnext, Nat.mod_eq_of_lt (by omega : i.1 + 1 < V.length)]
    rw [hcn]
    have hjne2 : j.1 ≠ i.1 + 1 := fun h => h2 (by rw [hcn]; exact Fin.ext h)
    by_cases hjlt : j.1 < i.1
    · have hpos := htri j.1 i.1 (i.1 + 1) hjlt (by omega) (by omega)
      rw [ccw_cycle] at hpos
      exact hpos
    · have hjgt : i.1 + 1 < j.1 := by omega
      exact htri i.1 (i.1 + 1) j.1 (by omega) hjgt hj

private lemma IsCup.isConvexPoly {c : ℝ} {C : List (ℝ × ℝ)} (hC : IsCup c C) (hlen : 3 ≤ C.length) :
    IsConvexPoly C := by
  refine isConvexPoly_of_all_triples_pos hlen ?_
  intro i j k hij hjk hk
  have hb1 := (hC.slope_bounds hij (by omega)).2
  have hb2 := (hC.slope_bounds hjk hk).1
  have hstep_ccw : (0 : ℝ) < ccw (C.get ⟨j - 1, by omega⟩) (C.get ⟨j, by omega⟩) (C.get ⟨j + 1, by omega⟩) := by
    have h := hC.2 (j - 1) (by omega)
    have e1 : (⟨j - 1 + 1, by omega⟩ : Fin C.length) = ⟨j, by omega⟩ := Fin.ext (by show j - 1 + 1 = j; omega)
    have e2 : (⟨j - 1 + 2, by omega⟩ : Fin C.length) = ⟨j + 1, by omega⟩ := Fin.ext (by show j - 1 + 2 = j + 1; omega)
    rwa [e1, e2] at h
  have hx1 := pairwise_get_lt hC.1 (show j - 1 < j by omega) (by omega)
  have hx2 := pairwise_get_lt hC.1 (show j < j + 1 by omega) (by omega)
  have hmid : slopeC c (C.get ⟨j - 1, by omega⟩) (C.get ⟨j, by omega⟩) <
      slopeC c (C.get ⟨j, by omega⟩) (C.get ⟨j + 1, by omega⟩) := by
    have hid := ccw_eq_slopeC_diff c hx1 hx2
    have hp1 : (0 : ℝ) < xProj c (C.get ⟨j, by omega⟩) - xProj c (C.get ⟨j - 1, by omega⟩) := sub_pos.mpr hx1
    have hp2 : (0 : ℝ) < xProj c (C.get ⟨j + 1, by omega⟩) - xProj c (C.get ⟨j, by omega⟩) := sub_pos.mpr hx2
    have hpp := mul_pos hp1 hp2
    nlinarith
  have hsl : slopeC c (C.get ⟨i, by omega⟩) (C.get ⟨j, by omega⟩) <
      slopeC c (C.get ⟨j, by omega⟩) (C.get ⟨k, hk⟩) := lt_of_le_of_lt hb1 (lt_of_lt_of_le hmid hb2)
  have hxij := pairwise_get_lt hC.1 hij (by omega)
  have hxjk := pairwise_get_lt hC.1 hjk hk
  rw [ccw_eq_slopeC_diff c hxij hxjk]
  exact mul_pos (mul_pos (sub_pos.mpr hxij) (sub_pos.mpr hxjk)) (sub_pos.mpr hsl)

private lemma IsCap.reverse_isConvexPoly {c : ℝ} {C : List (ℝ × ℝ)} (hC : IsCap c C) (hlen : 3 ≤ C.length) :
    IsConvexPoly C.reverse := by
  refine isConvexPoly_of_all_triples_pos (by simp [hlen]) ?_
  intro i j k hij hjk hk
  simp only [List.length_reverse] at hk
  set n := C.length
  set a := n - 1 - k
  set b := n - 1 - j
  set d := n - 1 - i
  have hab : a < b := by omega
  have hbd : b < d := by omega
  have hd : d < n := by omega
  have hb1 := (hC.slope_bounds hab (by omega)).1
  have hb2 := (hC.slope_bounds hbd hd).2
  have hstep_ccw : ccw (C.get ⟨b - 1, by omega⟩) (C.get ⟨b, by omega⟩) (C.get ⟨b + 1, by omega⟩) < (0 : ℝ) := by
    have h := hC.2 (b - 1) (by omega)
    have e1 : (⟨b - 1 + 1, by omega⟩ : Fin C.length) = ⟨b, by omega⟩ := Fin.ext (by show b - 1 + 1 = b; omega)
    have e2 : (⟨b - 1 + 2, by omega⟩ : Fin C.length) = ⟨b + 1, by omega⟩ := Fin.ext (by show b - 1 + 2 = b + 1; omega)
    rwa [e1, e2] at h
  have hx1 := pairwise_get_lt hC.1 (show b - 1 < b by omega) (by omega)
  have hx2 := pairwise_get_lt hC.1 (show b < b + 1 by omega) (by omega)
  have hmid : slopeC c (C.get ⟨b, by omega⟩) (C.get ⟨b + 1, by omega⟩) <
      slopeC c (C.get ⟨b - 1, by omega⟩) (C.get ⟨b, by omega⟩) := by
    have hid := ccw_eq_slopeC_diff c hx1 hx2
    have hp1 : (0 : ℝ) < xProj c (C.get ⟨b, by omega⟩) - xProj c (C.get ⟨b - 1, by omega⟩) := sub_pos.mpr hx1
    have hp2 : (0 : ℝ) < xProj c (C.get ⟨b + 1, by omega⟩) - xProj c (C.get ⟨b, by omega⟩) := sub_pos.mpr hx2
    have hpp := mul_pos hp1 hp2
    nlinarith
  have hsl : slopeC c (C.get ⟨b, by omega⟩) (C.get ⟨d, hd⟩) <
      slopeC c (C.get ⟨a, by omega⟩) (C.get ⟨b, by omega⟩) := lt_of_le_of_lt hb2 (lt_of_lt_of_le hmid hb1)
  have hxab := pairwise_get_lt hC.1 hab (by omega)
  have hxbd := pairwise_get_lt hC.1 hbd hd
  have hneg : ccw (C.get ⟨a, by omega⟩) (C.get ⟨b, by omega⟩) (C.get ⟨d, hd⟩) < (0 : ℝ) := by
    rw [ccw_eq_slopeC_diff c hxab hxbd]
    have hp := mul_pos (sub_pos.mpr hxab) (sub_pos.mpr hxbd)
    nlinarith
  have hrev_i : C.reverse.get ⟨i, by simp; omega⟩ = C.get ⟨d, hd⟩ := by
    simp [List.get_eq_getElem, List.getElem_reverse, d, n]
  have hrev_j : C.reverse.get ⟨j, by simp; omega⟩ = C.get ⟨b, by omega⟩ := by
    simp [List.get_eq_getElem, List.getElem_reverse, b, n]
  have hrev_k : C.reverse.get ⟨k, by simp; omega⟩ = C.get ⟨a, by omega⟩ := by
    simp [List.get_eq_getElem, List.getElem_reverse, a, n]
  rw [hrev_i, hrev_j, hrev_k]
  have hflip : ccw (C.get ⟨d, hd⟩) (C.get ⟨b, by omega⟩) (C.get ⟨a, by omega⟩) =
      -ccw (C.get ⟨a, by omega⟩) (C.get ⟨b, by omega⟩) (C.get ⟨d, hd⟩) := by
    unfold ccw; ring
  linarith

private def es : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ => 1
  | _, 1 => 1
  | 2, _ => 2
  | _, 2 => 2
  | a + 3, b + 3 => es (a + 2) (b + 3) + es (a + 3) (b + 2)
termination_by a b => a + b

private lemma es_two_left (b : ℕ) (hb : 2 ≤ b) : es 2 b = 2 := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
  unfold es; rfl

private lemma es_two_right (a : ℕ) (ha : 2 ≤ a) : es a 2 = 2 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  cases a' with
  | zero => unfold es; rfl
  | succ a'' => unfold es; rfl

private lemma es_succ_succ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    es (a + 1) (b + 1) = es a (b + 1) + es (a + 1) b := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
  conv_lhs => unfold es

private lemma filter_length_add_not {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

private lemma erdos_szekeres_cup_cap (c : ℝ) (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∀ L : List (ℝ × ℝ),
      L.Pairwise (fun x y => xProj c x < xProj c y) →
      (∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, x ≠ y → x ≠ z → y ≠ z → ccw x y z ≠ 0) →
      es a b ≤ L.length →
      (∃ C : List (ℝ × ℝ), (∀ x ∈ C, x ∈ L) ∧ C.length = a ∧ IsCup c C) ∨
      (∃ D : List (ℝ × ℝ), (∀ x ∈ D, x ∈ L) ∧ D.length = b ∧ IsCap c D) := by
  suffices h : ∀ s a b, a + b = s → 2 ≤ a → 2 ≤ b →
      ∀ L : List (ℝ × ℝ),
        L.Pairwise (fun x y => xProj c x < xProj c y) →
        (∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, x ≠ y → x ≠ z → y ≠ z → ccw x y z ≠ 0) →
        es a b ≤ L.length →
        (∃ C : List (ℝ × ℝ), (∀ x ∈ C, x ∈ L) ∧ C.length = a ∧ IsCup c C) ∨
        (∃ D : List (ℝ × ℝ), (∀ x ∈ D, x ∈ L) ∧ D.length = b ∧ IsCap c D) from
    h (a + b) a b rfl ha hb
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b hab ha hb L hpw hgp hlen
    by_cases ha2 : a = 2
    · subst ha2
      have hlen2 : 2 ≤ L.length := by
        rwa [es_two_left b hb] at hlen
      match L, hpw, hlen2 with
      | x :: y :: rest, hpw', _ =>
        left
        refine ⟨[x, y], fun z hz => by simp at hz ⊢; tauto, rfl, ?_, fun i hi => by simp at hi⟩
        rw [List.pairwise_cons] at hpw'
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, List.pairwise_singleton _ _⟩
        simp only [List.mem_singleton] at hz; rw [hz]
        exact hpw'.1 y (by simp)
    · by_cases hb2 : b = 2
      · subst hb2
        have hlen2 : 2 ≤ L.length := by
          rwa [es_two_right a ha] at hlen
        match L, hpw, hlen2 with
        | x :: y :: rest, hpw', _ =>
          right
          refine ⟨[x, y], fun z hz => by simp at hz ⊢; tauto, rfl, ?_, fun i hi => by simp at hi⟩
          rw [List.pairwise_cons] at hpw'
          refine List.pairwise_cons.mpr ⟨fun z hz => ?_, List.pairwise_singleton _ _⟩
          simp only [List.mem_singleton] at hz; rw [hz]
          exact hpw'.1 y (by simp)
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have hes_eq : es (a' + 1) (b' + 1) = es a' (b' + 1) + es (a' + 1) b' :=
          es_succ_succ a' b' (by omega) (by omega)
        rw [hes_eq] at hlen
        let isEnd : ℝ × ℝ → Prop := fun p =>
          ∃ C : List (ℝ × ℝ), (∀ x ∈ C, x ∈ L) ∧ C.length = a' ∧ IsCup c C ∧ C.getLast? = some p
        let E := L.filter (fun p => decide (isEnd p))
        let F := L.filter (fun p => !decide (isEnd p))
        have hEF : E.length + F.length = L.length := filter_length_add_not L _
        have hEsub : ∀ x ∈ E, x ∈ L := fun x hx => (List.mem_filter.mp hx).1
        have hFsub : ∀ x ∈ F, x ∈ L := fun x hx => (List.mem_filter.mp hx).1
        have hEpw : E.Pairwise (fun x y => xProj c x < xProj c y) := hpw.sublist (List.filter_sublist)
        have hFpw : F.Pairwise (fun x y => xProj c x < xProj c y) := hpw.sublist (List.filter_sublist)
        by_cases hFbig : es a' (b' + 1) ≤ F.length
        · have hres := ih (a' + (b' + 1)) (by omega) a' (b' + 1) rfl (by omega) (by omega) F hFpw
            (fun x hx y hy z hz => hgp x (hFsub x hx) y (hFsub y hy) z (hFsub z hz)) hFbig
          rcases hres with ⟨C, hCF, hClen, hCcup⟩ | ⟨D, hDF, hDlen, hDcap⟩
          · exfalso
            have hCne : C ≠ [] := by intro h; rw [h] at hClen; simp at hClen; omega
            let p := C.getLast hCne
            have hpC : p ∈ C := List.getLast_mem hCne
            have hpF : p ∈ F := hCF p hpC
            have hnot : ¬ isEnd p := by
              have := (List.mem_filter.mp hpF).2
              simpa using this
            apply hnot
            exact ⟨C, fun x hx => hFsub x (hCF x hx), hClen, hCcup, List.getLast?_eq_some_getLast hCne⟩
          · exact Or.inr ⟨D, fun x hx => hFsub x (hDF x hx), hDlen, hDcap⟩
        · have hEbig : es (a' + 1) b' ≤ E.length := by omega
          have hres := ih ((a' + 1) + b') (by omega) (a' + 1) b' rfl (by omega) (by omega) E hEpw
            (fun x hx y hy z hz => hgp x (hEsub x hx) y (hEsub y hy) z (hEsub z hz)) hEbig
          rcases hres with ⟨C, hCE, hClen, hCcup⟩ | ⟨D, hDE, hDlen, hDcap⟩
          · exact Or.inl ⟨C, fun x hx => hEsub x (hCE x hx), hClen, hCcup⟩
          · -- D is a b'-cap in E; extend either C or D!
            have hDge2 : 2 ≤ D.length := by omega
            match D, hDE, hDlen, hDcap, hDge2 with
            | d0 :: d1 :: Dtail, hDE', hDlen', hDcap', _ =>
              have hd0E : d0 ∈ E := hDE' d0 (by simp)
              have hd0_end : isEnd d0 := by
                have := (List.mem_filter.mp hd0E).2
                simpa using this
              obtain ⟨C, hCL, hClen, hCcup, hClast⟩ := hd0_end
              let u := C.get ⟨a' - 2, by omega⟩
              have hd0_last : C.get ⟨a' - 1, by omega⟩ = d0 := by
                have hCne : C ≠ [] := by intro h; rw [h] at hClen; simp at hClen; omega
                have h1 : C.getLast? = some (C.get ⟨C.length - 1, by omega⟩) := by
                  rw [List.getLast?_eq_some_getLast hCne, List.getLast_eq_getElem]
                  rfl
                rw [hClast] at h1
                have h2 := Option.some.inj h1
                have hidx : C.get ⟨a' - 1, by omega⟩ = C.get ⟨C.length - 1, by omega⟩ :=
                  congrArg C.get (Fin.ext (by show a' - 1 = C.length - 1; omega))
                rw [hidx, ← h2]
              have huL : u ∈ L := hCL u (List.get_mem _ _)
              have hd0L : d0 ∈ L := hEsub d0 hd0E
              have hd1L : d1 ∈ L := hEsub d1 (hDE' d1 (by simp))
              have hx_ud0 : xProj c u < xProj c d0 := by
                rw [← hd0_last]
                exact pairwise_get_lt hCcup.1 (by omega) (by omega)
              have hx_d0d1 : xProj c d0 < xProj c d1 :=
                (List.pairwise_cons.mp hDcap'.1).1 d1 (by simp)
              have hne1 : u ≠ d0 := fun h => by rw [h] at hx_ud0; exact lt_irrefl _ hx_ud0
              have hne2 : u ≠ d1 := fun h => by rw [h] at hx_ud0; linarith
              have hne3 : d0 ≠ d1 := fun h => by rw [h] at hx_d0d1; exact lt_irrefl _ hx_d0d1
              have hccw_ne : ccw u d0 d1 ≠ 0 := hgp u huL d0 hd0L d1 hd1L hne1 hne2 hne3
              rcases lt_or_gt_of_ne hccw_ne with hneg | hpos
              · -- Prepend u to D to get a (b' + 1)-cap
                right
                refine ⟨u :: d0 :: d1 :: Dtail, ?_, by simp [hDlen'], ?_, ?_⟩
                · intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact huL
                  · exact hEsub x (hDE' x hx')
                · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hDcap'.1⟩
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact hx_ud0
                  · exact lt_trans hx_ud0 ((List.pairwise_cons.mp hDcap'.1).1 y hy')
                · intro i hi
                  cases i with
                  | zero => exact hneg
                  | succ i' =>
                    have h := hDcap'.2 i' (by simp at hi ⊢; omega)
                    exact h
              · -- Append d1 to C to get an (a' + 1)-cup
                left
                refine ⟨C ++ [d1], ?_, by simp [hClen], ?_, ?_⟩
                · intro x hx
                  rcases List.mem_append.mp hx with hxC | hxd1
                  · exact hCL x hxC
                  · simp only [List.mem_singleton] at hxd1; subst hxd1; exact hd1L
                · rw [List.pairwise_append]
                  refine ⟨hCcup.1, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
                  simp only [List.mem_singleton] at hy; subst hy
                  obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hx
                  have hle : xProj c (C.get idx) ≤ xProj c d0 := by
                    by_cases hlast_i : idx.1 = a' - 1
                    · rw [← hd0_last]
                      exact le_of_eq (congrArg (fun k => xProj c (C.get k)) (Fin.ext hlast_i))
                    · rw [← hd0_last]
                      exact le_of_lt (pairwise_get_lt hCcup.1 (by omega) (by omega))
                  linarith
                · intro i hi
                  simp only [List.length_append, List.length_singleton] at hi
                  by_cases hi_old : i + 2 < C.length
                  · have h := hCcup.2 i hi_old
                    have hg1 : (C ++ [d1]).get ⟨i, by simp; omega⟩ = C.get ⟨i, by omega⟩ := by
                      simp [List.get_eq_getElem, List.getElem_append_left (by omega : i < C.length)]
                    have hg2 : (C ++ [d1]).get ⟨i + 1, by simp; omega⟩ = C.get ⟨i + 1, by omega⟩ := by
                      simp [List.get_eq_getElem, List.getElem_append_left (by omega : i + 1 < C.length)]
                    have hg3 : (C ++ [d1]).get ⟨i + 2, by simp; omega⟩ = C.get ⟨i + 2, hi_old⟩ := by
                      simp [List.get_eq_getElem, List.getElem_append_left hi_old]
                    rw [hg1, hg2, hg3]; exact h
                  · have hi_eq : i = a' - 2 := by omega
                    have hg1 : (C ++ [d1]).get ⟨i, by simp; omega⟩ = u := by
                      simp only [List.get_eq_getElem, List.getElem_append_left (by omega : i < C.length), u]
                      congr 1
                    have hg2 : (C ++ [d1]).get ⟨i + 1, by simp; omega⟩ = d0 := by
                      rw [← hd0_last]
                      simp only [List.get_eq_getElem, List.getElem_append_left (by omega : i + 1 < C.length)]
                      congr 1; omega
                    have hg3 : (C ++ [d1]).get ⟨i + 2, by simp; omega⟩ = d1 := by
                      have hge : C.length ≤ i + 2 := by omega
                      have h0 : i + 2 - C.length = 0 := by omega
                      simp [List.get_eq_getElem, List.getElem_append_right hge, h0]
                    rw [hg1, hg2, hg3]; exact hpos

/-- Every sufficiently large point set with no `k` collinear points contains a strictly convex
    `M`-gon (`M ≥ 3`). -/
private lemma exists_convexPoly_of_large {k M : ℕ} (hM : 3 ≤ M) {P : Finset (ℝ × ℝ)}
    (hcol : ¬ HasCollinear k P)
    (hcard : es M M + es M M * es M M * k ≤ #P) :
    ∃ V : List (ℝ × ℝ), IsConvexPoly V ∧ V.length = M ∧ (∀ v ∈ V, v ∈ P) := by
  obtain ⟨Q, hQP, hQcard, hQgp⟩ := exists_general_position_subset hcol (es M M) hcard
  obtain ⟨c, hc_inj⟩ := exists_xProj_injOn Q
  obtain ⟨L, hLlen, hLQ, hLpw⟩ := exists_sorted_list_of_injOn c Q hc_inj
  have hLgp : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, x ≠ y → x ≠ z → y ≠ z → ccw x y z ≠ 0 :=
    fun x hx y hy z hz => hQgp x (hLQ x hx) y (hLQ y hy) z (hLQ z hz)
  have hres := erdos_szekeres_cup_cap c M M (by omega) (by omega) L hLpw hLgp (by omega)
  rcases hres with ⟨C, hCL, hClen, hCcup⟩ | ⟨D, hDL, hDlen, hDcap⟩
  · exact ⟨C, hCcup.isConvexPoly (by omega), hClen, fun v hv => hQP (hLQ v (hCL v hv))⟩
  · refine ⟨D.reverse, hDcap.reverse_isConvexPoly (by omega), by simp [hDlen], fun v hv => ?_⟩
    exact hQP (hLQ v (hDL v (List.mem_reverse.mp hv)))


/-! ### Stage 4: Line Parametrization, 4-Zone Lemma, Super-Lemma, and Sector Theorem -/

private noncomputable def lineParam (u v p : ℝ × ℝ) : ℝ :=
  ((v.1 - u.1) * (p.1 - u.1) + (v.2 - u.2) * (p.2 - u.2)) /
  ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2)

private lemma distSq_pos {u v : ℝ × ℝ} (huv : u ≠ v) :
    (0 : ℝ) < (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 := by
  by_contra h
  push Not at h
  have h1 : (0 : ℝ) ≤ (v.1 - u.1) ^ 2 := sq_nonneg _
  have h2 : (0 : ℝ) ≤ (v.2 - u.2) ^ 2 := sq_nonneg _
  have hz1 : v.1 - u.1 = 0 := by nlinarith
  have hz2 : v.2 - u.2 = 0 := by nlinarith
  apply huv; ext <;> linarith

private lemma lineParam_left (u v : ℝ × ℝ) : lineParam u v u = 0 := by
  unfold lineParam; simp

private lemma lineParam_right {u v : ℝ × ℝ} (huv : u ≠ v) : lineParam u v v = 1 := by
  unfold lineParam
  have hd : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 ≠ 0 := ne_of_gt (distSq_pos huv)
  have hnum : (v.1 - u.1) * (v.1 - u.1) + (v.2 - u.2) * (v.2 - u.2) =
      (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 := by ring
  rw [hnum, div_self hd]

private lemma eq_affine_of_ccw_zero {u v p : ℝ × ℝ} (huv : u ≠ v) (h : ccw u v p = 0) :
    p = (1 - lineParam u v p) • u + lineParam u v p • v := by
  have hd : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 ≠ 0 := ne_of_gt (distSq_pos huv)
  unfold ccw at h
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    unfold lineParam
    have hkey : ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2) * p.1 =
        ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 -
          ((v.1 - u.1) * (p.1 - u.1) + (v.2 - u.2) * (p.2 - u.2))) * u.1 +
        ((v.1 - u.1) * (p.1 - u.1) + (v.2 - u.2) * (p.2 - u.2)) * v.1 := by
      have h0 : (v.2 - u.2) * ((v.1 - u.1) * (p.2 - u.2) - (v.2 - u.2) * (p.1 - u.1)) = 0 := by
        rw [h, mul_zero]
      linarith
    field_simp [hd]
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    unfold lineParam
    have hkey : ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2) * p.2 =
        ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 -
          ((v.1 - u.1) * (p.1 - u.1) + (v.2 - u.2) * (p.2 - u.2))) * u.2 +
        ((v.1 - u.1) * (p.1 - u.1) + (v.2 - u.2) * (p.2 - u.2)) * v.2 := by
      have h0 : (v.1 - u.1) * ((v.1 - u.1) * (p.2 - u.2) - (v.2 - u.2) * (p.1 - u.1)) = 0 := by
        rw [h, mul_zero]
      linarith
    field_simp [hd]
    linarith

private lemma ccw_eq_lineParam_diff {u v p q : ℝ × ℝ} (huv : u ≠ v)
    (hp : ccw u v p = 0) (hq : ccw u v q = 0) (x : ℝ × ℝ) :
    ccw p q x = (lineParam u v q - lineParam u v p) * ccw u v x := by
  have hp' := eq_affine_of_ccw_zero huv hp
  have hq' := eq_affine_of_ccw_zero huv hq
  have hp1 := congrArg Prod.fst hp'
  have hp2 := congrArg Prod.snd hp'
  have hq1 := congrArg Prod.fst hq'
  have hq2 := congrArg Prod.snd hq'
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp1 hp2 hq1 hq2
  unfold ccw
  rw [hp1, hp2, hq1, hq2]
  ring

private lemma lineParam_inj_on_line {u v p q : ℝ × ℝ} (huv : u ≠ v)
    (hp : ccw u v p = 0) (hq : ccw u v q = 0) (h : lineParam u v p = lineParam u v q) :
    p = q := by
  rw [eq_affine_of_ccw_zero huv hp, eq_affine_of_ccw_zero huv hq, h]

private lemma lineParam_affine_combo {u v : ℝ × ℝ} (huv : u ≠ v) (t : ℝ) :
    lineParam u v ((1 - t) • u + t • v) = t := by
  have hd : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 ≠ 0 := ne_of_gt (distSq_pos huv)
  unfold lineParam
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hnum : (v.1 - u.1) * ((1 - t) * u.1 + t * v.1 - u.1) +
      (v.2 - u.2) * ((1 - t) * u.2 + t * v.2 - u.2) =
      t * ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2) := by ring
  rw [hnum, mul_div_cancel_right₀ _ hd]

private lemma lineParam_rescale {u v p q w : ℝ × ℝ} (huv : u ≠ v)
    (hp : ccw u v p = 0) (hq : ccw u v q = 0) (hw : ccw u v w = 0) (hpq : p ≠ q) :
    lineParam p q w = (lineParam u v w - lineParam u v p) / (lineParam u v q - lineParam u v p) := by
  have hne : lineParam u v q - lineParam u v p ≠ 0 :=
    sub_ne_zero.mpr (fun h => hpq (lineParam_inj_on_line huv hp hq h.symm))
  set lam := (lineParam u v w - lineParam u v p) / (lineParam u v q - lineParam u v p)
  have hw_eq : w = (1 - lam) • p + lam • q := by
    rw [eq_affine_of_ccw_zero huv hw, eq_affine_of_ccw_zero huv hp, eq_affine_of_ccw_zero huv hq]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      dsimp only [lam]; field_simp [hne]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      dsimp only [lam]; field_simp [hne]; ring
  rw [hw_eq, lineParam_affine_combo hpq]

private lemma IsConvexPoly.lineParam_edge_bounds {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    (i : Fin V.length) {p : ℝ × ℝ} (hp : p ∈ convPoly V)
    (h0 : ccw (V.get i) (V.get (cnext i)) p = 0) :
    (0 : ℝ) ≤ lineParam (V.get i) (V.get (cnext i)) p ∧
    lineParam (V.get i) (V.get (cnext i)) p ≤ 1 := by
  have haff := eq_affine_of_ccw_zero (hV.edge_ne i) h0
  set t := lineParam (V.get i) (V.get (cnext i)) p
  have h1 : (0 : ℝ) ≤ ccw (V.get (cprev i)) (V.get i) p := by
    have h := hp (cprev i); rwa [cnext_cprev] at h
  have h2 : (0 : ℝ) ≤ ccw (V.get (cnext i)) (V.get (cnext (cnext i))) p := hp (cnext i)
  rw [haff, ccw_affine_combo _ _ _ _ (1 - t) t (by ring), ccw_self_right, mul_zero, zero_add] at h1
  rw [haff, ccw_affine_combo _ _ _ _ (1 - t) t (by ring), ccw_self_outer, mul_zero, add_zero] at h2
  have hD1 : (0 : ℝ) < ccw (V.get (cprev i)) (V.get i) (V.get (cnext i)) :=
    hV.ccw_cprev_self_cnext i
  have hD2 : (0 : ℝ) < ccw (V.get (cnext i)) (V.get (cnext (cnext i))) (V.get i) := by
    have h := hV.ccw_cprev_self_cnext (cnext i)
    rw [cprev_cnext] at h
    rwa [ccw_cycle] at h
  constructor <;> nlinarith

/-- If `y ∈ convPoly V` lies on line `a b`, where `v0 ∈ V` has `ccw a b v0 = 0` and every other
    vertex `v ∈ V` has `0 < ccw a b v`, then `y = v0`. -/
private lemma eq_of_ccw_zero_unique_vert {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    {a b v0 y : ℝ × ℝ} (hv0 : v0 ∈ V) (hy : y ∈ convPoly V)
    (hy0 : ccw a b y = 0) (hv0_zero : ccw a b v0 = 0)
    (hother : ∀ v ∈ V, v ≠ v0 → (0 : ℝ) < ccw a b v) :
    y = v0 := by
  rw [hV.convPoly_eq_convexHull] at hy
  let S : Finset (ℝ × ℝ) := V.toFinset.erase v0
  have hS_ne : (S : Set (ℝ × ℝ)).Nonempty := by
    have hcard : #V.toFinset = V.length := List.toFinset_card_of_nodup hV.nodup
    have hlen := hV.len_ge
    have hpos : 0 < #S := by
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hv0), hcard]; omega
    exact Finset.coe_nonempty.mpr (Finset.card_pos.mp hpos)
  have hins : (V.toFinset : Set (ℝ × ℝ)) = insert v0 (S : Set (ℝ × ℝ)) := by
    ext x
    simp only [S, Finset.mem_coe, Set.mem_insert_iff, Finset.mem_erase, List.mem_toFinset]
    by_cases hx : x = v0
    · subst hx; simp [hv0]
    · simp [hx]
  rw [hins, convexHull_insert hS_ne, mem_convexJoin] at hy
  obtain ⟨x0, hx0, z, hz, α, β, hα, hβ, hαβ, hcomb⟩ := hy
  simp only [Set.mem_singleton_iff] at hx0; rw [hx0] at hcomb
  have hz_pos : (0 : ℝ) < ccw a b z := by
    have hsub : (S : Set (ℝ × ℝ)) ⊆ {p | (0 : ℝ) < ccw a b p} := by
      intro x hx
      simp only [S, Finset.mem_coe, Finset.mem_erase, List.mem_toFinset] at hx
      exact hother x hx.2 hx.1
    exact convexHull_min hsub (convex_ccw_pos a b) hz
  have hcalc : ccw a b y = α * ccw a b v0 + β * ccw a b z := by
    rw [← hcomb]; exact ccw_affine_combo a b v0 z α β hαβ
  rw [hy0, hv0_zero, mul_zero, zero_add] at hcalc
  have hβ0 : β = 0 := (mul_eq_zero.mp hcalc.symm).resolve_right (ne_of_gt hz_pos)
  have hα1 : α = 1 := by linarith
  rw [← hcomb, hα1, hβ0, one_smul, zero_smul, add_zero]

/-- 4-Zone Lemma: an empty convex quad `[a1, a2, q2, q1]` with a point `c ∈ P` strictly in the
    zone across edge `q2 → q1` yields an empty pentagon in `P`. -/
private lemma empty_pentagon_of_quad_zone {P : Finset (ℝ × ℝ)}
    {a1 a2 q2 q1 : ℝ × ℝ}
    (hQ : IsConvexPoly [a1, a2, q2, q1])
    (ha1 : a1 ∈ P) (ha2 : a2 ∈ P) (hq2 : q2 ∈ P) (hq1 : q1 ∈ P)
    (hempty : ∀ p ∈ P, p ∈ convPoly [a1, a2, q2, q1] → p ∈ ([a1, a2, q2, q1] : List (ℝ × ℝ)))
    {c0 : ℝ × ℝ} (hc0 : c0 ∈ P)
    (hc1 : (0 : ℝ) < ccw q1 q2 c0) (hc2 : (0 : ℝ) < ccw q1 a1 c0) (hc3 : (0 : ℝ) < ccw a2 q2 c0) :
    HasEmptyPentagon P := by
  let Z : Finset (ℝ × ℝ) := P.filter (fun x =>
    (0 : ℝ) < ccw q1 q2 x ∧ (0 : ℝ) < ccw q1 a1 x ∧ (0 : ℝ) < ccw a2 q2 x)
  have hZne : Z.Nonempty := ⟨c0, Finset.mem_filter.mpr ⟨hc0, hc1, hc2, hc3⟩⟩
  obtain ⟨x, hxZ, hxmin⟩ := Finset.exists_min_image Z (fun p => ccw q1 q2 p) hZne
  rw [Finset.mem_filter] at hxZ
  obtain ⟨hxP, hx1, hx2, hx3⟩ := hxZ
  -- Extract all positive ccw inequalities from hQ
  have h_a1a2_q2 : (0 : ℝ) < ccw a1 a2 q2 := by
    simpa [cnext] using hQ.pos ⟨0, by simp⟩ ⟨2, by simp⟩ (by simp) (by simp [cnext])
  have h_a1a2_q1 : (0 : ℝ) < ccw a1 a2 q1 := by
    simpa [cnext] using hQ.pos ⟨0, by simp⟩ ⟨3, by simp⟩ (by simp) (by simp [cnext])
  have h_a2q2_q1 : (0 : ℝ) < ccw a2 q2 q1 := by
    simpa [cnext] using hQ.pos ⟨1, by simp⟩ ⟨3, by simp⟩ (by simp) (by simp [cnext])
  have h_a2q2_a1 : (0 : ℝ) < ccw a2 q2 a1 := by
    simpa [cnext] using hQ.pos ⟨1, by simp⟩ ⟨0, by simp⟩ (by simp) (by simp [cnext])
  have h_q2q1_a1 : (0 : ℝ) < ccw q2 q1 a1 := by
    simpa [cnext] using hQ.pos ⟨2, by simp⟩ ⟨0, by simp⟩ (by simp) (by simp [cnext])
  have h_q2q1_a2 : (0 : ℝ) < ccw q2 q1 a2 := by
    simpa [cnext] using hQ.pos ⟨2, by simp⟩ ⟨1, by simp⟩ (by simp) (by simp [cnext])
  have h_q1a1_a2 : (0 : ℝ) < ccw q1 a1 a2 := by
    simpa [cnext] using hQ.pos ⟨3, by simp⟩ ⟨1, by simp⟩ (by simp) (by simp [cnext])
  have h_q1a1_q2 : (0 : ℝ) < ccw q1 a1 q2 := by
    simpa [cnext] using hQ.pos ⟨3, by simp⟩ ⟨2, by simp⟩ (by simp) (by simp [cnext])
  have hq1q2_ne : q1 ≠ q2 := by
    simpa [cnext] using (hQ.edge_ne ⟨2, by simp⟩).symm
  -- Step 1: intersection p1 of segment a1--x with line q1--q2 gives 0 < ccw a1 a2 x and 0 < ccw q2 x a1
  have h_a1a2_x_and_q2xa1 : (0 : ℝ) < ccw a1 a2 x ∧ (0 : ℝ) < ccw q2 x a1 := by
    set s := ccw q1 q2 x
    set t := ccw q2 q1 a1
    have hst : (0 : ℝ) < s + t := by linarith
    let p1 : ℝ × ℝ := (s / (s + t)) • a1 + (t / (s + t)) • x
    have hsum1 : s / (s + t) + t / (s + t) = 1 := by
      rw [← add_div, div_self (ne_of_gt hst)]
    have hp1_line : ccw q1 q2 p1 = 0 := by
      dsimp only [p1]
      rw [ccw_affine_combo q1 q2 a1 x _ _ hsum1]
      have hneg : ccw q1 q2 a1 = -t := by dsimp only [t]; rw [ccw_swap_first]
      rw [hneg]; field_simp [ne_of_gt hst]; ring
    set lam := lineParam q1 q2 p1
    have hp1_eq : p1 = (1 - lam) • q1 + lam • q2 := eq_affine_of_ccw_zero hq1q2_ne hp1_line
    have hlam_pos : (0 : ℝ) < lam := by
      have hA : (0 : ℝ) < ccw q1 a1 p1 := by
        dsimp only [p1]
        rw [ccw_affine_combo q1 a1 a1 x _ _ hsum1, ccw_self_right, mul_zero, zero_add]
        exact mul_pos (div_pos h_q2q1_a1 hst) hx2
      have hB : ccw q1 a1 p1 = lam * ccw q1 a1 q2 := by
        rw [hp1_eq, ccw_affine_combo q1 a1 q1 q2 (1 - lam) lam (by ring),
            ccw_self_outer, mul_zero, zero_add]
      nlinarith
    have hlam_lt1 : lam < 1 := by
      have hA : (0 : ℝ) < ccw a2 q2 p1 := by
        dsimp only [p1]
        rw [ccw_affine_combo a2 q2 a1 x _ _ hsum1]
        exact add_pos (mul_pos (div_pos hx1 hst) h_a2q2_a1) (mul_pos (div_pos h_q2q1_a1 hst) hx3)
      have hB : ccw a2 q2 p1 = (1 - lam) * ccw a2 q2 q1 := by
        rw [hp1_eq, ccw_affine_combo a2 q2 q1 q2 (1 - lam) lam (by ring),
            ccw_self_right, mul_zero, add_zero]
      nlinarith
    constructor
    · have hA : (0 : ℝ) < ccw a1 a2 p1 := by
        rw [hp1_eq, ccw_affine_combo a1 a2 q1 q2 (1 - lam) lam (by ring)]
        exact add_pos (mul_pos (by linarith) h_a1a2_q1) (mul_pos hlam_pos h_a1a2_q2)
      have hB : ccw a1 a2 p1 = (t / (s + t)) * ccw a1 a2 x := by
        dsimp only [p1]
        rw [ccw_affine_combo a1 a2 a1 x _ _ hsum1, ccw_self_outer, mul_zero, zero_add]
      have htpos : (0 : ℝ) < t / (s + t) := div_pos h_q2q1_a1 hst
      nlinarith
    · have hA : (0 : ℝ) < ccw q2 x p1 := by
        rw [hp1_eq, ccw_affine_combo q2 x q1 q2 (1 - lam) lam (by ring),
            ccw_self_outer, mul_zero, add_zero]
        have : ccw q2 x q1 = ccw q1 q2 x := (ccw_cycle q1 q2 x).symm
        rw [this]
        exact mul_pos (by linarith) hx1
      have hB : ccw q2 x p1 = (s / (s + t)) * ccw q2 x a1 := by
        dsimp only [p1]
        rw [ccw_affine_combo q2 x a1 x _ _ hsum1, ccw_self_right, mul_zero, add_zero]
      have hspos : (0 : ℝ) < s / (s + t) := div_pos hx1 hst
      nlinarith
  have h_a1a2_x : (0 : ℝ) < ccw a1 a2 x := h_a1a2_x_and_q2xa1.1
  have h_q2x_a1 : (0 : ℝ) < ccw q2 x a1 := h_a1a2_x_and_q2xa1.2
  -- Step 2: intersection p2 of segment a2--x with line q1--q2 gives 0 < ccw x q1 a2
  have h_xq1_a2 : (0 : ℝ) < ccw x q1 a2 := by
    set s := ccw q1 q2 x
    set t := ccw q2 q1 a2
    have hst : (0 : ℝ) < s + t := by linarith
    let p2 : ℝ × ℝ := (s / (s + t)) • a2 + (t / (s + t)) • x
    have hsum2 : s / (s + t) + t / (s + t) = 1 := by
      rw [← add_div, div_self (ne_of_gt hst)]
    have hp2_line : ccw q1 q2 p2 = 0 := by
      dsimp only [p2]
      rw [ccw_affine_combo q1 q2 a2 x _ _ hsum2]
      have hneg : ccw q1 q2 a2 = -t := by dsimp only [t]; rw [ccw_swap_first]
      rw [hneg]; field_simp [ne_of_gt hst]; ring
    set lam := lineParam q1 q2 p2
    have hp2_eq : p2 = (1 - lam) • q1 + lam • q2 := eq_affine_of_ccw_zero hq1q2_ne hp2_line
    have hlam_pos : (0 : ℝ) < lam := by
      have hA : (0 : ℝ) < ccw q1 a1 p2 := by
        dsimp only [p2]
        rw [ccw_affine_combo q1 a1 a2 x _ _ hsum2]
        exact add_pos (mul_pos (div_pos hx1 hst) h_q1a1_a2) (mul_pos (div_pos h_q2q1_a2 hst) hx2)
      have hB : ccw q1 a1 p2 = lam * ccw q1 a1 q2 := by
        rw [hp2_eq, ccw_affine_combo q1 a1 q1 q2 (1 - lam) lam (by ring),
            ccw_self_outer, mul_zero, zero_add]
      nlinarith
    have hA : (0 : ℝ) < ccw x q1 p2 := by
      rw [hp2_eq, ccw_affine_combo x q1 q1 q2 (1 - lam) lam (by ring),
          ccw_self_right, mul_zero, zero_add]
      have : ccw x q1 q2 = ccw q1 q2 x := ccw_cycle _ _ _
      rw [this]
      exact mul_pos hlam_pos hx1
    have hB : ccw x q1 p2 = (s / (s + t)) * ccw x q1 a2 := by
      dsimp only [p2]
      rw [ccw_affine_combo x q1 a2 x _ _ hsum2, ccw_self_outer, mul_zero, add_zero]
    have hspos : (0 : ℝ) < s / (s + t) := div_pos hx1 hst
    nlinarith
  -- Step 3: Build the empty convex pentagon V5 = [a1, a2, q2, x, q1]
  let V5 : List (ℝ × ℝ) := [a1, a2, q2, x, q1]
  have hV5 : IsConvexPoly V5 := by
    refine ⟨by simp [V5], ?_⟩
    intro i j h1 h2
    fin_cases i <;> fin_cases j <;> simp [cnext, V5] at h1 h2 ⊢
    · exact h_a1a2_q2
    · exact h_a1a2_x
    · exact h_a1a2_q1
    · exact h_a2q2_a1
    · exact hx3
    · exact h_a2q2_q1
    · exact h_q2x_a1
    · rw [← ccw_cycle]; exact hx3
    · rw [← ccw_cycle]; exact hx1
    · rw [ccw_cycle]; exact hx2
    · exact h_xq1_a2
    · rw [ccw_cycle]; exact hx1
    · exact h_q1a1_a2
    · exact h_q1a1_q2
    · exact hx2
  refine hasEmptyPentagon_of_isConvexPoly hV5 rfl ?_ ?_
  · intro v hv
    simp only [V5, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro y hyP hyConv
    by_cases hbelow : (0 : ℝ) ≤ ccw q2 q1 y
    · have hyQ : y ∈ convPoly [a1, a2, q2, q1] := by
        intro i
        fin_cases i
        · exact hyConv ⟨0, by simp [V5]⟩
        · exact hyConv ⟨1, by simp [V5]⟩
        · exact hbelow
        · simpa [V5, cnext] using hyConv ⟨4, by simp [V5]⟩
      have hmem := hempty y hyP hyQ
      simp only [V5, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      tauto
    · push Not at hbelow
      have hy_q1q2 : (0 : ℝ) < ccw q1 q2 y := by rw [ccw_swap_first]; linarith
      have hy_q2x : (0 : ℝ) ≤ ccw q2 x y := hyConv ⟨2, by simp [V5]⟩
      have hy_xq1 : (0 : ℝ) ≤ ccw x q1 y := hyConv ⟨3, by simp [V5]⟩
      -- Write y in barycentric coordinates of △(q1, q2, x)
      set D := ccw q1 q2 x
      set α := ccw q2 x y / D
      set β := ccw x q1 y / D
      set γ := ccw q1 q2 y / D
      have hDne : D ≠ 0 := ne_of_gt hx1
      have hα : (0 : ℝ) ≤ α := div_nonneg hy_q2x (le_of_lt hx1)
      have hβ : (0 : ℝ) ≤ β := div_nonneg hy_xq1 (le_of_lt hx1)
      have hγ : (0 : ℝ) < γ := div_pos hy_q1q2 hx1
      have hsum : α + β + γ = 1 := by
        dsimp only [α, β, γ]
        rw [← add_div, ← add_div]
        have hnum : ccw q2 x y + ccw x q1 y + ccw q1 q2 y = D := by
          dsimp only [D]; unfold ccw; ring
        rw [hnum, div_self hDne]
      have hy_eq : α • q1 + β • q2 + γ • x = y := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          dsimp only [α, β, γ]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
              ← add_div, ← add_div, div_eq_iff hDne]
          dsimp only [D]; unfold ccw; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          dsimp only [α, β, γ]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
              ← add_div, ← add_div, div_eq_iff hDne]
          dsimp only [D]; unfold ccw; ring
      by_cases hγ1 : γ = 1
      · have hα0 : α = 0 := by linarith
        have hβ0 : β = 0 := by linarith
        have hyx : y = x := by rw [← hy_eq, hα0, hβ0, hγ1]; simp
        subst hyx; simp [V5]
      · exfalso
        have hγ_lt : γ < 1 := lt_of_le_of_ne (by linarith) hγ1
        have hy_lt : ccw q1 q2 y < ccw q1 q2 x := by
          have : ccw q1 q2 y = γ * D := by dsimp only [γ]; rw [div_mul_cancel₀ _ hDne]
          dsimp only [D] at this
          nlinarith
        -- Show y ∈ Z to contradict hxmin
        have hccw_comb : ∀ u v : ℝ × ℝ,
            ccw u v y = α * ccw u v q1 + β * ccw u v q2 + γ * ccw u v x := by
          intro u v
          rw [← hy_eq]
          have h1 := congrArg Prod.fst (rfl : α • q1 + β • q2 + γ • x = α • q1 + β • q2 + γ • x)
          unfold ccw
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          have hu1 : α * q1.1 + β * q2.1 + γ * x.1 - u.1 =
              α * (q1.1 - u.1) + β * (q2.1 - u.1) + γ * (x.1 - u.1) := by
            calc α * q1.1 + β * q2.1 + γ * x.1 - u.1
                = α * q1.1 + β * q2.1 + γ * x.1 - (α + β + γ) * u.1 := by rw [hsum, one_mul]
              _ = α * (q1.1 - u.1) + β * (q2.1 - u.1) + γ * (x.1 - u.1) := by ring
          have hu2 : α * q1.2 + β * q2.2 + γ * x.2 - u.2 =
              α * (q1.2 - u.2) + β * (q2.2 - u.2) + γ * (x.2 - u.2) := by
            calc α * q1.2 + β * q2.2 + γ * x.2 - u.2
                = α * q1.2 + β * q2.2 + γ * x.2 - (α + β + γ) * u.2 := by rw [hsum, one_mul]
              _ = α * (q1.2 - u.2) + β * (q2.2 - u.2) + γ * (x.2 - u.2) := by ring
          rw [hu1, hu2]; ring
        have hy_q1a1 : (0 : ℝ) < ccw q1 a1 y := by
          rw [hccw_comb q1 a1, ccw_self_outer, mul_zero, zero_add]
          exact add_pos_of_nonneg_of_pos (mul_nonneg hβ (le_of_lt h_q1a1_q2)) (mul_pos hγ hx2)
        have hy_a2q2 : (0 : ℝ) < ccw a2 q2 y := by
          rw [hccw_comb a2 q2, ccw_self_right, mul_zero, add_zero]
          exact add_pos_of_nonneg_of_pos (mul_nonneg hα (le_of_lt h_a2q2_q1)) (mul_pos hγ hx3)
        have hyZ : y ∈ Z := Finset.mem_filter.mpr ⟨hyP, hy_q1q2, hy_q1a1, hy_a2q2⟩
        have hle := hxmin y hyZ
        linarith

/-- Linear-functional Cramer identity for `ccw u v ·`. -/
private lemma ccw_linear_cramer (u v p q s r : ℝ × ℝ) :
    ccw p q s * (ccw u v r - ccw u v q) =
      ccw p q r * (ccw u v s - ccw u v q) + ccw q s r * (ccw u v p - ccw u v q) := by
  unfold ccw; ring

/-- The set of polygon vertices strictly on the negative side of a line `u v` (when neither empty
    nor all of `V`) forms a single contiguous cyclic arc. -/
private lemma IsConvexPoly.neg_verts_contiguous {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    {u v : ℝ × ℝ} (huv : u ≠ v)
    (hneg : ∃ j : Fin V.length, ccw u v (V.get j) < (0 : ℝ))
    (hnonneg : ∃ j : Fin V.length, (0 : ℝ) ≤ ccw u v (V.get j)) :
    ∃ (j_start : Fin V.length) (len : ℕ), 1 ≤ len ∧ len < V.length ∧
      ∀ k : Fin V.length, ccw u v (V.get k) < (0 : ℝ) ↔ cdist j_start k < len := by
  let L : Fin V.length → ℝ := fun k => ccw u v (V.get k)
  -- Local min is global min, and equal global mins are adjacent
  have hloc_min : ∀ k : Fin V.length, L k ≤ L (cprev k) → L k ≤ L (cnext k) →
      ∀ r : Fin V.length, L k ≤ L r := by
    intro k hp hn r
    have hD : (0 : ℝ) < ccw (V.get (cprev k)) (V.get k) (V.get (cnext k)) :=
      hV.ccw_cprev_self_cnext k
    have hα : (0 : ℝ) ≤ ccw (V.get (cprev k)) (V.get k) (V.get r) := by
      have h := hV.mem_convPoly_vert r (cprev k); rwa [cnext_cprev] at h
    have hβ : (0 : ℝ) ≤ ccw (V.get k) (V.get (cnext k)) (V.get r) :=
      hV.mem_convPoly_vert r k
    have hid := ccw_linear_cramer u v (V.get (cprev k)) (V.get k) (V.get (cnext k)) (V.get r)
    change ccw _ _ _ * (L r - L k) = _ * (L (cnext k) - L k) + _ * (L (cprev k) - L k) at hid
    nlinarith
  have hnot3 : ∀ k : Fin V.length, ¬ (L (cprev k) = L k ∧ L k = L (cnext k)) := by
    rintro k ⟨h1, h2⟩
    -- L(cprev k) = L(k) = L(cnext k) means V[cprev k], V[k], V[cnext k] lie on a parallel to line u v
    have hcol : ccw (V.get (cprev k)) (V.get k) (V.get (cnext k)) = 0 := by
      -- Since u ≠ v, (v - u) × (V[k] - V[cprev k]) = 0 and (v - u) × (V[cnext k] - V[k]) = 0
      dsimp only [L, ccw] at h1 h2
      have heq1 : (v.1 - u.1) * ((V.get k).2 - (V.get (cprev k)).2) =
          (v.2 - u.2) * ((V.get k).1 - (V.get (cprev k)).1) := by linarith
      have heq2 : (v.1 - u.1) * ((V.get (cnext k)).2 - (V.get k).2) =
          (v.2 - u.2) * ((V.get (cnext k)).1 - (V.get k).1) := by linarith
      unfold ccw
      by_cases hx : v.1 - u.1 ≠ 0
      · have hprod : (v.1 - u.1) *
            (((V.get k).1 - (V.get (cprev k)).1) * ((V.get (cnext k)).2 - (V.get (cprev k)).2) -
             ((V.get k).2 - (V.get (cprev k)).2) * ((V.get (cnext k)).1 - (V.get (cprev k)).1)) = 0 := by
          linear_combination ((V.get k).1 - (V.get (cprev k)).1) * (heq1 + heq2) -
            ((V.get (cnext k)).1 - (V.get (cprev k)).1) * heq1
        exact (mul_eq_zero.mp hprod).resolve_left hx
      · push Not at hx
        have hy : v.2 - u.2 ≠ 0 := by intro hy0; apply huv; ext <;> linarith
        have hprod : (v.2 - u.2) *
            (((V.get k).1 - (V.get (cprev k)).1) * ((V.get (cnext k)).2 - (V.get (cprev k)).2) -
             ((V.get k).2 - (V.get (cprev k)).2) * ((V.get (cnext k)).1 - (V.get (cprev k)).1)) = 0 := by
          linear_combination ((V.get k).2 - (V.get (cprev k)).2) * (heq1 + heq2) -
            ((V.get (cnext k)).2 - (V.get (cprev k)).2) * heq1
        exact (mul_eq_zero.mp hprod).resolve_left hy
    exact ne_of_gt (hV.ccw_cprev_self_cnext k) hcol
  have hmin_adj : ∀ k r : Fin V.length, (∀ j, L k ≤ L j) → L r = L k →
      r = k ∨ r = cprev k ∨ r = cnext k := by
    intro k r hk hr
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2, h3⟩
    have hα : (0 : ℝ) < ccw (V.get (cprev k)) (V.get k) (V.get r) := by
      have h := hV.pos (cprev k) r h2 (by rwa [cnext_cprev]); rwa [cnext_cprev] at h
    have hβ : (0 : ℝ) < ccw (V.get k) (V.get (cnext k)) (V.get r) := hV.pos k r h1 h3
    have hid := ccw_linear_cramer u v (V.get (cprev k)) (V.get k) (V.get (cnext k)) (V.get r)
    change ccw _ _ _ * (L r - L k) = _ * (L (cnext k) - L k) + _ * (L (cprev k) - L k) at hid
    rw [hr, sub_self, mul_zero] at hid
    have hle1 : (0 : ℝ) ≤ L (cnext k) - L k := sub_nonneg.mpr (hk (cnext k))
    have hle2 : (0 : ℝ) ≤ L (cprev k) - L k := sub_nonneg.mpr (hk (cprev k))
    have hz1 : L (cnext k) = L k := by nlinarith
    have hz2 : L (cprev k) = L k := by nlinarith
    exact hnot3 k ⟨hz2, hz1.symm⟩
  -- Pick a boundary start j_start with L j_start < 0 and 0 ≤ L (cprev j_start)
  obtain ⟨j0, hj0⟩ := hneg
  obtain ⟨j1, hj1⟩ := hnonneg
  have hex_start : ∃ j_start : Fin V.length, L j_start < 0 ∧ (0 : ℝ) ≤ L (cprev j_start) := by
    let S := (Finset.range V.length).filter (fun t => L (cadd j1 t) < 0)
    have hSne : S.Nonempty := ⟨cdist j1 j0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (cdist_lt j1 j0), by rw [cadd_cdist]; exact hj0⟩⟩
    obtain ⟨t, htS, htmin⟩ := Finset.exists_min_image S id hSne
    rw [Finset.mem_filter, Finset.mem_range] at htS
    have ht_pos : 1 ≤ t := by
      by_contra h0; have ht0 : t = 0 := by omega
      rw [ht0, cadd_zero] at htS; linarith
    refine ⟨cadd j1 t, htS.2, ?_⟩
    have hprev : cprev (cadd j1 t) = cadd j1 (t - 1) := by
      have h : t = (t - 1) + 1 := by omega
      conv_lhs => rw [h]
      exact cprev_cadd_succ j1 (t - 1)
    rw [hprev]
    by_contra hlt; push Not at hlt
    have hmem : t - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩
    have := htmin (t - 1) hmem
    dsimp only [id] at this; omega
  obtain ⟨j_start, hjs_neg, hjs_prev⟩ := hex_start
  -- Let len be the smallest t ≥ 1 with 0 ≤ L (cadd j_start t)
  let T := (Finset.range V.length).filter (fun t => (0 : ℝ) ≤ L (cadd j_start t))
  have hTne : T.Nonempty := ⟨cdist j_start j1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (cdist_lt j_start j1), by rw [cadd_cdist]; exact hj1⟩⟩
  obtain ⟨len, hlenT, hlen_min⟩ := Finset.exists_min_image T id hTne
  rw [Finset.mem_filter, Finset.mem_range] at hlenT
  have hlen_pos : 1 ≤ len := by
    by_contra h0; have h0' : len = 0 := by omega
    rw [h0', cadd_zero] at hlenT; linarith
  refine ⟨j_start, len, hlen_pos, hlenT.1, ?_⟩
  intro k
  constructor
  · intro hk_neg
    by_contra hge
    push Not at hge
    -- Contradiction: two disconnected negative arcs, each has a local min (= global min)!
    let A1 := (Finset.range len).image (fun t => cadd j_start t)
    have hA1ne : A1.Nonempty := ⟨j_start, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), cadd_zero _⟩⟩
    obtain ⟨m1, hm1A1, hm1_min⟩ := Finset.exists_min_image A1 L hA1ne
    obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp hm1A1
    rw [Finset.mem_range] at ht1
    have hm1_neg : L (cadd j_start t1) < 0 := by
      have := hm1_min j_start (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), cadd_zero _⟩)
      linarith
    have hm1_glob : ∀ r, L (cadd j_start t1) ≤ L r := by
      apply hloc_min
      · by_cases ht10 : t1 = 0
        · subst ht10; rw [cadd_zero]; linarith
        · have hprev : cprev (cadd j_start t1) = cadd j_start (t1 - 1) := by
            have h : t1 = (t1 - 1) + 1 := by omega
            conv_lhs => rw [h]
            exact cprev_cadd_succ j_start (t1 - 1)
          rw [hprev]
          exact hm1_min _ (Finset.mem_image.mpr ⟨t1 - 1, Finset.mem_range.mpr (by omega), rfl⟩)
      · by_cases ht1last : t1 + 1 = len
        · rw [← cadd_succ, ht1last]; linarith
        · rw [← cadd_succ]
          exact hm1_min _ (Finset.mem_image.mpr ⟨t1 + 1, Finset.mem_range.mpr (by omega), rfl⟩)
    -- Second arc: all t with len < t < V.length - 1
    -- Note cdist j_start k ≥ len, ≠ len (since L (cadd j_start len) ≥ 0), ≠ V.length - 1 (since cprev j_start has L ≥ 0)
    have hprev_dist : cdist j_start (cprev j_start) = V.length - 1 :=
      cdist_self_cprev (by have := hV.len_ge; omega) j_start
    have hk_ne_len : cdist j_start k ≠ len := by
      intro heq; have := cadd_cdist j_start k; rw [heq] at this; rw [← this] at hk_neg; linarith
    have hk_ne_prev : cdist j_start k ≠ V.length - 1 := by
      intro heq; have := cadd_cdist j_start k; rw [heq, ← hprev_dist, cadd_cdist] at this
      rw [← this] at hk_neg; linarith
    let A2 := ((Finset.range V.length).filter (fun t => len < t ∧ t < V.length - 1)).image (fun t => cadd j_start t)
    have hA2ne : A2.Nonempty := ⟨k, Finset.mem_image.mpr ⟨cdist j_start k,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (cdist_lt j_start k), by have := cdist_lt j_start k; omega⟩,
      cadd_cdist j_start k⟩⟩
    obtain ⟨m2, hm2A2, hm2_min⟩ := Finset.exists_min_image A2 L hA2ne
    obtain ⟨t2, ht2, rfl⟩ := Finset.mem_image.mp hm2A2
    rw [Finset.mem_filter, Finset.mem_range] at ht2
    have hm2_neg : L (cadd j_start t2) < 0 := by
      have := hm2_min k (Finset.mem_image.mpr ⟨cdist j_start k,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (cdist_lt j_start k), by have := cdist_lt j_start k; omega⟩,
        cadd_cdist j_start k⟩)
      linarith
    have hm2_glob : ∀ r, L (cadd j_start t2) ≤ L r := by
      apply hloc_min
      · by_cases hleft : t2 = len + 1
        · have hprev : cprev (cadd j_start t2) = cadd j_start len := by
            rw [hleft, cprev_cadd_succ]
          rw [hprev]; linarith
        · have hprev : cprev (cadd j_start t2) = cadd j_start (t2 - 1) := by
            have h : t2 = (t2 - 1) + 1 := by omega
            conv_lhs => rw [h]
            exact cprev_cadd_succ j_start (t2 - 1)
          rw [hprev]
          exact hm2_min _ (Finset.mem_image.mpr ⟨t2 - 1,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, rfl⟩)
      · by_cases hright : t2 + 1 = V.length - 1
        · rw [← cadd_succ, hright, ← hprev_dist, cadd_cdist]; linarith
        · rw [← cadd_succ]
          exact hm2_min _ (Finset.mem_image.mpr ⟨t2 + 1,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, rfl⟩)
    have heq_min : L (cadd j_start t2) = L (cadd j_start t1) :=
      le_antisymm (hm2_glob _) (hm1_glob _)
    rcases hmin_adj (cadd j_start t1) (cadd j_start t2) hm1_glob heq_min with h1 | h2 | h3
    · have := cadd_inj_of_lt j_start (by omega) (by omega) h1; omega
    · -- cadd j_start t2 = cprev (cadd j_start t1)
      have hcn := congrArg cnext h2
      rw [cnext_cprev, ← cadd_succ] at hcn
      have := cadd_inj_of_lt j_start (by omega) (by omega) hcn; omega
    · -- cadd j_start t2 = cnext (cadd j_start t1)
      rw [← cadd_succ] at h3
      have := cadd_inj_of_lt j_start (by omega) (by omega) h3; omega
  · intro hlt
    by_contra hge
    push Not at hge
    have hmem : cdist j_start k ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (cdist_lt j_start k), by rwa [cadd_cdist]⟩
    have := hlen_min (cdist j_start k) hmem
    dsimp only [id] at this; omega

/-- Given distinct `u, v ∈ P`, find `v' ∈ P` on `(u, v]` closest to `u`, so open segment `(u, v')`
    contains no points of `P` and `ccw u v' x = t * ccw u v x` with `0 < t ≤ 1`. -/
private lemma exists_closest_on_halfopen_right {P : Finset (ℝ × ℝ)} {u v : ℝ × ℝ}
    (hv : v ∈ P) (huv : u ≠ v) :
    ∃ v' ∈ P, ccw u v v' = 0 ∧ (0 : ℝ) < lineParam u v v' ∧ lineParam u v v' ≤ 1 ∧
      ∀ w ∈ P, ccw u v w = 0 → (0 : ℝ) < lineParam u v w → lineParam u v v' ≤ lineParam u v w := by
  let S := P.filter (fun w => ccw u v w = 0 ∧ (0 : ℝ) < lineParam u v w ∧ lineParam u v w ≤ 1)
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, ccw_self_right u v, by rw [lineParam_right huv]; norm_num, by rw [lineParam_right huv]⟩
  obtain ⟨v', hv'S, hv'min⟩ := Finset.exists_min_image S (lineParam u v) ⟨v, hvS⟩
  rw [Finset.mem_filter] at hv'S
  refine ⟨v', hv'S.1, hv'S.2.1, hv'S.2.2.1, hv'S.2.2.2, ?_⟩
  intro w hwP hw0 hwpos
  by_cases hwle : lineParam u v w ≤ 1
  · exact hv'min w (Finset.mem_filter.mpr ⟨hwP, hw0, hwpos, hwle⟩)
  · linarith

/-- Given `V_A` (`4 ≤ V_A.length`), `u, v ∈ P ∩ intPoly V_A` supporting `P ∩ intPoly V_A` with
    empty open segment `(u, v)`, and a corner `j` with `p1` on `[w_{j-1}, w_j)` and `q1` on
    `(w_j, w_{j+1}]` all strictly on the negative side of `u → v`, construct an empty pentagon. -/
private lemma empty_pentagon_of_corner_pair {P : Finset (ℝ × ℝ)} {V_A : List (ℝ × ℝ)}
    (hVA : IsConvexPoly V_A) (hVA4 : 4 ≤ V_A.length) (hVA_sub : ∀ w ∈ V_A, w ∈ P)
    {u v : ℝ × ℝ} (huP : u ∈ P) (hvP : v ∈ P) (huv : u ≠ v)
    (hu_int : u ∈ intPoly V_A) (hv_int : v ∈ intPoly V_A)
    (hsupp : ∀ b ∈ P, b ∈ intPoly V_A → (0 : ℝ) ≤ ccw u v b)
    (hseg : ∀ w ∈ P, ccw u v w = 0 → lineParam u v w ≤ (0 : ℝ) ∨ (1 : ℝ) ≤ lineParam u v w)
    (j : Fin V_A.length) (hj_neg : ccw u v (V_A.get j) < (0 : ℝ))
    {p0 q0 : ℝ × ℝ} (hp0P : p0 ∈ P) (hq0P : q0 ∈ P)
    (hp0_line : ccw (V_A.get (cprev j)) (V_A.get j) p0 = 0)
    (hp0_lo : (0 : ℝ) ≤ lineParam (V_A.get (cprev j)) (V_A.get j) p0)
    (hp0_hi : lineParam (V_A.get (cprev j)) (V_A.get j) p0 < 1)
    (hp0_neg : ccw u v p0 < (0 : ℝ))
    (hq0_line : ccw (V_A.get j) (V_A.get (cnext j)) q0 = 0)
    (hq0_lo : (0 : ℝ) < lineParam (V_A.get j) (V_A.get (cnext j)) q0)
    (hq0_hi : lineParam (V_A.get j) (V_A.get (cnext j)) q0 ≤ 1)
    (hq0_neg : ccw u v q0 < (0 : ℝ)) :
    HasEmptyPentagon P := by
  set wp := V_A.get (cprev j)
  set wj := V_A.get j
  set wn := V_A.get (cnext j)
  have hne_p : wp ≠ wj := by
    have := hVA.edge_ne (cprev j); rwa [cnext_cprev] at this
  have hne_n : wj ≠ wn := hVA.edge_ne j
  -- Pick p1 closest to wj on [wp, wj) with ccw u v < 0
  let Sp := P.filter (fun p => ccw wp wj p = 0 ∧ (0 : ℝ) ≤ lineParam wp wj p ∧
    lineParam wp wj p < 1 ∧ ccw u v p < (0 : ℝ))
  have hp0Sp : p0 ∈ Sp := Finset.mem_filter.mpr ⟨hp0P, hp0_line, hp0_lo, hp0_hi, hp0_neg⟩
  obtain ⟨p1, hp1Sp, hp1max⟩ := Finset.exists_max_image Sp (lineParam wp wj) ⟨p0, hp0Sp⟩
  rw [Finset.mem_filter] at hp1Sp
  obtain ⟨hp1P, hp1_line, hp1_lo, hp1_hi, hp1_neg⟩ := hp1Sp
  -- Pick q1 closest to wj on (wj, wn] with ccw u v < 0
  let Sq := P.filter (fun q => ccw wj wn q = 0 ∧ (0 : ℝ) < lineParam wj wn q ∧
    lineParam wj wn q ≤ 1 ∧ ccw u v q < (0 : ℝ))
  have hq0Sq : q0 ∈ Sq := Finset.mem_filter.mpr ⟨hq0P, hq0_line, hq0_lo, hq0_hi, hq0_neg⟩
  obtain ⟨q1, hq1Sq, hq1min⟩ := Finset.exists_min_image Sq (lineParam wj wn) ⟨q0, hq0Sq⟩
  rw [Finset.mem_filter] at hq1Sq
  obtain ⟨hq1P, hq1_line, hq1_lo, hq1_hi, hq1_neg⟩ := hq1Sq
  -- Helper scaling formulas for p1→wj and wj→q1
  set tp := lineParam wp wj p1
  set sq := lineParam wj wn q1
  have hccw_p1wj : ∀ x, ccw p1 wj x = (1 - tp) * ccw wp wj x := by
    intro x
    have := ccw_eq_lineParam_diff hne_p hp1_line (ccw_self_right wp wj) x
    rwa [lineParam_right hne_p] at this
  have hccw_wjq1 : ∀ x, ccw wj q1 x = sq * ccw wj wn x := by
    intro x
    have := ccw_eq_lineParam_diff hne_n (ccw_self_outer wj wn) hq1_line x
    rwa [lineParam_left, sub_zero] at this
  have hD : (0 : ℝ) < ccw wp wj wn := hVA.ccw_cprev_self_cnext j
  have hp1_aff : p1 = (1 - tp) • wp + tp • wj := eq_affine_of_ccw_zero hne_p hp1_line
  have hq1_aff : q1 = (1 - sq) • wj + sq • wn := eq_affine_of_ccw_zero hne_n hq1_line
  have htri_pos : (0 : ℝ) < ccw wj q1 p1 := by
    rw [hccw_wjq1, hp1_aff, ccw_affine_combo wj wn wp wj (1 - tp) tp (by ring),
        ccw_self_outer, mul_zero, add_zero]
    have : ccw wj wn wp = ccw wp wj wn := (ccw_cycle wp wj wn).symm
    rw [this]
    exact mul_pos hq1_lo (mul_pos (by linarith) hD)
  -- Key 3-line fact: u and v are strictly on the positive side of p1 → q1
  have hu_p1q1 : (0 : ℝ) < ccw p1 q1 u := by
    by_contra hle; push Not at hle
    have hq1p1 : (0 : ℝ) ≤ ccw q1 p1 u := by rw [ccw_swap_first]; linarith
    have hwjq1 : (0 : ℝ) < ccw wj q1 u := by
      rw [hccw_wjq1]; exact mul_pos hq1_lo (hu_int j)
    have hp1wj : (0 : ℝ) < ccw p1 wj u := by
      rw [hccw_p1wj]
      have hu_p : (0 : ℝ) < ccw wp wj u := by have h := hu_int (cprev j); rwa [cnext_cprev] at h
      exact mul_pos (by linarith) hu_p
    have hu_mem := mem_convexHull_triangle_of_ccw htri_pos (le_of_lt hwjq1) hq1p1 (le_of_lt hp1wj)
    have hsub : ({wj, q1, p1} : Set (ℝ × ℝ)) ⊆ {x | ccw u v x < (0 : ℝ)} := by
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hneg_u : ccw u v u < (0 : ℝ) := convexHull_min hsub (convex_ccw_neg u v) hu_mem
    rw [ccw_self_outer] at hneg_u; exact lt_irrefl _ hneg_u
  have hv_p1q1 : (0 : ℝ) < ccw p1 q1 v := by
    by_contra hle; push Not at hle
    have hq1p1 : (0 : ℝ) ≤ ccw q1 p1 v := by rw [ccw_swap_first]; linarith
    have hwjq1 : (0 : ℝ) < ccw wj q1 v := by
      rw [hccw_wjq1]; exact mul_pos hq1_lo (hv_int j)
    have hp1wj : (0 : ℝ) < ccw p1 wj v := by
      rw [hccw_p1wj]
      have hv_p : (0 : ℝ) < ccw wp wj v := by have h := hv_int (cprev j); rwa [cnext_cprev] at h
      exact mul_pos (by linarith) hv_p
    have hv_mem := mem_convexHull_triangle_of_ccw htri_pos (le_of_lt hwjq1) hq1p1 (le_of_lt hp1wj)
    have hsub : ({wj, q1, p1} : Set (ℝ × ℝ)) ⊆ {x | ccw u v x < (0 : ℝ)} := by
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hneg_v : ccw u v v < (0 : ℝ) := convexHull_min hsub (convex_ccw_neg u v) hv_mem
    rw [ccw_self_right] at hneg_v; exact lt_irrefl _ hneg_v
  -- Construct V5 = [v, u, p1, wj, q1]
  let V5 : List (ℝ × ℝ) := [v, u, p1, wj, q1]
  have hu_p : (0 : ℝ) < ccw wp wj u := by have h := hu_int (cprev j); rwa [cnext_cprev] at h
  have hv_p : (0 : ℝ) < ccw wp wj v := by have h := hv_int (cprev j); rwa [cnext_cprev] at h
  have hV5 : IsConvexPoly V5 := by
    refine ⟨by simp [V5], ?_⟩
    intro i k h1 h2
    fin_cases i <;> fin_cases k <;> simp [cnext, V5] at h1 h2 ⊢
    · rw [ccw_swap_first]; linarith
    · rw [ccw_swap_first]; linarith
    · rw [ccw_swap_first]; linarith
    · rw [ccw_swap]; linarith
    · rw [ccw_cycle, hccw_p1wj]; exact mul_pos (by linarith) hu_p
    · rw [ccw_cycle]; exact hu_p1q1
    · rw [hccw_p1wj]; exact mul_pos (by linarith) hv_p
    · rw [hccw_p1wj]; exact mul_pos (by linarith) hu_p
    · rw [ccw_cycle]; exact htri_pos
    · rw [hccw_wjq1]; exact mul_pos hq1_lo (hv_int j)
    · rw [hccw_wjq1]; exact mul_pos hq1_lo (hu_int j)
    · exact htri_pos
    · rw [ccw_cycle, ccw_swap_first]; linarith
    · rw [ccw_cycle, ccw_cycle]; exact hv_p1q1
    · rw [ccw_cycle, ccw_cycle, hccw_wjq1]; exact mul_pos hq1_lo (hv_int j)
  have hwjP : wj ∈ P := hVA_sub wj (List.get_mem _ _)
  refine hasEmptyPentagon_of_isConvexPoly hV5 rfl ?_ ?_
  · intro x hx
    simp only [V5, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro y hyP hyConv
    -- First show y ∈ convPoly V_A
    have hp1_conv : p1 ∈ convPoly V_A := by
      rw [hp1_aff]
      exact convex_convPoly V_A (hVA.mem_convPoly_vert (cprev j)) (hVA.mem_convPoly_vert j)
        (by linarith) hp1_lo (by ring)
    have hq1_conv : q1 ∈ convPoly V_A := by
      rw [hq1_aff]
      exact convex_convPoly V_A (hVA.mem_convPoly_vert j) (hVA.mem_convPoly_vert (cnext j))
        (by linarith) (le_of_lt hq1_lo) (by ring)
    have hy_convVA : y ∈ convPoly V_A := by
      rw [hV5.convPoly_eq_convexHull] at hyConv
      refine convexHull_min ?_ (convex_convPoly V_A) hyConv
      intro x hx
      simp only [Finset.mem_coe, List.mem_toFinset, V5, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact IsConvexPoly.intPoly_subset_convPoly hv_int
      · exact IsConvexPoly.intPoly_subset_convPoly hu_int
      · exact hp1_conv
      · exact hVA.mem_convPoly_vert j
      · exact hq1_conv
    have hy_vu : (0 : ℝ) ≤ ccw v u y := hyConv ⟨0, by simp [V5]⟩
    have hy_uv_le : ccw u v y ≤ (0 : ℝ) := by rw [ccw_swap_first] at hy_vu; linarith
    by_cases hy0 : ccw u v y = 0
    · -- y lies on closed segment [v, u], so on [u, v]
      have hvu0 : ccw v u y = 0 := by rw [ccw_swap_first, hy0, neg_zero]
      have hb := hV5.lineParam_edge_bounds ⟨0, by simp [V5]⟩ hyConv (by simpa [V5, cnext] using hvu0)
      have hlp_vu : lineParam v u y = 1 - lineParam u v y := by
        have h := lineParam_rescale huv (ccw_self_right u v) (ccw_self_outer u v) hy0 huv.symm
        rw [lineParam_right huv, lineParam_left] at h
        have : (lineParam u v y - 1) / (0 - 1) = 1 - lineParam u v y := by ring
        rwa [this] at h
      simp [V5, cnext] at hb
      rw [hlp_vu] at hb
      rcases hseg y hyP hy0 with hle0 | hge1
      · have ht0 : lineParam u v y = 0 := by linarith
        have : y = u := by rw [eq_affine_of_ccw_zero huv hy0, ht0]; simp
        subst this; simp [V5]
      · have ht1 : lineParam u v y = 1 := by linarith
        have : y = v := by rw [eq_affine_of_ccw_zero huv hy0, ht1]; simp
        subst this; simp [V5]
    · have hy_neg : ccw u v y < (0 : ℝ) := lt_of_le_of_ne hy_uv_le hy0
      have hy_not_int : y ∉ intPoly V_A := fun hint => absurd (hsupp y hyP hint) (not_le.mpr hy_neg)
      have hy_bdry : y ∈ bdryPoly V_A :=
        (IsConvexPoly.mem_convPoly_iff.mp hy_convVA).resolve_left hy_not_int
      obtain ⟨_, r, hr0⟩ := hy_bdry
      by_cases hr1 : r = cprev j
      · -- y lies on edge [wp, wj]
        subst hr1
        rw [cnext_cprev] at hr0
        have hp1wj_y : ccw p1 wj y = 0 := by rw [hccw_p1wj, hr0, mul_zero]
        have hb := hV5.lineParam_edge_bounds ⟨2, by simp [V5]⟩ hyConv (by simpa [V5, cnext] using hp1wj_y)
        simp [V5, cnext] at hb
        have hlp := lineParam_rescale hne_p hp1_line (ccw_self_right wp wj) hr0
          (fun h => by dsimp only [tp] at hp1_hi; rw [h, lineParam_right hne_p] at hp1_hi; exact lt_irrefl _ hp1_hi)
        rw [lineParam_right hne_p] at hlp
        rw [hlp] at hb
        have hden : (0 : ℝ) < 1 - tp := by linarith
        have hty_ge : tp ≤ lineParam wp wj y := by
          have := hb.1; rw [le_div_iff₀ hden] at this; linarith
        have hty_le : lineParam wp wj y ≤ 1 := by
          have := hb.2; rw [div_le_iff₀ hden] at this; linarith
        by_cases hty1 : lineParam wp wj y = 1
        · have : y = wj := by rw [eq_affine_of_ccw_zero hne_p hr0, hty1]; simp
          subst this; simp [V5]
        · have hty_lt1 : lineParam wp wj y < 1 := lt_of_le_of_ne hty_le hty1
          have hySp : y ∈ Sp := Finset.mem_filter.mpr ⟨hyP, hr0, by linarith, hty_lt1, hy_neg⟩
          have hle := hp1max y hySp
          have hteq : lineParam wp wj y = tp := le_antisymm hle hty_ge
          have : y = p1 := lineParam_inj_on_line hne_p hr0 hp1_line hteq
          subst this; simp [V5]
      · by_cases hr2 : r = j
        · -- y lies on edge [wj, wn]
          subst hr2
          have hwjq1_y : ccw wj q1 y = 0 := by rw [hccw_wjq1, hr0, mul_zero]
          have hb := hV5.lineParam_edge_bounds ⟨3, by simp [V5]⟩ hyConv (by simpa [V5, cnext] using hwjq1_y)
          simp [V5, cnext] at hb
          have hlp := lineParam_rescale hne_n (ccw_self_outer wj wn) hq1_line hr0
            (fun h => by dsimp only [sq] at hq1_lo; rw [← h, lineParam_left] at hq1_lo; exact lt_irrefl _ hq1_lo)
          rw [lineParam_left, sub_zero, sub_zero] at hlp
          rw [hlp] at hb
          have hty_ge : (0 : ℝ) ≤ lineParam wj wn y := by
            have := hb.1; rw [le_div_iff₀ hq1_lo] at this; linarith
          have hty_le : lineParam wj wn y ≤ sq := by
            have := hb.2; rw [div_le_iff₀ hq1_lo] at this; linarith
          by_cases hty0 : lineParam wj wn y = 0
          · have : y = wj := by rw [eq_affine_of_ccw_zero hne_n hr0, hty0]; simp
            subst this; simp [V5]
          · have hty_pos : (0 : ℝ) < lineParam wj wn y := lt_of_le_of_ne hty_ge (Ne.symm hty0)
            have hySq : y ∈ Sq := Finset.mem_filter.mpr ⟨hyP, hr0, hty_pos, by linarith, hy_neg⟩
            have hge := hq1min y hySq
            have hteq : lineParam wj wn y = sq := le_antisymm hty_le hge
            have : y = q1 := lineParam_inj_on_line hne_n hr0 hq1_line hteq
            subst this; simp [V5]
        · -- r ≠ cprev j and r ≠ j: at most one vertex of V5 lies on edge r!
          have hwj_pos : (0 : ℝ) < ccw (V_A.get r) (V_A.get (cnext r)) wj := by
            have hne_c : j ≠ cnext r := fun h => hr1 (by rw [h, cprev_cnext])
            exact hVA.pos r j (Ne.symm hr2) hne_c
          have hp1_nonneg : (0 : ℝ) ≤ ccw (V_A.get r) (V_A.get (cnext r)) p1 := hp1_conv r
          have hq1_nonneg : (0 : ℝ) ≤ ccw (V_A.get r) (V_A.get (cnext r)) q1 := hq1_conv r
          have hp1_zero_imp : ccw (V_A.get r) (V_A.get (cnext r)) p1 = 0 →
              ccw (V_A.get r) (V_A.get (cnext r)) q1 > 0 := by
            intro hp1z
            rw [hp1_aff, ccw_affine_combo _ _ wp wj (1 - tp) tp (by ring)] at hp1z
            have hwp_nn : (0 : ℝ) ≤ ccw (V_A.get r) (V_A.get (cnext r)) wp :=
              hVA.mem_convPoly_vert (cprev j) r
            have hwp_z : ccw (V_A.get r) (V_A.get (cnext r)) wp = 0 := by nlinarith
            have hr_eq : cprev j = r ∨ cprev j = cnext r := by
              by_contra h; push Not at h
              exact ne_of_gt (hVA.pos r (cprev j) h.1 h.2) hwp_z
            have hr_ccprev : r = cprev (cprev j) := by
              rcases hr_eq with h | h
              · exact absurd h.symm hr1
              · have h' := congrArg cprev h; rw [cprev_cnext] at h'; exact h'.symm
            -- Since 4 ≤ V_A.length, cnext j ∉ {r, cnext r}
            have hwn_pos : (0 : ℝ) < ccw (V_A.get r) (V_A.get (cnext r)) wn := by
              have hne1 : cnext j ≠ r := by
                rw [hr_ccprev]
                intro h
                have h1 := congrArg (cdist (cprev (cprev j))) h
                have h3 : cadd (cprev (cprev j)) 3 = cnext j := by
                  rw [show (3 : ℕ) = 2 + 1 from rfl, cadd_succ, show (2 : ℕ) = 1 + 1 from rfl,
                      cadd_succ, cadd_one, cnext_cprev, cnext_cprev]
                rw [← h3, cdist_cadd_of_lt _ (by omega)] at h1
                rw [(cdist_eq_zero_iff _ _).mpr rfl] at h1
                omega
              have hne2 : cnext j ≠ cnext r := by
                rw [hr_ccprev, cnext_cprev]
                exact cnext_ne_cprev hVA.len_ge j
              exact hVA.pos r (cnext j) hne1 hne2
            rw [hq1_aff, ccw_affine_combo _ _ wj wn (1 - sq) sq (by ring)]
            exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (le_of_lt hwj_pos)) (mul_pos hq1_lo hwn_pos)
          by_cases hp1z : ccw (V_A.get r) (V_A.get (cnext r)) p1 = 0
          · have hq1p := hp1_zero_imp hp1z
            have heq := eq_of_ccw_zero_unique_vert hV5 (by simp [V5]) hyConv hr0 hp1z (by
              intro x hx hxne
              simp only [V5, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl
              · exact hv_int r
              · exact hu_int r
              · exact absurd rfl hxne
              · exact hwj_pos
              · exact hq1p)
            subst heq; simp [V5]
          · have hp1p : (0 : ℝ) < ccw (V_A.get r) (V_A.get (cnext r)) p1 :=
              lt_of_le_of_ne hp1_nonneg (Ne.symm hp1z)
            by_cases hq1z : ccw (V_A.get r) (V_A.get (cnext r)) q1 = 0
            · have heq := eq_of_ccw_zero_unique_vert hV5 (by simp [V5]) hyConv hr0 hq1z (by
                intro x hx hxne
                simp only [V5, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl
                · exact hv_int r
                · exact hu_int r
                · exact hp1p
                · exact hwj_pos
                · exact absurd rfl hxne)
              subst heq; simp [V5]
            · exfalso
              have hq1p : (0 : ℝ) < ccw (V_A.get r) (V_A.get (cnext r)) q1 :=
                lt_of_le_of_ne hq1_nonneg (Ne.symm hq1z)
              rw [hV5.convPoly_eq_convexHull] at hyConv
              have hsub : (V5.toFinset : Set (ℝ × ℝ)) ⊆
                  {x | (0 : ℝ) < ccw (V_A.get r) (V_A.get (cnext r)) x} := by
                intro x hx
                simp only [Finset.mem_coe, List.mem_toFinset, V5, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl
                · exact hv_int r
                · exact hu_int r
                · exact hp1p
                · exact hwj_pos
                · exact hq1p
              have hpos : (0 : ℝ) < ccw (V_A.get r) (V_A.get (cnext r)) y :=
                convexHull_min hsub (convex_ccw_pos _ _) hyConv
              linarith

/-- Super-Lemma: if `P` has no empty pentagon, `V_A` has at least 4 vertices in `P`, and `u, v ∈ P ∩ intPoly V_A`
    support `P ∩ intPoly V_A`, then all points of `P ∩ bdryPoly V_A` strictly on the negative side of `u → v`
    lie on a single edge of `V_A`. -/
private lemma outer_cap_collinear {P : Finset (ℝ × ℝ)} (hno5 : ¬ HasEmptyPentagon P)
    {V_A : List (ℝ × ℝ)} (hVA : IsConvexPoly V_A) (hVA4 : 4 ≤ V_A.length)
    (hVA_sub : ∀ w ∈ V_A, w ∈ P)
    {u v : ℝ × ℝ} (huP : u ∈ P) (hvP : v ∈ P) (huv : u ≠ v)
    (hu_int : u ∈ intPoly V_A) (hv_int : v ∈ intPoly V_A)
    (hsupp : ∀ b ∈ P, b ∈ intPoly V_A → (0 : ℝ) ≤ ccw u v b) :
    ∃ j : Fin V_A.length, ∀ a ∈ P, a ∈ bdryPoly V_A → ccw u v a < (0 : ℝ) →
      ccw (V_A.get j) (V_A.get (cnext j)) a = 0 := by
  -- Replace v with closest point v' ∈ P on (u, v]
  obtain ⟨v', hv'P, hv'0, ht_pos, ht_le, hv'min⟩ := exists_closest_on_halfopen_right hvP huv
  set t0 := lineParam u v v'
  have huv' : u ≠ v' := fun h => by dsimp only [t0] at ht_pos; rw [← h, lineParam_left] at ht_pos; exact lt_irrefl _ ht_pos
  have hv'_int : v' ∈ intPoly V_A := by
    rw [eq_affine_of_ccw_zero huv hv'0]
    exact convex_intPoly V_A hu_int hv_int (by linarith) (le_of_lt ht_pos) (by ring)
  have hccw_scale : ∀ x, ccw u v' x = t0 * ccw u v x := by
    intro x
    have := ccw_eq_lineParam_diff huv (ccw_self_outer u v) hv'0 x
    rwa [lineParam_left, sub_zero] at this
  have hsupp' : ∀ b ∈ P, b ∈ intPoly V_A → (0 : ℝ) ≤ ccw u v' b := by
    intro b hb hint; rw [hccw_scale]; exact mul_nonneg (le_of_lt ht_pos) (hsupp b hb hint)
  have hseg' : ∀ w ∈ P, ccw u v' w = 0 → lineParam u v' w ≤ (0 : ℝ) ∨ (1 : ℝ) ≤ lineParam u v' w := by
    intro w hwP hw0
    have hw_uv : ccw u v w = 0 := by
      rw [hccw_scale] at hw0; exact (mul_eq_zero.mp hw0).resolve_left (ne_of_gt ht_pos)
    have hlp := lineParam_rescale huv (ccw_self_outer u v) hv'0 hw_uv huv'
    rw [lineParam_left, sub_zero, sub_zero] at hlp
    rw [hlp]
    by_cases hpos : (0 : ℝ) < lineParam u v w
    · right; rw [le_div_iff₀ ht_pos]; linarith [hv'min w hwP hw_uv hpos]
    · left; rw [div_le_iff₀ ht_pos]; linarith
  -- Work with u, v' (same signs of ccw!)
  suffices h : ∃ j : Fin V_A.length, ∀ a ∈ P, a ∈ bdryPoly V_A → ccw u v' a < (0 : ℝ) →
      ccw (V_A.get j) (V_A.get (cnext j)) a = 0 by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, fun a ha hbd hneg => hj a ha hbd (by rw [hccw_scale]; exact mul_neg_of_pos_of_neg ht_pos hneg)⟩
  -- Check if any vertex of V_A has ccw u v' < 0
  by_cases hneg_v : ∃ j : Fin V_A.length, ccw u v' (V_A.get j) < (0 : ℝ)
  · -- Also some vertex has 0 ≤ ccw u v' (since u ∈ convPoly V_A has ccw u v' u = 0)
    have hnonneg_v : ∃ j : Fin V_A.length, (0 : ℝ) ≤ ccw u v' (V_A.get j) := by
      by_contra hall; push Not at hall
      have hu_conv : u ∈ convPoly V_A := IsConvexPoly.intPoly_subset_convPoly hu_int
      rw [hVA.convPoly_eq_convexHull] at hu_conv
      have hsub : (V_A.toFinset : Set (ℝ × ℝ)) ⊆ {x | ccw u v' x < (0 : ℝ)} := by
        intro x hx
        simp only [Finset.mem_coe, List.mem_toFinset] at hx
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
        exact hall j
      have hneg : ccw u v' u < (0 : ℝ) := convexHull_min hsub (convex_ccw_neg u v') hu_conv
      rw [ccw_self_outer] at hneg; exact lt_irrefl _ hneg
    obtain ⟨j_start, len, hlen1, hlen_lt, hcont⟩ :=
      hVA.neg_verts_contiguous huv' hneg_v hnonneg_v
    -- Helper: any point a ∈ bdryPoly V_A with ccw u v' a < 0 lies on an edge with at least one negative endpoint
    have hedge_neg : ∀ a, a ∈ bdryPoly V_A → ccw u v' a < (0 : ℝ) →
        ∃ r : Fin V_A.length, ccw (V_A.get r) (V_A.get (cnext r)) a = 0 ∧
          (cdist j_start r < len ∨ cdist j_start (cnext r) < len) := by
      intro a ha hneg
      obtain ⟨haconv, r, hr0⟩ := ha
      refine ⟨r, hr0, ?_⟩
      by_contra hboth; push Not at hboth
      have h1 : (0 : ℝ) ≤ ccw u v' (V_A.get r) := not_lt.mp (mt (hcont r).mp (not_lt.mpr hboth.1))
      have h2 : (0 : ℝ) ≤ ccw u v' (V_A.get (cnext r)) :=
        not_lt.mp (mt (hcont (cnext r)).mp (not_lt.mpr hboth.2))
      have hb := hVA.lineParam_edge_bounds r haconv hr0
      rw [eq_affine_of_ccw_zero (hVA.edge_ne r) hr0,
          ccw_affine_combo u v' _ _ _ _ (by ring)] at hneg
      nlinarith
    by_cases hlen3 : 3 ≤ len
    · -- Corner j = cnext j_start has BOTH neighbors negative!
      exfalso
      let j := cnext j_start
      have hj_dist : cdist j_start j = 1 := by
        simpa only [j, ← cadd_one] using cdist_cadd_of_lt j_start (by omega : 1 < V_A.length)
      have hjn_dist : cdist j_start (cnext j) = 2 := by
        have : cnext j = cadd j_start 2 := by rw [show (2 : ℕ) = 1 + 1 from rfl, cadd_succ, cadd_one]
        rw [this]; exact cdist_cadd_of_lt j_start (by omega)
      have hj_neg : ccw u v' (V_A.get j) < 0 := (hcont j).mpr (by omega)
      have hp_neg : ccw u v' (V_A.get (cprev j)) < 0 := by
        rw [cprev_cnext]; exact (hcont j_start).mpr (by rw [(cdist_eq_zero_iff _ _).mpr rfl]; omega)
      have hn_neg : ccw u v' (V_A.get (cnext j)) < 0 := (hcont (cnext j)).mpr (by omega)
      exact hno5 (empty_pentagon_of_corner_pair hVA hVA4 hVA_sub huP hv'P huv' hu_int hv'_int hsupp' hseg'
        j hj_neg (hVA_sub _ (List.get_mem _ _)) (hVA_sub _ (List.get_mem _ _))
        (ccw_self_outer _ _) (by rw [lineParam_left]) (by rw [lineParam_left]; norm_num) hp_neg
        (ccw_self_right _ _) (by rw [lineParam_right (hVA.edge_ne j)]; norm_num)
        (by rw [lineParam_right (hVA.edge_ne j)]) hn_neg)
    · by_cases hlen2 : len = 2
      · -- Negative vertices are {j_start, cnext j_start}; show all S lies on edge j_start!
        refine ⟨j_start, fun a haP habd haneg => ?_⟩
        obtain ⟨r, hr0, hr_or⟩ := hedge_neg a habd haneg
        have hr_cases : r = cprev j_start ∨ r = j_start ∨ r = cnext j_start := by
          rcases hr_or with h1 | h2
          · have : cdist j_start r = 0 ∨ cdist j_start r = 1 := by omega
            rcases this with h0 | h1'
            · exact Or.inr (Or.inl ((cdist_eq_zero_iff _ _).mp h0))
            · have : r = cnext j_start := by rw [← cadd_cdist j_start r, h1', cadd_one]
              exact Or.inr (Or.inr this)
          · have : cdist j_start (cnext r) = 0 ∨ cdist j_start (cnext r) = 1 := by omega
            rcases this with h0 | h1'
            · have : cnext r = j_start := (cdist_eq_zero_iff _ _).mp h0
              exact Or.inl (by rw [← this, cprev_cnext])
            · have : cnext r = cnext j_start := by rw [← cadd_cdist j_start (cnext r), h1', cadd_one]
              exact Or.inr (Or.inl (by have := congrArg cprev this; rwa [cprev_cnext, cprev_cnext] at this))
        rcases hr_cases with rfl | rfl | rfl
        · -- a on edge cprev j_start: must equal V_A[j_start], else empty pentagon at j_start!
          rw [cnext_cprev] at hr0
          have hb := hVA.lineParam_edge_bounds (cprev j_start) habd.1 (by rwa [cnext_cprev])
          rw [cnext_cprev] at hb
          by_cases ha_eq : a = V_A.get j_start
          · rw [ha_eq, ccw_self_outer]
          · exfalso
            have hlt1 : lineParam (V_A.get (cprev j_start)) (V_A.get j_start) a < 1 := by
              refine lt_of_le_of_ne hb.2 (fun h1 => ha_eq ?_)
              have hne : V_A.get (cprev j_start) ≠ V_A.get j_start := by
                have := hVA.edge_ne (cprev j_start); rwa [cnext_cprev] at this
              rw [eq_affine_of_ccw_zero hne hr0, h1]; simp
            have hj_neg : ccw u v' (V_A.get j_start) < 0 :=
              (hcont j_start).mpr (by rw [(cdist_eq_zero_iff _ _).mpr rfl]; omega)
            have hjn_neg : ccw u v' (V_A.get (cnext j_start)) < 0 :=
              (hcont (cnext j_start)).mpr (by
                simpa only [← cadd_one] using (show cdist j_start (cadd j_start 1) < len by
                  rw [cdist_cadd_of_lt j_start (by omega)]; omega))
            exact hno5 (empty_pentagon_of_corner_pair hVA hVA4 hVA_sub huP hv'P huv' hu_int hv'_int hsupp' hseg'
              j_start hj_neg haP (hVA_sub _ (List.get_mem _ _))
              hr0 hb.1 hlt1 haneg
              (ccw_self_right _ _) (by rw [lineParam_right (hVA.edge_ne j_start)]; norm_num)
              (by rw [lineParam_right (hVA.edge_ne j_start)]) hjn_neg)
        · exact hr0
        · -- a on edge cnext j_start: must equal V_A[cnext j_start], else empty pentagon at cnext j_start!
          have hb := hVA.lineParam_edge_bounds (cnext j_start) habd.1 hr0
          by_cases ha_eq : a = V_A.get (cnext j_start)
          · rw [ha_eq, ccw_self_right]
          · exfalso
            have hgt0 : (0 : ℝ) < lineParam (V_A.get (cnext j_start)) (V_A.get (cnext (cnext j_start))) a := by
              refine lt_of_le_of_ne hb.1 (fun h0 => ha_eq ?_)
              rw [eq_affine_of_ccw_zero (hVA.edge_ne (cnext j_start)) hr0, ← h0]; simp
            have hj_neg : ccw u v' (V_A.get j_start) < 0 :=
              (hcont j_start).mpr (by rw [(cdist_eq_zero_iff _ _).mpr rfl]; omega)
            have hjn_neg : ccw u v' (V_A.get (cnext j_start)) < 0 :=
              (hcont (cnext j_start)).mpr (by
                simpa only [← cadd_one] using (show cdist j_start (cadd j_start 1) < len by
                  rw [cdist_cadd_of_lt j_start (by omega)]; omega))
            have hprev_eq : cprev (cnext j_start) = j_start := cprev_cnext j_start
            exact hno5 (empty_pentagon_of_corner_pair hVA hVA4 hVA_sub huP hv'P huv' hu_int hv'_int hsupp' hseg'
              (cnext j_start) hjn_neg (hVA_sub _ (List.get_mem _ _)) haP
              (by rw [hprev_eq, ccw_self_outer]) (by rw [hprev_eq, lineParam_left])
              (by rw [hprev_eq, lineParam_left]; norm_num) hj_neg
              hr0 hgt0 hb.2 haneg)
      · -- len = 1: unique negative vertex is j_start; every a ∈ S lies on edge cprev j_start or edge j_start
        have hlen_eq1 : len = 1 := by omega
        by_cases hall1 : ∀ a ∈ P, a ∈ bdryPoly V_A → ccw u v' a < 0 →
            ccw (V_A.get (cprev j_start)) (V_A.get (cnext (cprev j_start))) a = 0
        · exact ⟨cprev j_start, hall1⟩
        · by_cases hall2 : ∀ a ∈ P, a ∈ bdryPoly V_A → ccw u v' a < 0 →
              ccw (V_A.get j_start) (V_A.get (cnext j_start)) a = 0
          · exact ⟨j_start, hall2⟩
          · exfalso
            push Not at hall1 hall2
            obtain ⟨q0, hq0P, hq0bd, hq0neg, hq0_not1⟩ := hall1
            obtain ⟨p0, hp0P, hp0bd, hp0neg, hp0_not2⟩ := hall2
            -- q0 must lie on edge j_start with q0 ≠ V_A[j_start]
            obtain ⟨rq, hrq0, hrq_or⟩ := hedge_neg q0 hq0bd hq0neg
            have hrq_eq : rq = j_start := by
              rcases hrq_or with h1 | h2
              · exact (cdist_eq_zero_iff _ _).mp (by omega)
              · have : cnext rq = j_start := (cdist_eq_zero_iff _ _).mp (by omega)
                have hrq_p : rq = cprev j_start := by rw [← this, cprev_cnext]
                subst hrq_p; exact absurd hrq0 hq0_not1
            rcases hrq_eq.symm with rfl
            have hq0_ne : q0 ≠ V_A.get j_start := by
              intro h; apply hq0_not1; rw [h, cnext_cprev, ccw_self_right]
            have hbq := hVA.lineParam_edge_bounds j_start hq0bd.1 hrq0
            have hq0_gt0 : (0 : ℝ) < lineParam (V_A.get j_start) (V_A.get (cnext j_start)) q0 := by
              refine lt_of_le_of_ne hbq.1 (fun h0 => hq0_ne ?_)
              rw [eq_affine_of_ccw_zero (hVA.edge_ne j_start) hrq0, ← h0]; simp
            -- p0 must lie on edge cprev j_start with p0 ≠ V_A[j_start]
            obtain ⟨rp, hrp0, hrp_or⟩ := hedge_neg p0 hp0bd hp0neg
            have hrp_eq : rp = cprev j_start := by
              rcases hrp_or with h1 | h2
              · have : rp = j_start := (cdist_eq_zero_iff _ _).mp (by omega)
                subst this; exact absurd hrp0 hp0_not2
              · have : cnext rp = j_start := (cdist_eq_zero_iff _ _).mp (by omega)
                rw [← this, cprev_cnext]
            rcases hrp_eq.symm with rfl
            have hp0_ne : p0 ≠ V_A.get j_start := by
              intro h; apply hp0_not2; rw [h, ccw_self_outer]
            have hbp := hVA.lineParam_edge_bounds (cprev j_start) hp0bd.1 hrp0
            rw [cnext_cprev] at hrp0 hbp
            have hp0_lt1 : lineParam (V_A.get (cprev j_start)) (V_A.get j_start) p0 < 1 := by
              refine lt_of_le_of_ne hbp.2 (fun h1 => hp0_ne ?_)
              have hne : V_A.get (cprev j_start) ≠ V_A.get j_start := by
                have := hVA.edge_ne (cprev j_start); rwa [cnext_cprev] at this
              rw [eq_affine_of_ccw_zero hne hrp0, h1]; simp
            have hj_neg : ccw u v' (V_A.get j_start) < 0 :=
              (hcont j_start).mpr (by rw [(cdist_eq_zero_iff _ _).mpr rfl]; omega)
            exact hno5 (empty_pentagon_of_corner_pair hVA hVA4 hVA_sub huP hv'P huv' hu_int hv'_int hsupp' hseg'
              j_start hj_neg hp0P hq0P hrp0 hbp.1 hp0_lt1 hp0neg hrq0 hq0_gt0 hbq.2 hq0neg)
  · -- No vertex of V_A has ccw u v' < 0, so no point of convPoly V_A has ccw u v' < 0!
    push Not at hneg_v
    refine ⟨⟨0, by omega⟩, fun a _ habd haneg => ?_⟩
    exfalso
    have hconv := habd.1
    rw [hVA.convPoly_eq_convexHull] at hconv
    have hsub : (V_A.toFinset : Set (ℝ × ℝ)) ⊆ {x | (0 : ℝ) ≤ ccw u v' x} := by
      intro x hx
      simp only [Finset.mem_coe, List.mem_toFinset] at hx
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
      exact hneg_v j
    have hge : (0 : ℝ) ≤ ccw u v' a := convexHull_min hsub (convex_ccw_nonneg u v') hconv
    linarith

/-- Sector Theorem: for an empty edge segment `(q1, q2)` on edge `m` of `V_B` and a non-incident
    vertex `c = V_B[r]`, at most one point of `P ∩ bdryPoly V_A` lies in the open sector `S(c; q1, q2)`. -/
private lemma sector_at_most_one {P : Finset (ℝ × ℝ)} (hno5 : ¬ HasEmptyPentagon P)
    {V_A V_B : List (ℝ × ℝ)}
    (hVA : IsConvexPoly V_A) (hVA4 : 4 ≤ V_A.length) (hVA_sub : ∀ w ∈ V_A, w ∈ P)
    (hVB : IsConvexPoly V_B) (hVB_sub : ∀ w ∈ V_B, w ∈ P ∧ w ∈ intPoly V_A)
    (hVB_hull : ∀ b ∈ P, b ∈ intPoly V_A → b ∈ convPoly V_B)
    (m r : Fin V_B.length) (hrm : r ≠ m) (hrmn : r ≠ cnext m)
    {q1 q2 : ℝ × ℝ} (hq1P : q1 ∈ P) (hq2P : q2 ∈ P)
    (hq1_line : ccw (V_B.get m) (V_B.get (cnext m)) q1 = 0)
    (hq2_line : ccw (V_B.get m) (V_B.get (cnext m)) q2 = 0)
    (hq1_lo : (0 : ℝ) ≤ lineParam (V_B.get m) (V_B.get (cnext m)) q1)
    (hq_lt : lineParam (V_B.get m) (V_B.get (cnext m)) q1 < lineParam (V_B.get m) (V_B.get (cnext m)) q2)
    (hq2_hi : lineParam (V_B.get m) (V_B.get (cnext m)) q2 ≤ 1)
    (hq_empty : ∀ w ∈ P, ccw (V_B.get m) (V_B.get (cnext m)) w = 0 →
      lineParam (V_B.get m) (V_B.get (cnext m)) w ≤ lineParam (V_B.get m) (V_B.get (cnext m)) q1 ∨
      lineParam (V_B.get m) (V_B.get (cnext m)) q2 ≤ lineParam (V_B.get m) (V_B.get (cnext m)) w)
    {a1 a2 : ℝ × ℝ} (ha1P : a1 ∈ P) (ha2P : a2 ∈ P)
    (ha1_bd : a1 ∈ bdryPoly V_A) (ha2_bd : a2 ∈ bdryPoly V_A)
    (ha1_s1 : (0 : ℝ) < ccw (V_B.get r) q1 a1) (ha1_s2 : ccw (V_B.get r) q2 a1 < (0 : ℝ))
    (ha2_s1 : (0 : ℝ) < ccw (V_B.get r) q1 a2) (ha2_s2 : ccw (V_B.get r) q2 a2 < (0 : ℝ)) :
    a1 = a2 := by
  set bm := V_B.get m
  set bn := V_B.get (cnext m)
  set c := V_B.get r
  have hbm_ne : bm ≠ bn := hVB.edge_ne m
  have hbm_int : bm ∈ intPoly V_A := (hVB_sub bm (List.get_mem _ _)).2
  have hbn_int : bn ∈ intPoly V_A := (hVB_sub bn (List.get_mem _ _)).2
  have hc_P : c ∈ P := (hVB_sub c (List.get_mem _ _)).1
  have hc_int : c ∈ intPoly V_A := (hVB_sub c (List.get_mem _ _)).2
  have hq1_int : q1 ∈ intPoly V_A := by
    rw [eq_affine_of_ccw_zero hbm_ne hq1_line]
    exact convex_intPoly V_A hbm_int hbn_int (by linarith) hq1_lo (by ring)
  have hq2_int : q2 ∈ intPoly V_A := by
    rw [eq_affine_of_ccw_zero hbm_ne hq2_line]
    exact convex_intPoly V_A hbm_int hbn_int (by linarith) (by linarith) (by ring)
  have hq_diff : (0 : ℝ) < lineParam bm bn q2 - lineParam bm bn q1 := sub_pos.mpr hq_lt
  have hccw_q1q2 : ∀ x, ccw q1 q2 x = (lineParam bm bn q2 - lineParam bm bn q1) * ccw bm bn x :=
    fun x => ccw_eq_lineParam_diff hbm_ne hq1_line hq2_line x
  have hq1q2_c : (0 : ℝ) < ccw q1 q2 c := by
    rw [hccw_q1q2]; exact mul_pos hq_diff (hVB.pos m r hrm hrmn)
  -- Helper: any point a ∈ bdryPoly V_A in open sector S(c; q1, q2) has ccw bm bn a < 0
  have hsec_neg : ∀ a, a ∈ bdryPoly V_A → (0 : ℝ) < ccw c q1 a → ccw c q2 a < (0 : ℝ) →
      ccw bm bn a < (0 : ℝ) := by
    intro a habd hs1 hs2
    by_contra hge; push Not at hge
    have h1 : (0 : ℝ) ≤ ccw q1 q2 a := by rw [hccw_q1q2]; exact mul_nonneg (le_of_lt hq_diff) hge
    have h2 : (0 : ℝ) ≤ ccw q2 c a := by rw [ccw_swap_first]; linarith
    have hmem := mem_convexHull_triangle_of_ccw hq1q2_c h1 h2 (le_of_lt hs1)
    have hsub : ({q1, q2, c} : Set (ℝ × ℝ)) ⊆ intPoly V_A := by
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact IsConvexPoly.not_mem_bdryPoly_of_intPoly (convexHull_min hsub (convex_intPoly V_A) hmem) habd
  have ha1_neg : ccw bm bn a1 < 0 := hsec_neg a1 ha1_bd ha1_s1 ha1_s2
  have ha2_neg : ccw bm bn a2 < 0 := hsec_neg a2 ha2_bd ha2_s1 ha2_s2
  -- Super-Lemma puts ALL of A ∩ {ccw bm bn · < 0} on one edge j of V_A!
  obtain ⟨j, hj_all⟩ := outer_cap_collinear hno5 hVA hVA4 hVA_sub
    (hVB_sub bm (List.get_mem _ _)).1 (hVB_sub bn (List.get_mem _ _)).1 hbm_ne hbm_int hbn_int
    (fun b hb hint => hVB_hull b hb hint m)
  set w0 := V_A.get j
  set w1 := V_A.get (cnext j)
  have hw_ne : w0 ≠ w1 := hVA.edge_ne j
  have ha1_line : ccw w0 w1 a1 = 0 := hj_all a1 ha1P ha1_bd ha1_neg
  have ha2_line : ccw w0 w1 a2 = 0 := hj_all a2 ha2P ha2_bd ha2_neg
  by_contra hne
  have hparam_ne : lineParam w0 w1 a1 ≠ lineParam w0 w1 a2 :=
    fun heq => hne (lineParam_inj_on_line hw_ne ha1_line ha2_line heq)
  -- WLOG assume lineParam w0 w1 x1 < lineParam w0 w1 x2
  suffices hwlog : ∀ x1 x2 : ℝ × ℝ,
      x1 ∈ P → x2 ∈ P → x1 ∈ bdryPoly V_A → x2 ∈ bdryPoly V_A →
      ccw w0 w1 x1 = 0 → ccw w0 w1 x2 = 0 →
      (0 : ℝ) < ccw c q1 x1 → ccw c q2 x1 < (0 : ℝ) →
      (0 : ℝ) < ccw c q1 x2 → ccw c q2 x2 < (0 : ℝ) →
      ccw bm bn x1 < (0 : ℝ) → ccw bm bn x2 < (0 : ℝ) →
      lineParam w0 w1 x1 < lineParam w0 w1 x2 → False by
    rcases lt_or_gt_of_ne hparam_ne with hlt | hgt
    · exact hwlog a1 a2 ha1P ha2P ha1_bd ha2_bd ha1_line ha2_line ha1_s1 ha1_s2 ha2_s1 ha2_s2 ha1_neg ha2_neg hlt
    · exact hwlog a2 a1 ha2P ha1P ha2_bd ha1_bd ha2_line ha1_line ha2_s1 ha2_s2 ha1_s1 ha1_s2 ha2_neg ha1_neg hgt
  intro x1 x2 hx1P hx2P hx1bd hx2bd hx1l hx2l hx1s1 hx1s2 hx2s1 hx2s2 hx1neg hx2neg hlt
  -- Replace x2 by closest point y2 ∈ P on (x1, x2] along edge w0 → w1
  let Sx := P.filter (fun x => ccw w0 w1 x = 0 ∧
    lineParam w0 w1 x1 < lineParam w0 w1 x ∧ lineParam w0 w1 x ≤ lineParam w0 w1 x2)
  have hx2Sx : x2 ∈ Sx := Finset.mem_filter.mpr ⟨hx2P, hx2l, hlt, le_rfl⟩
  obtain ⟨y2, hy2Sx, hy2min⟩ := Finset.exists_min_image Sx (lineParam w0 w1) ⟨x2, hx2Sx⟩
  rw [Finset.mem_filter] at hy2Sx
  obtain ⟨hy2P, hy2l, hy2_gt, hy2_le⟩ := hy2Sx
  -- y2 is a convex combination of x1 and x2, so it inherits all convex inequalities!
  set lam := (lineParam w0 w1 y2 - lineParam w0 w1 x1) / (lineParam w0 w1 x2 - lineParam w0 w1 x1)
  have hden : (0 : ℝ) < lineParam w0 w1 x2 - lineParam w0 w1 x1 := sub_pos.mpr hlt
  have hlam_pos : (0 : ℝ) < lam := div_pos (sub_pos.mpr hy2_gt) hden
  have hlam_le1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hy2_comb : y2 = (1 - lam) • x1 + lam • x2 := by
    rw [eq_affine_of_ccw_zero hw_ne hy2l, eq_affine_of_ccw_zero hw_ne hx1l, eq_affine_of_ccw_zero hw_ne hx2l]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      dsimp only [lam]; field_simp [ne_of_gt hden]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      dsimp only [lam]; field_simp [ne_of_gt hden]; ring
  have hy2_s1 : (0 : ℝ) < ccw c q1 y2 := by
    rw [hy2_comb]; exact convex_ccw_pos c q1 hx1s1 hx2s1 (by linarith) (le_of_lt hlam_pos) (by ring)
  have hy2_s2 : ccw c q2 y2 < (0 : ℝ) := by
    rw [hy2_comb]; exact convex_ccw_neg c q2 hx1s2 hx2s2 (by linarith) (le_of_lt hlam_pos) (by ring)
  have hy2_neg : ccw bm bn y2 < (0 : ℝ) := by
    rw [hy2_comb]; exact convex_ccw_neg bm bn hx1neg hx2neg (by linarith) (le_of_lt hlam_pos) (by ring)
  have hy2_convVA : y2 ∈ convPoly V_A := by
    rw [hy2_comb]; exact convex_convPoly V_A hx1bd.1 hx2bd.1 (by linarith) (le_of_lt hlam_pos) (by ring)
  -- Build the empty convex quad Q = [x1, y2, q2, q1]
  have hx_diff : (0 : ℝ) < lineParam w0 w1 y2 - lineParam w0 w1 x1 := sub_pos.mpr hy2_gt
  have hccw_x1y2 : ∀ z, ccw x1 y2 z = (lineParam w0 w1 y2 - lineParam w0 w1 x1) * ccw w0 w1 z :=
    fun z => ccw_eq_lineParam_diff hw_ne hx1l hy2l z
  have h_x1y2_q2 : (0 : ℝ) < ccw x1 y2 q2 := by rw [hccw_x1y2]; exact mul_pos hx_diff (hq2_int j)
  have h_x1y2_q1 : (0 : ℝ) < ccw x1 y2 q1 := by rw [hccw_x1y2]; exact mul_pos hx_diff (hq1_int j)
  have h_q2q1_x1 : (0 : ℝ) < ccw q2 q1 x1 := by
    rw [ccw_swap_first, hccw_q1q2]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hq_diff hx1neg)
  have h_q2q1_y2 : (0 : ℝ) < ccw q2 q1 y2 := by
    rw [ccw_swap_first, hccw_q1q2]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hq_diff hy2_neg)
  let Q : List (ℝ × ℝ) := [x1, y2, q2, q1]
  have hQ : IsConvexPoly Q := by
    refine ⟨by simp [Q], ?_⟩
    intro i k h1 h2
    fin_cases i <;> fin_cases k <;> simp [cnext, Q] at h1 h2 ⊢
    · exact h_x1y2_q2
    · exact h_x1y2_q1
    · rw [ccw_cycle, ccw_cycle]; exact h_x1y2_q2
    · rw [ccw_cycle]; exact h_q2q1_y2
    · exact h_q2q1_x1
    · exact h_q2q1_y2
    · rw [ccw_cycle]; exact h_x1y2_q1
    · rw [ccw_cycle, ccw_cycle]; exact h_q2q1_x1
  have hQ_empty : ∀ p ∈ P, p ∈ convPoly Q → p ∈ Q := by
    intro p hpP hpQ
    have hp_convVA : p ∈ convPoly V_A := by
      rw [hQ.convPoly_eq_convexHull] at hpQ
      refine convexHull_min ?_ (convex_convPoly V_A) hpQ
      intro z hz
      simp only [Finset.mem_coe, List.mem_toFinset, Q, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hx1bd.1
      · exact hy2_convVA
      · exact IsConvexPoly.intPoly_subset_convPoly hq2_int
      · exact IsConvexPoly.intPoly_subset_convPoly hq1_int
    have hp_q2q1 : (0 : ℝ) ≤ ccw q2 q1 p := hpQ ⟨2, by simp [Q]⟩
    have hp_q1q2_le : ccw q1 q2 p ≤ 0 := by rw [ccw_swap_first] at hp_q2q1; linarith
    by_cases hp_top : ccw q1 q2 p = 0
    · -- p lies on closed segment [q1, q2]
      have hp_bm : ccw bm bn p = 0 := by
        rw [hccw_q1q2] at hp_top; exact (mul_eq_zero.mp hp_top).resolve_left (ne_of_gt hq_diff)
      have hp_q2q1_0 : ccw q2 q1 p = 0 := by rw [ccw_swap_first, hp_top, neg_zero]
      have hb := hQ.lineParam_edge_bounds ⟨2, by simp [Q]⟩ hpQ (by simpa [Q, cnext] using hp_q2q1_0)
      simp [Q, cnext] at hb
      have hq12_ne : q2 ≠ q1 := hQ.edge_ne ⟨2, by simp [Q]⟩
      have hlp := lineParam_rescale hbm_ne hq2_line hq1_line hp_bm hq12_ne
      rw [hlp] at hb
      have hden_q : lineParam bm bn q1 - lineParam bm bn q2 < 0 := by linarith
      have htp_le2 : lineParam bm bn p ≤ lineParam bm bn q2 := by
        have := hb.1
        have hnum : (lineParam bm bn p - lineParam bm bn q2) / (lineParam bm bn q1 - lineParam bm bn q2) ≥ 0 := this
        by_contra hgt; push Not at hgt
        have : (lineParam bm bn p - lineParam bm bn q2) / (lineParam bm bn q1 - lineParam bm bn q2) < 0 :=
          div_neg_of_pos_of_neg (sub_pos.mpr hgt) hden_q
        linarith
      have htp_ge1 : lineParam bm bn q1 ≤ lineParam bm bn p := by
        have := hb.2
        by_contra hlt'; push Not at hlt'
        have h1 : (lineParam bm bn q2 - lineParam bm bn p) > lineParam bm bn q2 - lineParam bm bn q1 := by linarith
        have h2 : (lineParam bm bn p - lineParam bm bn q2) / (lineParam bm bn q1 - lineParam bm bn q2) =
            (lineParam bm bn q2 - lineParam bm bn p) / (lineParam bm bn q2 - lineParam bm bn q1) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [h2, div_le_one hq_diff] at this
        linarith
      rcases hq_empty p hpP hp_bm with hle1 | hge2
      · have heq : lineParam bm bn p = lineParam bm bn q1 := le_antisymm hle1 htp_ge1
        have : p = q1 := lineParam_inj_on_line hbm_ne hp_bm hq1_line heq
        subst this; simp [Q]
      · have heq : lineParam bm bn p = lineParam bm bn q2 := le_antisymm htp_le2 hge2
        have : p = q2 := lineParam_inj_on_line hbm_ne hp_bm hq2_line heq
        subst this; simp [Q]
    · -- ccw q1 q2 p < 0 ⇒ ccw bm bn p < 0 ⇒ p ∈ bdryPoly V_A ⇒ p on edge w0 → w1!
      have hp_bm_neg : ccw bm bn p < 0 := by
        have hlt0 : ccw q1 q2 p < 0 := lt_of_le_of_ne hp_q1q2_le hp_top
        rw [hccw_q1q2] at hlt0; nlinarith
      have hp_not_int : p ∉ intPoly V_A := fun hint => by
        have := hVB_hull p hpP hint m; linarith
      have hp_bd : p ∈ bdryPoly V_A :=
        (IsConvexPoly.mem_convPoly_iff.mp hp_convVA).resolve_left hp_not_int
      have hp_w0w1 : ccw w0 w1 p = 0 := hj_all p hpP hp_bd hp_bm_neg
      have hp_x1y2 : ccw x1 y2 p = 0 := by rw [hccw_x1y2, hp_w0w1, mul_zero]
      have hb := hQ.lineParam_edge_bounds ⟨0, by simp [Q]⟩ hpQ (by simpa [Q, cnext] using hp_x1y2)
      simp [Q, cnext] at hb
      have hx12_ne : x1 ≠ y2 := hQ.edge_ne ⟨0, by simp [Q]⟩
      have hlp := lineParam_rescale hw_ne hx1l hy2l hp_w0w1 hx12_ne
      rw [hlp] at hb
      have htp_ge : lineParam w0 w1 x1 ≤ lineParam w0 w1 p := by
        have := hb.1; rw [le_div_iff₀ hx_diff] at this; linarith
      have htp_le : lineParam w0 w1 p ≤ lineParam w0 w1 y2 := by
        have := hb.2; rw [div_le_iff₀ hx_diff] at this; linarith
      by_cases hpeq1 : lineParam w0 w1 p = lineParam w0 w1 x1
      · have : p = x1 := lineParam_inj_on_line hw_ne hp_w0w1 hx1l hpeq1
        subst this; simp [Q]
      · have htp_gt : lineParam w0 w1 x1 < lineParam w0 w1 p := lt_of_le_of_ne htp_ge (Ne.symm hpeq1)
        have hpSx : p ∈ Sx := Finset.mem_filter.mpr ⟨hpP, hp_w0w1, htp_gt, by linarith⟩
        have hmin := hy2min p hpSx
        have hpeq2 : lineParam w0 w1 p = lineParam w0 w1 y2 := le_antisymm htp_le hmin
        have : p = y2 := lineParam_inj_on_line hw_ne hp_w0w1 hy2l hpeq2
        subst this; simp [Q]
  -- Apply 4-Zone Lemma with c ∈ P!
  have hc_z1 : (0 : ℝ) < ccw q1 q2 c := hq1q2_c
  have hc_z2 : (0 : ℝ) < ccw q1 x1 c := by rw [ccw_cycle, ccw_cycle]; exact hx1s1
  have hc_z3 : (0 : ℝ) < ccw y2 q2 c := by rw [ccw_cycle, ccw_swap_first]; linarith
  exact hno5 (empty_pentagon_of_quad_zone hQ hx1P hy2P hq2P hq1P hQ_empty hc_P hc_z1 hc_z2 hc_z3)

/-- Discrete IVT: a sign change from positive at `0` to negative at `m` with no zeros produces a
    step `t < m` with `f t > 0` and `f (t + 1) < 0`. -/
private lemma discrete_ivt (m : ℕ) (f : ℕ → ℝ)
    (h0 : (0 : ℝ) < f 0) (hm : f m < (0 : ℝ)) (hnz : ∀ t ≤ m, f t ≠ 0) :
    ∃ t < m, (0 : ℝ) < f t ∧ f (t + 1) < (0 : ℝ) := by
  induction m with
  | zero => linarith
  | succ m ih =>
    rcases lt_or_gt_of_ne (hnz m (by omega)) with hneg | hpos
    · obtain ⟨t, ht, h1, h2⟩ := ih hneg (fun t ht' => hnz t (by omega))
      exact ⟨t, by omega, h1, h2⟩
    · exact ⟨m, by omega, hpos, hm⟩

/-- Arc-Sector Counting Lemma: given a contiguous arc `E` of `d` edges of `V_B` (`1 ≤ d`,
    `d + 2 ≤ V_B.length`), a non-arc vertex `c = V_B[r]`, and the set `B_E` of points of `P` on
    the edges of `E`, any subset `A_sub ⊆ P ∩ bdryPoly V_A` lying strictly inside `Cone(c; b_i, b_{i+d})`
    and avoiding all rays `c → q` (`q ∈ B_E`) satisfies `#A_sub + 1 ≤ #B_E`. -/
private lemma card_cone_le_arc_points {P : Finset (ℝ × ℝ)} (hno5 : ¬ HasEmptyPentagon P)
    {V_A V_B : List (ℝ × ℝ)}
    (hVA : IsConvexPoly V_A) (hVA4 : 4 ≤ V_A.length) (hVA_sub : ∀ w ∈ V_A, w ∈ P)
    (hVB : IsConvexPoly V_B) (hVB_sub : ∀ w ∈ V_B, w ∈ P ∧ w ∈ intPoly V_A)
    (hVB_hull : ∀ b ∈ P, b ∈ intPoly V_A → b ∈ convPoly V_B)
    (i : Fin V_B.length) (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d + 2 ≤ V_B.length)
    (r : Fin V_B.length) (hr : d < cdist i r)
    (A_sub : Finset (ℝ × ℝ))
    (hA_sub : ∀ a ∈ A_sub, a ∈ P ∧ a ∈ bdryPoly V_A ∧
      (0 : ℝ) < ccw (V_B.get r) (V_B.get i) a ∧
      ccw (V_B.get r) (V_B.get (cadd i d)) a < (0 : ℝ))
    (hA_nz : ∀ a ∈ A_sub, ∀ s < d, ∀ q ∈ P, q ∈ convPoly V_B →
      ccw (V_B.get (cadd i s)) (V_B.get (cnext (cadd i s))) q = 0 →
      ccw (V_B.get r) q a ≠ 0) :
    #A_sub + 1 ≤ #((Finset.range d).biUnion fun s =>
      P.filter fun q => q ∈ convPoly V_B ∧
        ccw (V_B.get (cadd i s)) (V_B.get (cnext (cadd i s))) q = 0) := by
  let B_edge : ℕ → Finset (ℝ × ℝ) := fun s =>
    P.filter fun q => q ∈ convPoly V_B ∧
      ccw (V_B.get (cadd i s)) (V_B.get (cnext (cadd i s))) q = 0
  let B_E := (Finset.range d).biUnion B_edge
  let c := V_B.get r
  -- For each s < d, let A_s be points of A_sub in open cone of edge s
  let A_edge : ℕ → Finset (ℝ × ℝ) := fun s =>
    A_sub.filter fun a => (0 : ℝ) < ccw c (V_B.get (cadd i s)) a ∧
      ccw c (V_B.get (cnext (cadd i s))) a < (0 : ℝ)
  -- Step 1: A_sub is covered by ⋃_{s < d} A_edge s (by discrete_ivt!)
  have hA_cov : A_sub ⊆ (Finset.range d).biUnion A_edge := by
    intro a ha
    have hinfo := hA_sub a ha
    have hnz_v : ∀ t ≤ d, ccw c (V_B.get (cadd i t)) a ≠ 0 := by
      intro t ht
      by_cases htd : t < d
      · exact hA_nz a ha t htd (V_B.get (cadd i t)) (hVB_sub _ (List.get_mem _ _)).1
          (hVB.mem_convPoly_vert _) (ccw_self_outer _ _)
      · have hteq : t = d := by omega
        rw [hteq]
        have hprev_s : d - 1 < d := by omega
        have hcn : cnext (cadd i (d - 1)) = cadd i d := by
          rw [← cadd_succ, Nat.sub_add_cancel hd1]
        exact hA_nz a ha (d - 1) hprev_s (V_B.get (cadd i d)) (hVB_sub _ (List.get_mem _ _)).1
          (hVB.mem_convPoly_vert _) (by rw [hcn, ccw_self_right])
    obtain ⟨s, hs, h1, h2⟩ := discrete_ivt d (fun t => ccw c (V_B.get (cadd i t)) a)
      (by rw [cadd_zero]; exact hinfo.2.2.1) hinfo.2.2.2 hnz_v
    rw [Finset.mem_biUnion]
    refine ⟨s, Finset.mem_range.mpr hs, Finset.mem_filter.mpr ⟨ha, h1, ?_⟩⟩
    rwa [← cadd_succ]
  -- Step 2: For each s < d, #A_edge s + 1 ≤ #B_edge s (by sorting B_edge s + sector_at_most_one!)
  have hedge_bound : ∀ s < d, #(A_edge s) ≤ #(B_edge s) - 1 := by
    intro s hs
    set m := cadd i s
    set bm := V_B.get m
    set bn := V_B.get (cnext m)
    have hrm : r ≠ m := by
      intro h; subst h; rw [cdist_cadd_of_lt i (by omega)] at hr; omega
    have hrmn : r ≠ cnext m := by
      intro h; subst h; rw [← cadd_succ, cdist_cadd_of_lt i (by omega)] at hr; omega
    have hinj : Set.InjOn (lineParam bm bn) (B_edge s : Set (ℝ × ℝ)) := by
      intro p hp q hq heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact lineParam_inj_on_line (hVB.edge_ne m) hp.2.2 hq.2.2 heq
    -- Sort B_edge s by lineParam bm bn!
    obtain ⟨Q, hQlen, hQmem, hQpw⟩ := exists_sorted_list_of_injOn_gen (lineParam bm bn) (B_edge s) hinj
    -- Every element of B_edge s appears in Q (since Q.Nodup and Q.length = #(B_edge s))
    have hQnodup : Q.Nodup := by
      rw [List.pairwise_iff_get] at hQpw
      rw [List.nodup_iff_injective_get]
      intro u v huv
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have := hQpw u v hlt; rw [huv] at this; exact lt_irrefl _ this
      · have := hQpw v u hgt; rw [huv] at this; exact lt_irrefl _ this
    have hQ_toFinset : Q.toFinset = B_edge s := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; exact hQmem x (List.mem_toFinset.mp hx)
      · rw [List.toFinset_card_of_nodup hQnodup, hQlen]
    have hbm_in : bm ∈ B_edge s :=
      Finset.mem_filter.mpr ⟨(hVB_sub _ (List.get_mem _ _)).1, hVB.mem_convPoly_vert m, ccw_self_outer _ _⟩
    have hbn_in : bn ∈ B_edge s :=
      Finset.mem_filter.mpr ⟨(hVB_sub _ (List.get_mem _ _)).1, hVB.mem_convPoly_vert (cnext m), ccw_self_right _ _⟩
    have hcard_ge2 : 2 ≤ #(B_edge s) := by
      have hpair : ({bm, bn} : Finset (ℝ × ℝ)) ⊆ B_edge s := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2 := Finset.card_le_card hpair
      rwa [Finset.card_pair (hVB.edge_ne m)] at h2
    have hQ0 : Q.get ⟨0, by omega⟩ = bm := by
      have hbmQ : bm ∈ Q := List.mem_toFinset.mp (hQ_toFinset.symm ▸ hbm_in)
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hbmQ
      by_cases h0 : idx.1 = 0
      · rw [← hidx]; exact congrArg Q.get (Fin.ext (by show 0 = idx.1; omega))
      · exfalso
        have hlt := (List.pairwise_iff_get.mp hQpw) ⟨0, by omega⟩ idx (by show 0 < idx.1; omega)
        rw [hidx, lineParam_left] at hlt
        have hmem0 := Finset.mem_filter.mp (hQmem _ (List.get_mem Q ⟨0, by omega⟩))
        have hb0 := (hVB.lineParam_edge_bounds m hmem0.2.1 hmem0.2.2).1
        linarith
    have hQlast : Q.get ⟨Q.length - 1, by omega⟩ = bn := by
      have hbnQ : bn ∈ Q := List.mem_toFinset.mp (hQ_toFinset.symm ▸ hbn_in)
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hbnQ
      by_cases hlast : idx.1 = Q.length - 1
      · rw [← hidx]; exact congrArg Q.get (Fin.ext (by show Q.length - 1 = idx.1; omega))
      · exfalso
        have hlt := (List.pairwise_iff_get.mp hQpw) idx ⟨Q.length - 1, by omega⟩ (by show idx.1 < Q.length - 1; have := idx.2; omega)
        rw [hidx, lineParam_right (hVB.edge_ne m)] at hlt
        have hmemL := Finset.mem_filter.mp (hQmem _ (List.get_mem Q ⟨Q.length - 1, by omega⟩))
        have hbL := (hVB.lineParam_edge_bounds m hmemL.2.1 hmemL.2.2).2
        linarith
    -- Map each a ∈ A_edge s to a sector index t < Q.length - 1; injectivity via sector_at_most_one!
    have hmap : ∀ a ∈ A_edge s, ∃ (t : ℕ) (ht : t < Q.length - 1),
        (0 : ℝ) < ccw c (Q.get ⟨t, by omega⟩) a ∧ ccw c (Q.get ⟨t + 1, by omega⟩) a < (0 : ℝ) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have h0 : 0 < Q.length := by omega
      have hl : Q.length - 1 < Q.length := by omega
      obtain ⟨t, ht, h1, h2⟩ := discrete_ivt (Q.length - 1)
        (fun t => if h : t < Q.length then ccw c (Q.get ⟨t, h⟩) a else 0)
        (by
          simp only [h0, ↓reduceDIte, hQ0]
          exact ha.2.1)
        (by
          simp only [hl, ↓reduceDIte, hQlast]
          exact ha.2.2)
        (by
          intro t ht
          have ht' : t < Q.length := by omega
          simp only [ht', ↓reduceDIte]
          have hq := Finset.mem_filter.mp (hQmem _ (List.get_mem Q ⟨t, ht'⟩))
          exact hA_nz a ha.1 s hs _ hq.1 hq.2.1 hq.2.2)
      have ht1 : t < Q.length := by omega
      have ht2 : t + 1 < Q.length := by omega
      simp only [ht1, ht2, ↓reduceDIte] at h1 h2
      exact ⟨t, ht, h1, h2⟩
    -- Use Finset.card_le_card_of_injOn via Classical.choose!
    let f : ℝ × ℝ → ℕ := fun a =>
      if h : a ∈ A_edge s then (hmap a h).choose else 0
    have hf_maps : Set.MapsTo f (A_edge s : Set (ℝ × ℝ)) (Finset.range (Q.length - 1) : Set ℕ) := by
      intro a ha
      have ha' : a ∈ A_edge s := Finset.mem_coe.mp ha
      simp only [Finset.mem_coe, Finset.mem_range, f, ha', ↓reduceDIte]
      exact (hmap a ha').choose_spec.1
    have hf_inj : Set.InjOn f (A_edge s : Set (ℝ × ℝ)) := by
      intro a1 ha1 a2 ha2 heq
      rw [Finset.mem_coe] at ha1 ha2
      simp only [f, ha1, ha2, ↓reduceDIte] at heq
      set t := (hmap a1 ha1).choose
      have ht_lt : t < Q.length - 1 := (hmap a1 ha1).choose_spec.1
      have ha1_spec := (hmap a1 ha1).choose_spec.2
      have ha2_spec_raw := (hmap a2 ha2).choose_spec.2
      set q1 := Q.get ⟨t, by omega⟩
      set q2 := Q.get ⟨t + 1, by omega⟩
      have hq1_eq : Q.get ⟨(hmap a2 ha2).choose, by have := (hmap a2 ha2).choose_spec.1; omega⟩ = q1 :=
        congrArg Q.get (Fin.ext (by show (hmap a2 ha2).choose = t; exact heq.symm))
      have hq2_eq : Q.get ⟨(hmap a2 ha2).choose + 1, by have := (hmap a2 ha2).choose_spec.1; omega⟩ = q2 :=
        congrArg Q.get (Fin.ext (by show (hmap a2 ha2).choose + 1 = t + 1; omega))
      have ha2_spec : (0 : ℝ) < ccw c q1 a2 ∧ ccw c q2 a2 < (0 : ℝ) := by
        rw [← hq1_eq, ← hq2_eq]; exact ha2_spec_raw
      have hq1_mem := Finset.mem_filter.mp (hQmem q1 (List.get_mem _ _))
      have hq2_mem := Finset.mem_filter.mp (hQmem q2 (List.get_mem _ _))
      have hq1_b := hVB.lineParam_edge_bounds m hq1_mem.2.1 hq1_mem.2.2
      have hq2_b := hVB.lineParam_edge_bounds m hq2_mem.2.1 hq2_mem.2.2
      have hq_lt : lineParam bm bn q1 < lineParam bm bn q2 :=
        (List.pairwise_iff_get.mp hQpw) ⟨t, by omega⟩ ⟨t + 1, by omega⟩ (by show t < t + 1; omega)
      have hq_empty : ∀ w ∈ P, ccw bm bn w = 0 →
          lineParam bm bn w ≤ lineParam bm bn q1 ∨ lineParam bm bn q2 ≤ lineParam bm bn w := by
        intro w hwP hw0
        by_contra hmid; push Not at hmid
        -- w lies strictly between q1 and q2 on [bm, bn], so w ∈ convPoly V_B, so w ∈ B_edge s = Q.toFinset!
        have hw_conv : w ∈ convPoly V_B := by
          rw [eq_affine_of_ccw_zero (hVB.edge_ne m) hw0]
          exact convex_convPoly V_B (hVB.mem_convPoly_vert m) (hVB.mem_convPoly_vert (cnext m))
            (by linarith) (by linarith) (by ring)
        have hwQ : w ∈ Q := List.mem_toFinset.mp (hQ_toFinset.symm ▸ Finset.mem_filter.mpr ⟨hwP, hw_conv, hw0⟩)
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hwQ
        by_cases hle : idx.1 ≤ t
        · have : lineParam bm bn w ≤ lineParam bm bn q1 := by
            by_cases he : idx.1 = t
            · rw [← hidx]; exact le_of_eq (congrArg (fun k => lineParam bm bn (Q.get k)) (Fin.ext (by show idx.1 = t; omega)))
            · rw [← hidx]; exact le_of_lt ((List.pairwise_iff_get.mp hQpw) idx ⟨t, by omega⟩ (by show idx.1 < t; omega))
          linarith
        · have : lineParam bm bn q2 ≤ lineParam bm bn w := by
            by_cases he : idx.1 = t + 1
            · rw [← hidx]; exact le_of_eq (congrArg (fun k => lineParam bm bn (Q.get k)) (Fin.ext (by show t + 1 = idx.1; omega)))
            · rw [← hidx]; exact le_of_lt ((List.pairwise_iff_get.mp hQpw) ⟨t + 1, by omega⟩ idx (by show t + 1 < idx.1; omega))
          linarith
      have ha1_info := hA_sub a1 (Finset.mem_filter.mp ha1).1
      have ha2_info := hA_sub a2 (Finset.mem_filter.mp ha2).1
      exact sector_at_most_one hno5 hVA hVA4 hVA_sub hVB hVB_sub hVB_hull m r hrm hrmn
        hq1_mem.1 hq2_mem.1 hq1_mem.2.2 hq2_mem.2.2 hq1_b.1 hq_lt hq2_b.2 hq_empty
        ha1_info.1 ha2_info.1 ha1_info.2.1 ha2_info.2.1
        ha1_spec.1 ha1_spec.2 ha2_spec.1 ha2_spec.2
    have hle := Finset.card_le_card_of_injOn f hf_maps hf_inj
    simpa [hQlen] using hle
  -- Step 3: Telescope ∑_{s < d} (#B_edge s - 1) + 1 ≤ #B_E via disjoint half-open edge sets!
  let B_half : ℕ → Finset (ℝ × ℝ) := fun s => (B_edge s).erase (V_B.get (cnext (cadd i s)))
  have hdisj : Set.PairwiseDisjoint (Finset.range d : Set ℕ) B_half := by
    intro s1 hs1 s2 hs2 hne
    rw [Finset.mem_coe, Finset.mem_range] at hs1 hs2
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_erase, Finset.mem_filter] at hq1 hq2
    have hm_ne : cadd i s1 ≠ cadd i s2 := fun h => hne (cadd_inj_of_lt i (by omega) (by omega) h)
    -- If two distinct edges share a point q ∈ convPoly V_B, q must be the shared vertex!
    have hq_eq_end : ∀ a b : ℕ, a < b → b < d →
        ccw (V_B.get (cadd i a)) (V_B.get (cnext (cadd i a))) q = 0 →
        ccw (V_B.get (cadd i b)) (V_B.get (cnext (cadd i b))) q = 0 →
        q = V_B.get (cnext (cadd i a)) := by
      intro a b hab hbd hqa hqb
      have hba : a + 1 = b ∨ a + 1 < b := by omega
      rcases hba with rfl | hgap
      · have hcn : cnext (cadd i a) = cadd i (a + 1) := (cadd_succ i a).symm
        exact hVB.two_edge_lines_eq (fun h => by have := cadd_inj_of_lt i (by omega) (by omega) h; omega)
          hqa (ccw_self_right _ _) hqb (by rw [← hcn]; exact ccw_self_outer _ _)
      · exfalso
        -- q is a convex combination of V_B[cadd i a] and V_B[cnext (cadd i a)], both strictly > 0 on edge b!
        have hb_q := hVB.lineParam_edge_bounds (cadd i a) hq1.2.2.1 hqa
        have hpos1 : (0 : ℝ) < ccw (V_B.get (cadd i b)) (V_B.get (cnext (cadd i b))) (V_B.get (cadd i a)) := by
          refine hVB.pos (cadd i b) (cadd i a) ?_ ?_
          · intro h; have := cadd_inj_of_lt i (by omega) (by omega) h; omega
          · rw [← cadd_succ]; intro h; have := cadd_inj_of_lt i (by omega) (by omega) h; omega
        have hpos2 : (0 : ℝ) < ccw (V_B.get (cadd i b)) (V_B.get (cnext (cadd i b))) (V_B.get (cnext (cadd i a))) := by
          have h := hVB.pos (cadd i b) (cadd i (a + 1))
            (fun h => by have := cadd_inj_of_lt i (by omega) (by omega) h; omega)
            (by rw [← cadd_succ]; intro h; have := cadd_inj_of_lt i (by omega) (by omega) h; omega)
          rwa [cadd_succ] at h
        rw [eq_affine_of_ccw_zero (hVB.edge_ne (cadd i a)) hqa,
            ccw_affine_combo _ _ _ _ _ _ (by ring)] at hqb
        have hterm1 : (0 : ℝ) ≤ (1 - lineParam (V_B.get (cadd i a)) (V_B.get (cnext (cadd i a))) q) *
            ccw (V_B.get (cadd i b)) (V_B.get (cnext (cadd i b))) (V_B.get (cadd i a)) :=
          mul_nonneg (by linarith) (le_of_lt hpos1)
        have hterm2 : (0 : ℝ) ≤ lineParam (V_B.get (cadd i a)) (V_B.get (cnext (cadd i a))) q *
            ccw (V_B.get (cadd i b)) (V_B.get (cnext (cadd i b))) (V_B.get (cnext (cadd i a))) :=
          mul_nonneg hb_q.1 (le_of_lt hpos2)
        by_cases ht0 : lineParam (V_B.get (cadd i a)) (V_B.get (cnext (cadd i a))) q = 0
        · rw [ht0] at hqb; linarith
        · have htpos : (0 : ℝ) < lineParam (V_B.get (cadd i a)) (V_B.get (cnext (cadd i a))) q :=
            lt_of_le_of_ne hb_q.1 (Ne.symm ht0)
          have hpos_t2 : (0 : ℝ) < lineParam (V_B.get (cadd i a)) (V_B.get (cnext (cadd i a))) q *
              ccw (V_B.get (cadd i b)) (V_B.get (cnext (cadd i b))) (V_B.get (cnext (cadd i a))) :=
            mul_pos htpos hpos2
          linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hq1.1 (hq_eq_end s1 s2 hlt hs2 hq1.2.2.2 hq2.2.2.2)
    · exact hq2.1 (hq_eq_end s2 s1 hgt hs1 hq2.2.2.2 hq1.2.2.2)
  have hend_not : V_B.get (cadd i d) ∉ (Finset.range d).biUnion B_half := by
    rw [Finset.mem_biUnion]
    rintro ⟨s, hs, hmem⟩
    rw [Finset.mem_range] at hs
    rw [Finset.mem_erase, Finset.mem_filter] at hmem
    by_cases hslast : s + 1 = d
    · apply hmem.1; rw [← cadd_succ, hslast]
    · have hne1 : cadd i d ≠ cadd i s :=
        fun h => by have := cadd_inj_of_lt i (by omega) (by omega) h; omega
      have hne2 : cadd i d ≠ cnext (cadd i s) := by
        rw [← cadd_succ]; intro h; have := cadd_inj_of_lt i (by omega) (by omega) h; omega
      exact ne_of_gt (hVB.pos (cadd i s) (cadd i d) hne1 hne2) hmem.2.2.2
  have hins_sub : insert (V_B.get (cadd i d)) ((Finset.range d).biUnion B_half) ⊆ B_E := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · rw [Finset.mem_biUnion]
      refine ⟨d - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨(hVB_sub _ (List.get_mem _ _)).1,
        hVB.mem_convPoly_vert _, ?_⟩⟩
      have : cnext (cadd i (d - 1)) = cadd i d := by rw [← cadd_succ, Nat.sub_add_cancel hd1]
      rw [this, ccw_self_right]
    · rw [Finset.mem_biUnion] at hq' ⊢
      obtain ⟨s, hs, hmem⟩ := hq'
      exact ⟨s, hs, Finset.mem_of_mem_erase hmem⟩
  have hhalf_card : ∀ s ∈ Finset.range d, #(B_half s) = #(B_edge s) - 1 := by
    intro s _
    apply Finset.card_erase_of_mem
    exact Finset.mem_filter.mpr ⟨(hVB_sub _ (List.get_mem _ _)).1,
      hVB.mem_convPoly_vert (cnext (cadd i s)), ccw_self_right _ _⟩
  calc #A_sub + 1
      ≤ #((Finset.range d).biUnion A_edge) + 1 := Nat.add_le_add_right (Finset.card_le_card hA_cov) 1
    _ ≤ (∑ s ∈ Finset.range d, #(A_edge s)) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
    _ ≤ (∑ s ∈ Finset.range d, (#(B_edge s) - 1)) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum fun s hs => hedge_bound s (Finset.mem_range.mp hs)) 1
    _ = (∑ s ∈ Finset.range d, #(B_half s)) + 1 := by
        rw [Finset.sum_congr rfl fun s hs => (hhalf_card s hs).symm]
    _ = #((Finset.range d).biUnion B_half) + 1 := by rw [Finset.card_biUnion hdisj]
    _ = #(insert (V_B.get (cadd i d)) ((Finset.range d).biUnion B_half)) :=
        (Finset.card_insert_of_notMem hend_not).symm
    _ ≤ #B_E := Finset.card_le_card hins_sub



/-! ### Stage 5: Main Contradiction (`weakly_convex_bound`) and Final Theorems -/

private lemma ccw_eq_zero_of_collinear {S : Set (ℝ × ℝ)} (hcol : Collinear ℝ S)
    {a b c : ℝ × ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : ccw a b c = 0 := by
  rw [collinear_iff_of_mem ha] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨tb, htb⟩ := hv b hb
  obtain ⟨tc, htc⟩ := hv c hc
  have hb1 : b.1 - a.1 = tb * v.1 := by
    have := congrArg Prod.fst htb; simp at this; linarith
  have hb2 : b.2 - a.2 = tb * v.2 := by
    have := congrArg Prod.snd htb; simp at this; linarith
  have hc1 : c.1 - a.1 = tc * v.1 := by
    have := congrArg Prod.fst htc; simp at this; linarith
  have hc2 : c.2 - a.2 = tc * v.2 := by
    have := congrArg Prod.snd htc; simp at this; linarith
  unfold ccw; rw [hb1, hb2, hc1, hc2]; ring

private lemma IsConvexPoly.not_mem_convexHull_pair {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    {i j k : Fin V.length} (hij : i ≠ j) (hik : i ≠ k) :
    V.get i ∉ convexHull ℝ ({V.get j, V.get k} : Set (ℝ × ℝ)) := by
  have hci := hV.convexIndependent
  rw [convexIndependent_iff_notMem_convexHull_sdiff] at hci
  have hinj := List.nodup_iff_injective_get.mp hV.nodup
  have hi_mem : V.get i ∈ (V.toFinset : Set (ℝ × ℝ)) := by simp
  have hj_mem : V.get j ∈ (V.toFinset : Set (ℝ × ℝ)) := by simp
  have hk_mem : V.get k ∈ (V.toFinset : Set (ℝ × ℝ)) := by simp
  intro hmem
  apply hci ⟨V.get i, hi_mem⟩ Set.univ
  refine convexHull_mono ?_ hmem
  intro x hx
  rcases hx with hxj | hxk
  · rw [hxj]
    exact ⟨⟨V.get j, hj_mem⟩, ⟨Set.mem_univ _, fun heq => hij (hinj (congrArg Subtype.val heq).symm)⟩, rfl⟩
  · rw [hxk]
    exact ⟨⟨V.get k, hk_mem⟩, ⟨Set.mem_univ _, fun heq => hik (hinj (congrArg Subtype.val heq).symm)⟩, rfl⟩

private lemma IsConvexPoly.ccw_three_verts_ne_zero {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    {i j k : Fin V.length} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ccw (V.get i) (V.get j) (V.get k) ≠ 0 := by
  intro h0
  have hinj := List.nodup_iff_injective_get.mp hV.nodup
  have hne_ij : V.get i ≠ V.get j := fun h => hij (hinj h)
  have hne_ik : V.get i ≠ V.get k := fun h => hik (hinj h)
  have hne_jk : V.get j ≠ V.get k := fun h => hjk (hinj h)
  set t := lineParam (V.get i) (V.get j) (V.get k)
  have hk_aff : V.get k = (1 - t) • V.get i + t • V.get j := eq_affine_of_ccw_zero hne_ij h0
  have ht0 : t ≠ 0 := by intro h; rw [h] at hk_aff; simp at hk_aff; exact hne_ik hk_aff.symm
  have ht1 : t ≠ 1 := by intro h; rw [h] at hk_aff; simp at hk_aff; exact hne_jk hk_aff.symm
  have hconv := fun (a b : ℝ × ℝ) => convex_convexHull ℝ ({a, b} : Set (ℝ × ℝ))
  by_cases hlt0 : t < 0
  · apply hV.not_mem_convexHull_pair hik hij
    have h1 : (0 : ℝ) < 1 - t := by linarith
    have h1ne : 1 - t ≠ 0 := ne_of_gt h1
    have heq : V.get i = (1 / (1 - t)) • V.get k + ((-t) / (1 - t)) • V.get j := by
      rw [hk_aff]; ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h1ne]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h1ne]; ring
    rw [heq]
    exact hconv (V.get k) (V.get j) (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp))
      (div_nonneg (by norm_num) (le_of_lt h1)) (div_nonneg (by linarith) (le_of_lt h1))
      (by rw [← add_div, div_eq_iff h1ne]; ring)
  · by_cases hlt1 : t < 1
    · apply hV.not_mem_convexHull_pair hik.symm hjk.symm
      rw [hk_aff]
      exact hconv (V.get i) (V.get j) (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp))
        (by linarith) (by linarith) (by ring)
    · apply hV.not_mem_convexHull_pair hij.symm hjk
      have htpos : (0 : ℝ) < t := by linarith
      have htne : t ≠ 0 := ne_of_gt htpos
      have heq : V.get j = ((t - 1) / t) • V.get i + (1 / t) • V.get k := by
        rw [hk_aff]; ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff htne]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff htne]; ring
      rw [heq]
      exact hconv (V.get i) (V.get k) (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp))
        (div_nonneg (by linarith) (le_of_lt htpos)) (div_nonneg (by norm_num) (le_of_lt htpos))
        (by rw [← add_div, div_eq_iff htne]; ring)

private lemma IsConvexPoly.ccw_cyclic_triple {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    {i j k : Fin V.length} (hij : 0 < cdist i j) (hjk : cdist i j < cdist i k) :
    (0 : ℝ) < ccw (V.get i) (V.get j) (V.get k) := by
  have hne_ij : i ≠ j := fun h => by subst h; rw [(cdist_eq_zero_iff i i).mpr rfl] at hij; omega
  have hne_ik : i ≠ k := fun h => by subst h; rw [(cdist_eq_zero_iff i i).mpr rfl] at hjk; omega
  have hne_jk : j ≠ k := fun h => by subst h; omega
  by_cases hd1 : cdist i j = 1
  · have hj_eq : j = cnext i := by rw [← cadd_cdist i j, hd1, cadd_one]
    rw [hj_eq]
    exact hV.pos i k hne_ik.symm (by rw [← hj_eq]; exact hne_jk.symm)
  · have hd2 : 2 ≤ cdist i j := by omega
    have hinj := List.nodup_iff_injective_get.mp hV.nodup
    have hneg : ∃ r : Fin V.length, ccw (V.get i) (V.get j) (V.get r) < (0 : ℝ) := by
      refine ⟨cnext i, ?_⟩
      rw [ccw_swap]
      have hne_cn : j ≠ cnext i := by
        intro h; subst h
        have : cdist i (cnext i) = 1 := by
          simpa only [← cadd_one] using cdist_cadd_of_lt i (by have := hV.len_ge; omega)
        omega
      have hpos := hV.pos i j hne_ij.symm hne_cn
      linarith
    have hnonneg : ∃ r : Fin V.length, (0 : ℝ) ≤ ccw (V.get i) (V.get j) (V.get r) :=
      ⟨i, by rw [ccw_self_outer]⟩
    obtain ⟨s0, len, hlen1, hlen_lt, hcont⟩ :=
      hV.neg_verts_contiguous (fun h => hne_ij (hinj h)) hneg hnonneg
    have hcn_in : cdist s0 (cnext i) < len := (hcont (cnext i)).mp (by
      rw [ccw_swap]
      have hne_cn : j ≠ cnext i := by
        intro h; subst h
        have : cdist i (cnext i) = 1 := by
          simpa only [← cadd_one] using cdist_cadd_of_lt i (by have := hV.len_ge; omega)
        omega
      linarith [hV.pos i j hne_ij.symm hne_cn])
    have hi_out : len ≤ cdist s0 i := by
      by_contra hlt; push Not at hlt
      have := (hcont i).mpr hlt; rw [ccw_self_outer] at this; exact lt_irrefl _ this
    have hs0_eq : s0 = cnext i := by
      by_contra hne
      have hpos_cn : 0 < cdist s0 (cnext i) :=
        Nat.pos_of_ne_zero (fun h => hne ((cdist_eq_zero_iff _ _).mp h).symm)
      have hprev_eq : cadd s0 (cdist s0 (cnext i) - 1) = i := by
        have h1 : cnext (cadd s0 (cdist s0 (cnext i) - 1)) = cnext i := by
          rw [← cadd_succ, Nat.sub_add_cancel hpos_cn, cadd_cdist]
        have := congrArg cprev h1; rwa [cprev_cnext, cprev_cnext] at this
      have hi_dist : cdist s0 i = cdist s0 (cnext i) - 1 := by
        conv_lhs => rw [← hprev_eq]
        exact cdist_cadd_of_lt s0 (lt_trans (Nat.sub_lt hpos_cn Nat.one_pos) (cdist_lt s0 (cnext i)))
      omega
    subst hs0_eq
    have hj_out : len ≤ cdist (cnext i) j := by
      by_contra hlt; push Not at hlt
      have := (hcont j).mpr hlt; rw [ccw_self_right] at this; exact lt_irrefl _ this
    have hdist_j : cdist (cnext i) j = cdist i j - 1 := by
      have htri := cdist_triangle_of_lt i (cnext i) j (by
        have : cdist i (cnext i) = 1 := by
          simpa only [← cadd_one] using cdist_cadd_of_lt i (by have := hV.len_ge; omega)
        omega)
      have : cdist i (cnext i) = 1 := by
        simpa only [← cadd_one] using cdist_cadd_of_lt i (by have := hV.len_ge; omega)
      omega
    have hdist_k : cdist (cnext i) k = cdist i k - 1 := by
      have htri := cdist_triangle_of_lt i (cnext i) k (by
        have : cdist i (cnext i) = 1 := by
          simpa only [← cadd_one] using cdist_cadd_of_lt i (by have := hV.len_ge; omega)
        omega)
      have : cdist i (cnext i) = 1 := by
        simpa only [← cadd_one] using cdist_cadd_of_lt i (by have := hV.len_ge; omega)
      omega
    have hk_nn : (0 : ℝ) ≤ ccw (V.get i) (V.get j) (V.get k) := by
      by_contra hlt; push Not at hlt
      have := (hcont k).mp hlt; omega
    exact lt_of_le_of_ne hk_nn (Ne.symm (hV.ccw_three_verts_ne_zero hne_ij hne_ik hne_jk))

private lemma IsConvexPoly.nonadj_pentagon {V_A : List (ℝ × ℝ)} (hVA : IsConvexPoly V_A)
    (a : ℕ) (ha : a + 9 < V_A.length) :
    let U : List (ℝ × ℝ) := [V_A.get ⟨a, by omega⟩, V_A.get ⟨a + 2, by omega⟩,
      V_A.get ⟨a + 4, by omega⟩, V_A.get ⟨a + 6, by omega⟩, V_A.get ⟨a + 8, by omega⟩]
    IsConvexPoly U ∧ (∀ p ∈ convPoly U, p ∈ bdryPoly V_A → p ∈ U) := by
  intro U
  let idx : Fin 5 → Fin V_A.length
    | ⟨0, _⟩ => ⟨a, by omega⟩
    | ⟨1, _⟩ => ⟨a + 2, by omega⟩
    | ⟨2, _⟩ => ⟨a + 4, by omega⟩
    | ⟨3, _⟩ => ⟨a + 6, by omega⟩
    | ⟨4, _⟩ => ⟨a + 8, by omega⟩
  have hU_get : ∀ t : Fin 5, U.get ⟨t.1, by simp [U]⟩ = V_A.get (idx t) := by
    intro t; fin_cases t <;> rfl
  have hU_poly : IsConvexPoly U := by
    refine isConvexPoly_of_all_triples_pos (by simp [U]) ?_
    intro i j k hij hjk hk
    simp only [U, List.length_cons, List.length_nil] at hk
    have h1 := hU_get ⟨i, by omega⟩
    have h2 := hU_get ⟨j, by omega⟩
    have h3 := hU_get ⟨k, by omega⟩
    have e1 : U.get ⟨i, by simp [U]; omega⟩ = V_A.get (idx ⟨i, by omega⟩) := h1
    have e2 : U.get ⟨j, by simp [U]; omega⟩ = V_A.get (idx ⟨j, by omega⟩) := h2
    have e3 : U.get ⟨k, by simp [U]; omega⟩ = V_A.get (idx ⟨k, by omega⟩) := h3
    rw [e1, e2, e3]
    have hval : ∀ t : Fin 5, (idx t).1 = a + 2 * t.1 := by intro t; fin_cases t <;> simp [idx]
    have hdist : ∀ s t : Fin 5, s.1 < t.1 → cdist (idx s) (idx t) = 2 * (t.1 - s.1) := by
      intro s t hst
      have hs := hval s; have ht := hval t
      have hadd : cadd (idx s) (2 * (t.1 - s.1)) = idx t := by
        ext; simp only [cadd, hs, ht]
        have : a + 2 * s.1 + 2 * (t.1 - s.1) = a + 2 * t.1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [← hadd, cdist_cadd_of_lt _ (by omega)]
    have hd1 : 0 < cdist (idx ⟨i, by omega⟩) (idx ⟨j, by omega⟩) := by
      rw [hdist ⟨i, by omega⟩ ⟨j, by omega⟩ (by show i < j; omega)]; simp; omega
    have hd2 : cdist (idx ⟨i, by omega⟩) (idx ⟨j, by omega⟩) <
        cdist (idx ⟨i, by omega⟩) (idx ⟨k, by omega⟩) := by
      rw [hdist ⟨i, by omega⟩ ⟨j, by omega⟩ (by show i < j; omega),
          hdist ⟨i, by omega⟩ ⟨k, by omega⟩ (by show i < k; omega)]; simp; omega
    exact hVA.ccw_cyclic_triple hd1 hd2
  refine ⟨hU_poly, ?_⟩
  intro p hpU hpbd
  obtain ⟨_, r, hr0⟩ := hpbd
  -- At most one vertex of U can have ccw (V_A[r]) (V_A[cnext r]) · = 0!
  have hval : ∀ t : Fin 5, (idx t).1 = a + 2 * t.1 := by intro t; fin_cases t <;> simp [idx]
  have hnot_two : ∀ s t : Fin 5, s ≠ t →
      ccw (V_A.get r) (V_A.get (cnext r)) (V_A.get (idx s)) = 0 →
      ccw (V_A.get r) (V_A.get (cnext r)) (V_A.get (idx t)) = 0 → False := by
    intro s t hst hs0 ht0
    have hsr : idx s = r ∨ idx s = cnext r := by
      by_contra h; push Not at h; exact ne_of_gt (hVA.pos r (idx s) h.1 h.2) hs0
    have htr : idx t = r ∨ idx t = cnext r := by
      by_contra h; push Not at h; exact ne_of_gt (hVA.pos r (idx t) h.1 h.2) ht0
    have hidx_ne : idx s ≠ idx t := by
      intro h; apply hst; ext
      have hv := congrArg Fin.val h; rw [hval s, hval t] at hv; omega
    have hadj : idx t = cnext (idx s) ∨ idx s = cnext (idx t) := by
      rcases hsr with h1 | h1 <;> rcases htr with h2 | h2
      · exact absurd (h1.trans h2.symm) hidx_ne
      · exact Or.inl (by rw [h2, h1])
      · exact Or.inr (by rw [h1, h2])
      · exact absurd (h1.trans h2.symm) hidx_ne
    have hcn_val : ∀ x : Fin V_A.length, x.1 + 1 < V_A.length → (cnext x).1 = x.1 + 1 := by
      intro x hx; simp [cnext, Nat.mod_eq_of_lt hx]
    rcases hadj with h | h
    · have hv := congrArg Fin.val h
      rw [hcn_val (idx s) (by rw [hval s]; have := s.2; omega), hval s, hval t] at hv; omega
    · have hv := congrArg Fin.val h
      rw [hcn_val (idx t) (by rw [hval t]; have := t.2; omega), hval s, hval t] at hv; omega
  by_cases hex : ∃ s : Fin 5, ccw (V_A.get r) (V_A.get (cnext r)) (V_A.get (idx s)) = 0
  · obtain ⟨s, hs0⟩ := hex
    have hv0_mem : V_A.get (idx s) ∈ U := by rw [← hU_get s]; exact List.get_mem _ _
    have heq := eq_of_ccw_zero_unique_vert hU_poly hv0_mem hpU hr0 hs0 (by
      intro v hv hvne
      obtain ⟨t', rfl⟩ := List.mem_iff_get.mp hv
      have hUlen : U.length = 5 := rfl
      let t : Fin 5 := ⟨t'.1, by have := t'.2; omega⟩
      have hvt : U.get t' = V_A.get (idx t) := hU_get t
      rw [hvt] at hvne ⊢
      have hts : t ≠ s := fun h => hvne (by rw [h])
      have hnn : (0 : ℝ) ≤ ccw (V_A.get r) (V_A.get (cnext r)) (V_A.get (idx t)) :=
        hVA.mem_convPoly_vert (idx t) r
      exact lt_of_le_of_ne hnn (fun h0 => hnot_two s t hts.symm hs0 h0.symm))
    rw [heq]; exact hv0_mem
  · exfalso
    push Not at hex
    rw [hU_poly.convPoly_eq_convexHull] at hpU
    have hsub : (U.toFinset : Set (ℝ × ℝ)) ⊆ {x | (0 : ℝ) < ccw (V_A.get r) (V_A.get (cnext r)) x} := by
      intro v hv
      simp only [Finset.mem_coe, List.mem_toFinset] at hv
      obtain ⟨t', rfl⟩ := List.mem_iff_get.mp hv
      have hUlen : U.length = 5 := rfl
      let t : Fin 5 := ⟨t'.1, by have := t'.2; omega⟩
      have hvt : U.get t' = V_A.get (idx t) := hU_get t
      rw [hvt]
      exact lt_of_le_of_ne (hVA.mem_convPoly_vert (idx t) r) (Ne.symm (hex t))
    have hpos : (0 : ℝ) < ccw (V_A.get r) (V_A.get (cnext r)) p :=
      convexHull_min hsub (convex_ccw_pos _ _) hpU
    linarith

/-- If a supporting line `a b` of `convPoly V` vanishes at `p ∈ convPoly V` and is strictly positive
    at some `q ∈ convPoly V`, then `p` lies on `bdryPoly V`. -/
private lemma mem_bdryPoly_of_supporting_line {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    {a b p q : ℝ × ℝ} (hp : p ∈ convPoly V) (_hq : q ∈ convPoly V)
    (hsupp : ∀ x ∈ convPoly V, (0 : ℝ) ≤ ccw a b x)
    (hp0 : ccw a b p = 0) (hq_pos : (0 : ℝ) < ccw a b q) :
    p ∈ bdryPoly V := by
  by_contra hnot
  have hp_int : p ∈ intPoly V := (IsConvexPoly.mem_convPoly_iff.mp hp).resolve_right hnot
  have hne : (Finset.univ : Finset (Fin V.length)).Nonempty :=
    ⟨⟨0, by have := hV.len_ge; omega⟩, Finset.mem_univ _⟩
  obtain ⟨j0, _, hj0_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin V.length => ccw (V.get j) (V.get (cnext j)) p) hne
  set δ := ccw (V.get j0) (V.get (cnext j0)) p
  have hδ : (0 : ℝ) < δ := hp_int j0
  set Mq := (∑ j : Fin V.length, |ccw (V.get j) (V.get (cnext j)) q|) + 1
  have hMq : (0 : ℝ) < Mq := by
    have hsum : (0 : ℝ) ≤ ∑ j : Fin V.length, |ccw (V.get j) (V.get (cnext j)) q| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  set ε := δ / (2 * Mq)
  have hε : (0 : ℝ) < ε := div_pos hδ (by linarith)
  let p' : ℝ × ℝ := (1 + ε) • p + (-ε) • q
  have hp'_conv : p' ∈ convPoly V := by
    intro j
    dsimp only [p']
    rw [ccw_affine_combo _ _ p q (1 + ε) (-ε) (by ring)]
    have hjp : δ ≤ ccw (V.get j) (V.get (cnext j)) p := hj0_min j (Finset.mem_univ j)
    have hjq : ccw (V.get j) (V.get (cnext j)) q ≤ Mq := by
      have h1 : ccw (V.get j) (V.get (cnext j)) q ≤ |ccw (V.get j) (V.get (cnext j)) q| :=
        le_abs_self _
      have h2 : |ccw (V.get j) (V.get (cnext j)) q| ≤
          ∑ r : Fin V.length, |ccw (V.get r) (V.get (cnext r)) q| :=
        Finset.single_le_sum (f := fun r : Fin V.length => |ccw (V.get r) (V.get (cnext r)) q|)
          (fun r _ => abs_nonneg _) (Finset.mem_univ j)
      dsimp only [Mq]; linarith
    have hεM : ε * Mq = δ / 2 := by
      dsimp only [ε]; field_simp [ne_of_gt hMq]
    nlinarith
  have hneg : ccw a b p' < (0 : ℝ) := by
    dsimp only [p']
    rw [ccw_affine_combo a b p q (1 + ε) (-ε) (by ring), hp0, mul_zero, zero_add]
    nlinarith
  have hge := hsupp p' hp'_conv
  linarith

/-- Any line through an interior point `u ∈ intPoly V` has a vertex of `V` strictly on its negative side. -/
private lemma exists_vert_neg_of_intPoly {V : List (ℝ × ℝ)} (hV : IsConvexPoly V)
    {u v : ℝ × ℝ} (hu : u ∈ intPoly V) (huv : u ≠ v) :
    ∃ r : Fin V.length, ccw u v (V.get r) < (0 : ℝ) := by
  by_contra hall
  push Not at hall
  have hne : (Finset.univ : Finset (Fin V.length)).Nonempty :=
    ⟨⟨0, by have := hV.len_ge; omega⟩, Finset.mem_univ _⟩
  obtain ⟨j0, _, hj0_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin V.length => ccw (V.get j) (V.get (cnext j)) u) hne
  set δ := ccw (V.get j0) (V.get (cnext j0)) u
  have hδ : (0 : ℝ) < δ := hu j0
  let n : ℝ × ℝ := (v.2 - u.2, -(v.1 - u.1))
  let w : ℝ × ℝ := u + n
  set Mw := (∑ j : Fin V.length, |ccw (V.get j) (V.get (cnext j)) w|) + 1
  have hMw : (0 : ℝ) < Mw := by
    have hsum : (0 : ℝ) ≤ ∑ j : Fin V.length, |ccw (V.get j) (V.get (cnext j)) w| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  set ε := δ / (2 * (δ + Mw))
  have hε : (0 : ℝ) < ε := div_pos hδ (by linarith)
  have hε_lt1 : ε < 1 := by
    dsimp only [ε]; rw [div_lt_one (by linarith)]; linarith
  let p' : ℝ × ℝ := (1 - ε) • u + ε • w
  have hp'_conv : p' ∈ convPoly V := by
    intro j
    dsimp only [p']
    rw [ccw_affine_combo _ _ u w (1 - ε) ε (by ring)]
    have hju : δ ≤ ccw (V.get j) (V.get (cnext j)) u := hj0_min j (Finset.mem_univ j)
    have hjw : -Mw ≤ ccw (V.get j) (V.get (cnext j)) w := by
      have h1 : -|ccw (V.get j) (V.get (cnext j)) w| ≤ ccw (V.get j) (V.get (cnext j)) w :=
        neg_abs_le _
      have h2 : |ccw (V.get j) (V.get (cnext j)) w| ≤
          ∑ r : Fin V.length, |ccw (V.get r) (V.get (cnext r)) w| :=
        Finset.single_le_sum (f := fun r : Fin V.length => |ccw (V.get r) (V.get (cnext r)) w|)
          (fun r _ => abs_nonneg _) (Finset.mem_univ j)
      dsimp only [Mw]; linarith
    have hεM : ε * (δ + Mw) = δ / 2 := by
      dsimp only [ε]; field_simp [show δ + Mw ≠ 0 by linarith]
    nlinarith
  have hp'_neg : ccw u v p' < (0 : ℝ) := by
    dsimp only [p']
    rw [ccw_affine_combo u v u w (1 - ε) ε (by ring), ccw_self_outer, mul_zero, zero_add]
    have hcw : ccw u v w = -((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2) := by
      dsimp only [w, n]; unfold ccw; simp only [Prod.fst_add, Prod.snd_add]; ring
    rw [hcw]
    have hd := distSq_pos huv
    nlinarith
  rw [hV.convPoly_eq_convexHull] at hp'_conv
  have hsub : (V.toFinset : Set (ℝ × ℝ)) ⊆ {x | (0 : ℝ) ≤ ccw u v x} := by
    intro x hx
    simp only [Finset.mem_coe, List.mem_toFinset] at hx
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hx
    exact hall r
  have hp'_nn : (0 : ℝ) ≤ ccw u v p' := convexHull_min hsub (convex_ccw_nonneg u v) hp'_conv
  linarith

/-- Main geometric contradiction: for `k ≥ 3`, if `P` has no `k` collinear points and no empty
    pentagon, then no strictly convex polygon with vertices in `P` can have `≥ 10 * k^5` points
    of `P` on its boundary. -/
private lemma weakly_convex_bound {k : ℕ} (hk : 3 ≤ k) {P : Finset (ℝ × ℝ)}
    (hcol : ¬ HasCollinear k P) (hno5 : ¬ HasEmptyPentagon P)
    {V0 : List (ℝ × ℝ)} (hV0 : IsConvexPoly V0) (hV0_sub : ∀ v ∈ V0, v ∈ P)
    (hV0_bdry : 10 * k ^ 5 ≤ #(P.filter (fun p => p ∈ bdryPoly V0))) : False := by
  set M := 10 * k ^ 5
  -- Step 1: Choose V_A minimizing #(P ∩ convPoly V_A) among valid polygons with M ≤ #A
  let Good : ℕ → Prop := fun n =>
    ∃ V : List (ℝ × ℝ), IsConvexPoly V ∧ (∀ v ∈ V, v ∈ P) ∧
      M ≤ #(P.filter (fun p => p ∈ bdryPoly V)) ∧
      #(P.filter (fun p => p ∈ convPoly V)) = n
  have hGood_ex : ∃ n, Good n := ⟨#(P.filter (fun p => p ∈ convPoly V0)), V0, hV0, hV0_sub, hV0_bdry, rfl⟩
  let n_min := Nat.find hGood_ex
  obtain ⟨V_A, hVA, hVA_sub, hA_card, hVA_conv_card⟩ := Nat.find_spec hGood_ex
  have hmin : ∀ V' : List (ℝ × ℝ), IsConvexPoly V' → (∀ v ∈ V', v ∈ P) →
      #(P.filter (fun p => p ∈ convPoly V')) < #(P.filter (fun p => p ∈ convPoly V_A)) →
      #(P.filter (fun p => p ∈ bdryPoly V')) < M := by
    intro V' hV' hV'sub hlt
    by_contra hge; push Not at hge
    have hlt' : #(P.filter (fun p => p ∈ convPoly V')) < n_min := by omega
    exact Nat.find_min hGood_ex hlt' ⟨V', hV', hV'sub, hge, rfl⟩
  set A : Finset (ℝ × ℝ) := P.filter (fun p => p ∈ bdryPoly V_A)
  let B : Finset (ℝ × ℝ) := P.filter (fun p => p ∈ intPoly V_A)
  have hVA_len : 10 * k ^ 4 ≤ V_A.length := by
    have hle : #A ≤ V_A.length * k := hVA.bdry_card_le hcol
    have hk_pos : 0 < k := by omega
    have hM_eq : M = 10 * k ^ 4 * k := by dsimp only [M]; ring
    have : 10 * k ^ 4 * k ≤ V_A.length * k := by omega
    exact Nat.le_of_mul_le_mul_right this hk_pos
  have hVA20 : 20 ≤ V_A.length := by
    have hk4 : 81 ≤ k ^ 4 := by
      have h1 : 3 ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left hk 4
      norm_num at h1; exact h1
    omega
  have hVA4 : 4 ≤ V_A.length := by omega
  -- Step 2: Rule out Collinear B (covers #B ≤ 1 AND collinear #B ≥ 2!)
  have hB_not_col : ¬ Collinear ℝ (B : Set (ℝ × ℝ)) := by
    intro hBcol
    by_cases hB1 : #B ≤ 1
    · -- Two disjoint non-adjacent 5-gons U1, U2 in V_A; at least one misses B completely!
      obtain ⟨hU1, hU1_bd⟩ := hVA.nonadj_pentagon 0 (by omega)
      obtain ⟨hU2, hU2_bd⟩ := hVA.nonadj_pentagon 10 (by omega)
      let U1 : List (ℝ × ℝ) := [V_A.get ⟨0, by omega⟩, V_A.get ⟨2, by omega⟩,
        V_A.get ⟨4, by omega⟩, V_A.get ⟨6, by omega⟩, V_A.get ⟨8, by omega⟩]
      let U2 : List (ℝ × ℝ) := [V_A.get ⟨10, by omega⟩, V_A.get ⟨12, by omega⟩,
        V_A.get ⟨14, by omega⟩, V_A.get ⟨16, by omega⟩, V_A.get ⟨18, by omega⟩]
      -- Separating diagonal V_A[9] → V_A[19] shows convPoly U1 ∩ convPoly U2 = ∅!
      let i9 : Fin V_A.length := ⟨9, by omega⟩
      let i19 : Fin V_A.length := ⟨19, by omega⟩
      have hsep1 : ∀ x ∈ convPoly U1, (0 : ℝ) < ccw (V_A.get i9) (V_A.get i19) x := by
        intro x hx
        rw [hU1.convPoly_eq_convexHull] at hx
        refine convexHull_min ?_ (convex_ccw_pos _ _) hx
        intro v hv
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv
        have hpos_j : ∀ (j : ℕ) (hj : j < 9), (0 : ℝ) < ccw (V_A.get i9) (V_A.get i19) (V_A.get ⟨j, by omega⟩) := by
          intro j hj
          have hd1 : cdist i9 i19 = 10 := by
            have : cadd i9 10 = i19 := by ext; simp [cadd, i9, i19, Nat.mod_eq_of_lt (by omega : 19 < V_A.length)]
            rw [← this, cdist_cadd_of_lt i9 (by omega)]
          have hd2 : cdist i9 ⟨j, by omega⟩ = V_A.length - 9 + j := by
            have : cadd i9 (V_A.length - 9 + j) = ⟨j, by omega⟩ := by
              ext; simp only [cadd, i9]
              have heq : 9 + (V_A.length - 9 + j) = j + V_A.length := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [← this, cdist_cadd_of_lt i9 (by omega)]
          exact hVA.ccw_cyclic_triple (by omega) (by omega)
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact hpos_j 0 (by omega)
        · exact hpos_j 2 (by omega)
        · exact hpos_j 4 (by omega)
        · exact hpos_j 6 (by omega)
        · exact hpos_j 8 (by omega)
      have hsep2 : ∀ x ∈ convPoly U2, ccw (V_A.get i9) (V_A.get i19) x < (0 : ℝ) := by
        intro x hx
        rw [hU2.convPoly_eq_convexHull] at hx
        refine convexHull_min ?_ (convex_ccw_neg _ _) hx
        intro v hv
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv
        have hneg_j : ∀ (j : ℕ) (hj1 : 9 < j) (hj2 : j < 19), ccw (V_A.get i9) (V_A.get i19) (V_A.get ⟨j, by omega⟩) < (0 : ℝ) := by
          intro j hj1 hj2
          rw [ccw_swap]
          have hd1 : cdist i9 ⟨j, by omega⟩ = j - 9 := by
            have : cadd i9 (j - 9) = ⟨j, by omega⟩ := by
              ext; simp only [cadd, i9]
              have heq : 9 + (j - 9) = j := by omega
              rw [heq, Nat.mod_eq_of_lt (by omega)]
            rw [← this, cdist_cadd_of_lt i9 (by omega)]
          have hd2 : cdist i9 i19 = 10 := by
            have : cadd i9 10 = i19 := by ext; simp [cadd, i9, i19, Nat.mod_eq_of_lt (by omega : 19 < V_A.length)]
            rw [← this, cdist_cadd_of_lt i9 (by omega)]
          linarith [hVA.ccw_cyclic_triple (i := i9) (j := ⟨j, by omega⟩) (k := i19) (by omega) (by omega)]
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact hneg_j 10 (by omega) (by omega)
        · exact hneg_j 12 (by omega) (by omega)
        · exact hneg_j 14 (by omega) (by omega)
        · exact hneg_j 16 (by omega) (by omega)
        · exact hneg_j 18 (by omega) (by omega)
      -- At least one of U1, U2 has no points of B in its convPoly!
      have hmiss : (∀ b ∈ B, b ∉ convPoly U1) ∨ (∀ b ∈ B, b ∉ convPoly U2) := by
        by_contra hboth; push Not at hboth
        obtain ⟨⟨b1, hb1B, hb1U1⟩, ⟨b2, hb2B, hb2U2⟩⟩ := hboth
        have hne12 : b1 ≠ b2 := by
          intro h; subst h; linarith [hsep1 b1 hb1U1, hsep2 b1 hb2U2]
        have h2 : 2 ≤ #B := by
          have hsub : ({b1, b2} : Finset (ℝ × ℝ)) ⊆ B := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair hne12] at hc
        omega
      rcases hmiss with hmiss1 | hmiss2
      · apply hno5
        refine hasEmptyPentagon_of_isConvexPoly hU1 rfl ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact hVA_sub _ (List.get_mem _ _)
        · intro p hpP hpU1
          have hp_convVA : p ∈ convPoly V_A := by
            rw [hU1.convPoly_eq_convexHull] at hpU1
            refine convexHull_min ?_ (convex_convPoly V_A) hpU1
            intro v hv
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact hVA.mem_convPoly_vert _
          have hp_not_int : p ∉ intPoly V_A := fun hint =>
            hmiss1 p (Finset.mem_filter.mpr ⟨hpP, hint⟩) hpU1
          exact hU1_bd p hpU1 ((IsConvexPoly.mem_convPoly_iff.mp hp_convVA).resolve_left hp_not_int)
      · apply hno5
        refine hasEmptyPentagon_of_isConvexPoly hU2 rfl ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact hVA_sub _ (List.get_mem _ _)
        · intro p hpP hpU2
          have hp_convVA : p ∈ convPoly V_A := by
            rw [hU2.convPoly_eq_convexHull] at hpU2
            refine convexHull_min ?_ (convex_convPoly V_A) hpU2
            intro v hv
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact hVA.mem_convPoly_vert _
          have hp_not_int : p ∉ intPoly V_A := fun hint =>
            hmiss2 p (Finset.mem_filter.mpr ⟨hpP, hint⟩) hpU2
          exact hU2_bd p hpU2 ((IsConvexPoly.mem_convPoly_iff.mp hp_convVA).resolve_left hp_not_int)
    · -- 2 ≤ #B and B collinear: apply Super-Lemma to BOTH sides of line(u0, v0)!
      have hB2 : 2 ≤ #B := by omega
      obtain ⟨u0, hu0B, v0, hv0B, huv0⟩ := Finset.one_lt_card.mp (by omega : 1 < #B)
      have hu0_mem := Finset.mem_filter.mp hu0B
      have hv0_mem := Finset.mem_filter.mp hv0B
      have hB_zero : ∀ b ∈ P, b ∈ intPoly V_A → ccw u0 v0 b = 0 := fun b hb hint =>
        ccw_eq_zero_of_collinear hBcol hu0B hv0B (Finset.mem_filter.mpr ⟨hb, hint⟩)
      obtain ⟨j1, hj1⟩ := outer_cap_collinear hno5 hVA hVA4 hVA_sub
        hu0_mem.1 hv0_mem.1 huv0 hu0_mem.2 hv0_mem.2 (fun b hb hint => by rw [hB_zero b hb hint])
      obtain ⟨j2, hj2⟩ := outer_cap_collinear hno5 hVA hVA4 hVA_sub
        hv0_mem.1 hu0_mem.1 huv0.symm hv0_mem.2 hu0_mem.2 (fun b hb hint => by
          rw [ccw_swap_first, hB_zero b hb hint, neg_zero])
      have hAcov : A ⊆ P.filter (fun p => ccw (V_A.get j1) (V_A.get (cnext j1)) p = 0) ∪
          (P.filter (fun p => ccw (V_A.get j2) (V_A.get (cnext j2)) p = 0) ∪
           P.filter (fun p => ccw u0 v0 p = 0)) := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases lt_trichotomy (ccw u0 v0 a) 0 with hlt | heq | hgt
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha.1, hj1 a ha.1 ha.2 hlt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha.1, heq⟩))
        · have hneg : ccw v0 u0 a < 0 := by rw [ccw_swap_first]; linarith
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha.1, hj2 a ha.1 ha.2 hneg⟩))
      have hA_le : #A ≤ 3 * k := by
        have h1 := card_line_lt hcol (hVA.edge_ne j1)
        have h2 := card_line_lt hcol (hVA.edge_ne j2)
        have h3 := card_line_lt hcol huv0
        have hc := Finset.card_le_card hAcov
        have hu1 := Finset.card_union_le (P.filter (fun p => ccw (V_A.get j1) (V_A.get (cnext j1)) p = 0))
          (P.filter (fun p => ccw (V_A.get j2) (V_A.get (cnext j2)) p = 0) ∪ P.filter (fun p => ccw u0 v0 p = 0))
        have hu2 := Finset.card_union_le (P.filter (fun p => ccw (V_A.get j2) (V_A.get (cnext j2)) p = 0))
          (P.filter (fun p => ccw u0 v0 p = 0))
        omega
      have hk5 : 3 * k < 10 * k ^ 5 := by
        have h1 : k ≤ k ^ 5 := Nat.le_self_pow (by omega) k
        omega
      omega
  -- Step 3: Build inner convex hull V_B = hullVerts B and prove 10 * k^4 ≤ V_B.length
  obtain ⟨V_B, hVB, hVB_inB, hVB_hullB⟩ := exists_convexPoly_hull hB_not_col
  have hVB_sub : ∀ w ∈ V_B, w ∈ P ∧ w ∈ intPoly V_A := fun w hw =>
    Finset.mem_filter.mp (hVB_inB w hw)
  have hVB_hull : ∀ b ∈ P, b ∈ intPoly V_A → b ∈ convPoly V_B := fun b hb hint =>
    hVB_hullB b (Finset.mem_filter.mpr ⟨hb, hint⟩)
  have hVB_conv_int : convPoly V_B ⊆ intPoly V_A := by
    rw [hVB.convPoly_eq_convexHull]
    refine convexHull_min ?_ (convex_intPoly V_A)
    intro w hw; simp only [Finset.mem_coe, List.mem_toFinset] at hw
    exact (hVB_sub w hw).2
  -- Super-Lemma gives an edge f(m) of V_A for each edge m of V_B!
  have hf_ex : ∀ m : Fin V_B.length, ∃ j : Fin V_A.length,
      ∀ a ∈ P, a ∈ bdryPoly V_A → ccw (V_B.get m) (V_B.get (cnext m)) a < (0 : ℝ) →
        ccw (V_A.get j) (V_A.get (cnext j)) a = 0 := fun m =>
    outer_cap_collinear hno5 hVA hVA4 hVA_sub
      (hVB_sub _ (List.get_mem _ _)).1 (hVB_sub _ (List.get_mem _ _)).1
      (hVB.edge_ne m) (hVB_sub _ (List.get_mem _ _)).2 (hVB_sub _ (List.get_mem _ _)).2
      (fun b hb hint => hVB_hull b hb hint m)
  let f : Fin V_B.length → Fin V_A.length := fun m => (hf_ex m).choose
  have hf_spec : ∀ m a, a ∈ P → a ∈ bdryPoly V_A →
      ccw (V_B.get m) (V_B.get (cnext m)) a < (0 : ℝ) →
      ccw (V_A.get (f m)) (V_A.get (cnext (f m))) a = 0 := fun m => (hf_ex m).choose_spec
  let t := V_B.length
  have ht_ge : 10 * k ^ 4 ≤ t := by
    have hAcov : A ⊆ (Finset.univ : Finset (Fin V_B.length)).biUnion fun m =>
        P.filter fun p => ccw (V_A.get (f m)) (V_A.get (cnext (f m))) p = 0 := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have ha_not : a ∉ convPoly V_B := fun h =>
        IsConvexPoly.not_mem_bdryPoly_of_intPoly (hVB_conv_int h) ha.2
      have hex_m : ∃ m : Fin V_B.length, ccw (V_B.get m) (V_B.get (cnext m)) a < (0 : ℝ) := by
        by_contra h; push Not at h; exact ha_not h
      obtain ⟨m, hm⟩ := hex_m
      rw [Finset.mem_biUnion]
      exact ⟨m, Finset.mem_univ m, Finset.mem_filter.mpr ⟨ha.1, hf_spec m a ha.1 ha.2 hm⟩⟩
    have hle : #A ≤ t * k := calc
      #A ≤ #((Finset.univ : Finset (Fin V_B.length)).biUnion fun m =>
              P.filter fun p => ccw (V_A.get (f m)) (V_A.get (cnext (f m))) p = 0) :=
            Finset.card_le_card hAcov
      _ ≤ ∑ m : Fin V_B.length, #(P.filter fun p => ccw (V_A.get (f m)) (V_A.get (cnext (f m))) p = 0) :=
            Finset.card_biUnion_le
      _ ≤ ∑ _m : Fin V_B.length, k :=
            Finset.sum_le_sum fun m _ => le_of_lt (card_line_lt hcol (hVA.edge_ne (f m)))
      _ = t * k := by simp [t]
    have hM_eq : M = 10 * k ^ 4 * k := by dsimp only [M]; ring
    have : 10 * k ^ 4 * k ≤ t * k := by omega
    exact Nat.le_of_mul_le_mul_right this (by omega)
  -- Step 4: Arc Minimality! For any i : Fin t and 1 ≤ d < t, #(B_arc i d) < #(A_arc i d)
  let A_arc : Fin V_B.length → ℕ → Finset (ℝ × ℝ) := fun i d =>
    A.filter fun a => ∃ s < d, ccw (V_B.get (cadd i s)) (V_B.get (cnext (cadd i s))) a < (0 : ℝ)
  let B_arc : Fin V_B.length → ℕ → Finset (ℝ × ℝ) := fun i d =>
    (Finset.range d).biUnion fun s =>
      P.filter fun q => q ∈ convPoly V_B ∧
        ccw (V_B.get (cadd i s)) (V_B.get (cnext (cadd i s))) q = 0
  have harc_min : ∀ (i : Fin V_B.length) (d : ℕ), 1 ≤ d → d < t →
      #(B_arc i d) < #(A_arc i d) := by
    intro i d hd1 hdt
    let S_E : Finset (ℝ × ℝ) :=
      (P.filter fun p => p ∈ convPoly V_A).filter fun p =>
        ∀ s < d, (0 : ℝ) ≤ ccw (V_B.get (cadd i s)) (V_B.get (cnext (cadd i s))) p
    have hB_sub_SE : B ⊆ S_E := by
      intro b hb
      rw [Finset.mem_filter] at hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb.1, IsConvexPoly.intPoly_subset_convPoly hb.2⟩,
        fun s _ => hVB_hull b hb.1 hb.2 (cadd i s)⟩
    have hSE_not_col : ¬ Collinear ℝ (S_E : Set (ℝ × ℝ)) := fun hc =>
      hB_not_col (hc.subset (Finset.coe_subset.mpr hB_sub_SE))
    obtain ⟨V', hV', hV'_inSE, hSE_convV'⟩ := exists_convexPoly_hull hSE_not_col
    have hV'_subP : ∀ v ∈ V', v ∈ P := fun v hv =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hV'_inSE v hv)).1).1
    have hconvV'_subVA : convPoly V' ⊆ convPoly V_A := by
      rw [hV'.convPoly_eq_convexHull]
      refine convexHull_min ?_ (convex_convPoly V_A)
      intro v hv; simp only [Finset.mem_coe, List.mem_toFinset] at hv
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hV'_inSE v hv)).1).2
    have hconvV'_supp : ∀ s < d, ∀ x ∈ convPoly V',
        (0 : ℝ) ≤ ccw (V_B.get (cadd i s)) (V_B.get (cnext (cadd i s))) x := by
      intro s hs x hx
      rw [hV'.convPoly_eq_convexHull] at hx
      refine convexHull_min ?_ (convex_ccw_nonneg _ _) hx
      intro v hv; simp only [Finset.mem_coe, List.mem_toFinset] at hv
      exact (Finset.mem_filter.mp (hV'_inSE v hv)).2 s hs
    -- Strict decrease: some vertex of V_A lies on negative side of edge i of V_B, so ∉ convPoly V'
    have hstrict : #(P.filter fun p => p ∈ convPoly V') < #(P.filter fun p => p ∈ convPoly V_A) := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun p hp => ?_, ?_⟩
      · rw [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, hconvV'_subVA hp.2⟩
      · intro heq
        obtain ⟨r, hr_neg⟩ := exists_vert_neg_of_intPoly hVA (hVB_sub _ (List.get_mem _ _)).2 (hVB.edge_ne i)
        have hr_inVA : V_A.get r ∈ P.filter (fun p => p ∈ convPoly V_A) :=
          Finset.mem_filter.mpr ⟨hVA_sub _ (List.get_mem _ _), hVA.mem_convPoly_vert r⟩
        rw [← heq, Finset.mem_filter] at hr_inVA
        have hnn := hconvV'_supp 0 hd1 (V_A.get r) hr_inVA.2
        rw [cadd_zero] at hnn
        linarith
    have hV'_bdry_lt : #(P.filter fun p => p ∈ bdryPoly V') < M := hmin V' hV' hV'_subP hstrict
    -- Show (A \ A_arc i d) ∪ B_arc i d ⊆ P.filter (· ∈ bdryPoly V')
    have hdisj : Disjoint (A \ A_arc i d) (B_arc i d) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxA := (Finset.mem_sdiff.mp hx1).1
      rw [Finset.mem_filter] at hxA
      rw [Finset.mem_biUnion] at hx2
      obtain ⟨_, _, hq⟩ := hx2
      rw [Finset.mem_filter] at hq
      exact IsConvexPoly.not_mem_bdryPoly_of_intPoly (hVB_conv_int hq.2.1) hxA.2
    have hunion_sub : (A \ A_arc i d) ∪ B_arc i d ⊆ P.filter (fun p => p ∈ bdryPoly V') := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · rw [Finset.mem_sdiff] at hxA
        have hxA_mem := Finset.mem_filter.mp hxA.1
        have hx_nn : ∀ s < d, (0 : ℝ) ≤ ccw (V_B.get (cadd i s)) (V_B.get (cnext (cadd i s))) x := by
          intro s hs; by_contra hlt; push Not at hlt
          exact hxA.2 (Finset.mem_filter.mpr ⟨hxA.1, s, hs, hlt⟩)
        have hx_SE : x ∈ S_E := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hxA_mem.1, hxA_mem.2.1⟩, hx_nn⟩
        have hx_convV' : x ∈ convPoly V' := hSE_convV' x hx_SE
        obtain ⟨_, r, hr0⟩ := hxA_mem.2
        have hq_convV' : V_B.get i ∈ convPoly V' :=
          hSE_convV' _ (hB_sub_SE (hVB_inB _ (List.get_mem _ _)))
        have hx_bdV' : x ∈ bdryPoly V' := mem_bdryPoly_of_supporting_line hV' hx_convV' hq_convV'
          (fun y hy => hconvV'_subVA hy r) hr0 ((hVB_sub _ (List.get_mem _ _)).2 r)
        exact Finset.mem_filter.mpr ⟨hxA_mem.1, hx_bdV'⟩
      · rw [Finset.mem_biUnion] at hxB
        obtain ⟨s, hs, hq⟩ := hxB
        rw [Finset.mem_range] at hs
        rw [Finset.mem_filter] at hq
        have hx_SE : x ∈ S_E := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hq.1, IsConvexPoly.intPoly_subset_convPoly (hVB_conv_int hq.2.1)⟩,
           fun s' _ => hq.2.1 (cadd i s')⟩
        have hx_convV' : x ∈ convPoly V' := hSE_convV' x hx_SE
        let m := cadd i s
        let z := V_B.get (cnext (cnext m))
        have hz_convV' : z ∈ convPoly V' := hSE_convV' z (hB_sub_SE (hVB_inB z (List.get_mem _ _)))
        have hz_pos : (0 : ℝ) < ccw (V_B.get m) (V_B.get (cnext m)) z := by
          have h1 : cnext (cnext m) ≠ m := by
            intro h; have := congrArg cprev h; rw [cprev_cnext] at this
            exact cnext_ne_cprev hVB.len_ge m this
          have h2 : cnext (cnext m) ≠ cnext m := cnext_ne_self (by have := hVB.len_ge; omega) (cnext m)
          exact hVB.pos m (cnext (cnext m)) h1 h2
        have hx_bdV' : x ∈ bdryPoly V' := mem_bdryPoly_of_supporting_line hV' hx_convV' hz_convV'
          (hconvV'_supp s hs) hq.2.2 hz_pos
        exact Finset.mem_filter.mpr ⟨hq.1, hx_bdV'⟩
    have hcard_le := Finset.card_le_card hunion_sub
    have hA_arc_sub : A_arc i d ⊆ A := Finset.filter_subset _ A
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hA_arc_sub] at hcard_le
    have hA_arc_le : #(A_arc i d) ≤ #A := Finset.card_le_card hA_arc_sub
    omega
  -- Step 5: f is not constant; find adjacent maximal runs E = [i0, i0+d) (f0) and E' = [i1, i1+d') (f1 ≠ f0)
  have hf_not_const : ∃ m1 m2 : Fin V_B.length, f m1 ≠ f m2 := by
    by_contra hconst; push Not at hconst
    let m0 : Fin V_B.length := ⟨0, by have := hVB.len_ge; omega⟩
    have hAcov : A ⊆ P.filter fun p => ccw (V_A.get (f m0)) (V_A.get (cnext (f m0))) p = 0 := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have ha_not : a ∉ convPoly V_B := fun h =>
        IsConvexPoly.not_mem_bdryPoly_of_intPoly (hVB_conv_int h) ha.2
      have hex_m : ∃ m : Fin V_B.length, ccw (V_B.get m) (V_B.get (cnext m)) a < (0 : ℝ) := by
        by_contra h; push Not at h; exact ha_not h
      obtain ⟨m, hm⟩ := hex_m
      have heq := hf_spec m a ha.1 ha.2 hm
      rw [hconst m m0] at heq
      exact Finset.mem_filter.mpr ⟨ha.1, heq⟩
    have hle := Finset.card_le_card hAcov
    have hlt := card_line_lt hcol (hVA.edge_ne (f m0))
    have hk5 : k < 10 * k ^ 5 := by
      have : k ≤ k ^ 5 := Nat.le_self_pow (by omega) k; omega
    omega
  obtain ⟨m1, m2, hm12⟩ := hf_not_const
  -- Find i0 with f (cprev i0) ≠ f i0
  have hex_i0 : ∃ i0 : Fin V_B.length, f (cprev i0) ≠ f i0 := by
    let S := (Finset.range t).filter fun s => f (cadd m1 s) ≠ f m1
    have hSne : S.Nonempty := ⟨cdist m1 m2, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (cdist_lt m1 m2), by rw [cadd_cdist]; exact hm12.symm⟩⟩
    obtain ⟨s, hsS, hsmin⟩ := Finset.exists_min_image S id hSne
    rw [Finset.mem_filter, Finset.mem_range] at hsS
    have hs_pos : 1 ≤ s := by
      by_contra h0; have hs0 : s = 0 := by omega
      rw [hs0, cadd_zero] at hsS; exact hsS.2 rfl
    refine ⟨cadd m1 s, ?_⟩
    have hprev : cprev (cadd m1 s) = cadd m1 (s - 1) := by
      have h : s = (s - 1) + 1 := by omega
      conv_lhs => rw [h]; exact cprev_cadd_succ m1 (s - 1)
    rw [hprev]
    have hprev_eq : f (cadd m1 (s - 1)) = f m1 := by
      by_contra hne
      have hmem : s - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have := hsmin (s - 1) hmem; dsimp only [id] at this; omega
    rw [hprev_eq]; exact hsS.2.symm
  obtain ⟨i0, hi0_prev⟩ := hex_i0
  set f0 := f i0
  -- Find maximal run length d from i0
  let Sd := (Finset.range t).filter fun s => f (cadd i0 s) ≠ f0
  have hSd_ne : Sd.Nonempty := ⟨t - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hVB.len_ge; omega), by
      have : cadd i0 (t - 1) = cprev i0 := by
        rw [← cdist_self_cprev (by have := hVB.len_ge; omega) i0, cadd_cdist]
      rw [this]; exact hi0_prev⟩⟩
  obtain ⟨d, hdSd, hd_min⟩ := Finset.exists_min_image Sd id hSd_ne
  rw [Finset.mem_filter, Finset.mem_range] at hdSd
  have hd_pos : 1 ≤ d := by
    by_contra h0; have h0' : d = 0 := by omega
    rw [h0', cadd_zero] at hdSd; exact hdSd.2 rfl
  have hd_const : ∀ s < d, f (cadd i0 s) = f0 := by
    intro s hs; by_contra hne
    have hmem : s ∈ Sd := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
    have := hd_min s hmem; dsimp only [id] at this; omega
  set i1 := cadd i0 d
  set f1 := f i1
  have hf01 : f0 ≠ f1 := hdSd.2.symm
  -- Find maximal run length d' from i1
  let Sd' := (Finset.range t).filter fun s => f (cadd i1 s) ≠ f1
  have hSd'_ne : Sd'.Nonempty := ⟨cdist i1 i0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (cdist_lt i1 i0), by rw [cadd_cdist]; exact hf01⟩⟩
  obtain ⟨d', hd'Sd, hd'_min⟩ := Finset.exists_min_image Sd' id hSd'_ne
  rw [Finset.mem_filter, Finset.mem_range] at hd'Sd
  have hd'_pos : 1 ≤ d' := by
    by_contra h0; have h0' : d' = 0 := by omega
    rw [h0', cadd_zero] at hd'Sd; exact hd'Sd.2 rfl
  have hd'_const : ∀ s < d', f (cadd i1 s) = f1 := by
    intro s hs; by_contra hne
    have hmem : s ∈ Sd' := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
    have := hd'_min s hmem; dsimp only [id] at this; omega
  -- Bound #A_arc i0 d < k and d + 1 ≤ #B_arc i0 d (hence d < k), same for d'
  have hAE_edge : ∀ a ∈ A_arc i0 d, ccw (V_A.get f0) (V_A.get (cnext f0)) a = 0 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨haA, s, hs, hneg⟩ := ha
    rw [Finset.mem_filter] at haA
    have := hf_spec (cadd i0 s) a haA.1 haA.2 hneg
    rwa [hd_const s hs] at this
  have hAE_lt : #(A_arc i0 d) < k := by
    have hsub : A_arc i0 d ⊆ P.filter fun p => ccw (V_A.get f0) (V_A.get (cnext f0)) p = 0 := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, hAE_edge a ha⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (card_line_lt hcol (hVA.edge_ne f0))
  have hAE'_edge : ∀ a ∈ A_arc i1 d', ccw (V_A.get f1) (V_A.get (cnext f1)) a = 0 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨haA, s, hs, hneg⟩ := ha
    rw [Finset.mem_filter] at haA
    have := hf_spec (cadd i1 s) a haA.1 haA.2 hneg
    rwa [hd'_const s hs] at this
  have hAE'_lt : #(A_arc i1 d') < k := by
    have hsub : A_arc i1 d' ⊆ P.filter fun p => ccw (V_A.get f1) (V_A.get (cnext f1)) p = 0 := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, hAE'_edge a ha⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (card_line_lt hcol (hVA.edge_ne f1))
  have hBE_ge : d + 1 ≤ #(B_arc i0 d) := by
    let verts := (Finset.range (d + 1)).image fun s => V_B.get (cadd i0 s)
    have hsub : verts ⊆ B_arc i0 d := by
      intro v hv
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_range] at hs
      rw [Finset.mem_biUnion]
      by_cases hsd : s < d
      · exact ⟨s, Finset.mem_range.mpr hsd, Finset.mem_filter.mpr
          ⟨(hVB_sub _ (List.get_mem _ _)).1, hVB.mem_convPoly_vert _, ccw_self_outer _ _⟩⟩
      · have hseq : s = d := by omega
        rw [hseq]
        refine ⟨d - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr
          ⟨(hVB_sub _ (List.get_mem _ _)).1, hVB.mem_convPoly_vert _, ?_⟩⟩
        have : cnext (cadd i0 (d - 1)) = cadd i0 d := by rw [← cadd_succ, Nat.sub_add_cancel hd_pos]
        rw [this, ccw_self_right]
    have hcard_v : #verts = d + 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro s1 hs1 s2 hs2 heq
        rw [Finset.mem_coe, Finset.mem_range] at hs1 hs2
        have hinj := List.nodup_iff_injective_get.mp hVB.nodup
        exact cadd_inj_of_lt i0 (by omega) (by omega) (hinj heq)
    calc d + 1 = #verts := hcard_v.symm
      _ ≤ #(B_arc i0 d) := Finset.card_le_card hsub
  have hBE'_ge : d' + 1 ≤ #(B_arc i1 d') := by
    let verts := (Finset.range (d' + 1)).image fun s => V_B.get (cadd i1 s)
    have hsub : verts ⊆ B_arc i1 d' := by
      intro v hv
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_range] at hs
      rw [Finset.mem_biUnion]
      by_cases hsd : s < d'
      · exact ⟨s, Finset.mem_range.mpr hsd, Finset.mem_filter.mpr
          ⟨(hVB_sub _ (List.get_mem _ _)).1, hVB.mem_convPoly_vert _, ccw_self_outer _ _⟩⟩
      · have hseq : s = d' := by omega
        rw [hseq]
        refine ⟨d' - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr
          ⟨(hVB_sub _ (List.get_mem _ _)).1, hVB.mem_convPoly_vert _, ?_⟩⟩
        have : cnext (cadd i1 (d' - 1)) = cadd i1 d' := by rw [← cadd_succ, Nat.sub_add_cancel hd'_pos]
        rw [this, ccw_self_right]
    have hcard_v : #verts = d' + 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro s1 hs1 s2 hs2 heq
        rw [Finset.mem_coe, Finset.mem_range] at hs1 hs2
        have hinj := List.nodup_iff_injective_get.mp hVB.nodup
        exact cadd_inj_of_lt i1 (by omega) (by omega) (hinj heq)
    calc d' + 1 = #verts := hcard_v.symm
      _ ≤ #(B_arc i1 d') := Finset.card_le_card hsub
  have hBE_lt_AE : #(B_arc i0 d) < #(A_arc i0 d) := harc_min i0 d hd_pos hdSd.1
  have hBE'_lt_AE' : #(B_arc i1 d') < #(A_arc i1 d') := harc_min i1 d' hd'_pos hd'Sd.1
  have hd_lt_k : d < k := by omega
  have hd'_lt_k : d' < k := by omega
  have hdd'_small : d + d' + 2 ≤ t := by
    have h1 : 2 * k + 2 ≤ 10 * k ^ 4 := by
      have hk4 : k ≤ k ^ 4 := Nat.le_self_pow (by omega) k
      omega
    omega
  -- Step 6: Pick a good vertex r : Fin t avoiding E ∪ E' and all rays q → a
  let BadArc : Finset (Fin V_B.length) := Finset.univ.filter fun r => cdist i0 r ≤ d + d'
  let BadRays1 : Finset (Fin V_B.length) :=
    ((A_arc i0 d) ×ˢ (B_arc i0 d)).biUnion fun aq =>
      Finset.univ.filter fun r => ccw (V_B.get r) aq.2 aq.1 = 0
  let BadRays2 : Finset (Fin V_B.length) :=
    ((A_arc i1 d') ×ˢ (B_arc i1 d')).biUnion fun aq =>
      Finset.univ.filter fun r => ccw (V_B.get r) aq.2 aq.1 = 0
  have hBadArc_card : #BadArc ≤ d + d' + 1 := by
    have hsub : BadArc ⊆ (Finset.range (d + d' + 1)).image (cadd i0) := by
      intro r hr
      rw [Finset.mem_filter] at hr
      exact Finset.mem_image.mpr ⟨cdist i0 r, Finset.mem_range.mpr (by omega), cadd_cdist i0 r⟩
    calc #BadArc ≤ #((Finset.range (d + d' + 1)).image (cadd i0)) := Finset.card_le_card hsub
      _ ≤ #(Finset.range (d + d' + 1)) := Finset.card_image_le
      _ = d + d' + 1 := by simp
  have hRay_card : ∀ a q : ℝ × ℝ, a ∈ bdryPoly V_A → q ∈ convPoly V_B →
      #(Finset.univ.filter fun r : Fin V_B.length => ccw (V_B.get r) q a = 0) ≤ k := by
    intro a q ha hq
    have hqa : q ≠ a := fun h => by
      subst h; exact IsConvexPoly.not_mem_bdryPoly_of_intPoly (hVB_conv_int hq) ha
    have hmaps : Set.MapsTo V_B.get
        ((Finset.univ.filter fun r : Fin V_B.length => ccw (V_B.get r) q a = 0) : Set (Fin V_B.length))
        ((P.filter fun p => ccw q a p = 0) : Set (ℝ × ℝ)) := by
      intro r hr
      rw [Finset.mem_coe, Finset.mem_filter] at hr ⊢
      exact ⟨(hVB_sub _ (List.get_mem _ _)).1, by rw [← ccw_cycle]; exact hr.2⟩
    exact le_trans (Finset.card_le_card_of_injOn V_B.get hmaps
      (fun _ _ _ _ h => (List.nodup_iff_injective_get.mp hVB.nodup) h))
      (le_of_lt (card_line_lt hcol hqa))
  have hBad1_card : #BadRays1 ≤ k ^ 3 := by
    have h1 : #BadRays1 ≤ ∑ aq ∈ (A_arc i0 d) ×ˢ (B_arc i0 d),
        #(Finset.univ.filter fun r : Fin V_B.length => ccw (V_B.get r) aq.2 aq.1 = 0) :=
      Finset.card_biUnion_le
    have h2 : ∑ aq ∈ (A_arc i0 d) ×ˢ (B_arc i0 d),
        #(Finset.univ.filter fun r : Fin V_B.length => ccw (V_B.get r) aq.2 aq.1 = 0) ≤
        ∑ _aq ∈ (A_arc i0 d) ×ˢ (B_arc i0 d), k := by
      refine Finset.sum_le_sum fun aq haq => ?_
      rw [Finset.mem_product] at haq
      have ha_bd := (Finset.mem_filter.mp (Finset.mem_filter.mp haq.1).1).2
      obtain ⟨_, _, hq_mem⟩ := Finset.mem_biUnion.mp haq.2
      exact hRay_card aq.1 aq.2 ha_bd (Finset.mem_filter.mp hq_mem).2.1
    have h3 : ∑ _aq ∈ (A_arc i0 d) ×ˢ (B_arc i0 d), k = #(A_arc i0 d) * #(B_arc i0 d) * k := by
      simp [Finset.card_product]
    have h4 : #(A_arc i0 d) * #(B_arc i0 d) * k ≤ k * k * k :=
      Nat.mul_le_mul_right k (Nat.mul_le_mul (le_of_lt hAE_lt) (by omega))
    have h5 : k * k * k = k ^ 3 := by ring
    omega
  have hBad2_card : #BadRays2 ≤ k ^ 3 := by
    have h1 : #BadRays2 ≤ ∑ aq ∈ (A_arc i1 d') ×ˢ (B_arc i1 d'),
        #(Finset.univ.filter fun r : Fin V_B.length => ccw (V_B.get r) aq.2 aq.1 = 0) :=
      Finset.card_biUnion_le
    have h2 : ∑ aq ∈ (A_arc i1 d') ×ˢ (B_arc i1 d'),
        #(Finset.univ.filter fun r : Fin V_B.length => ccw (V_B.get r) aq.2 aq.1 = 0) ≤
        ∑ _aq ∈ (A_arc i1 d') ×ˢ (B_arc i1 d'), k := by
      refine Finset.sum_le_sum fun aq haq => ?_
      rw [Finset.mem_product] at haq
      have ha_bd := (Finset.mem_filter.mp (Finset.mem_filter.mp haq.1).1).2
      obtain ⟨_, _, hq_mem⟩ := Finset.mem_biUnion.mp haq.2
      exact hRay_card aq.1 aq.2 ha_bd (Finset.mem_filter.mp hq_mem).2.1
    have h3 : ∑ _aq ∈ (A_arc i1 d') ×ˢ (B_arc i1 d'), k = #(A_arc i1 d') * #(B_arc i1 d') * k := by
      simp [Finset.card_product]
    have h4 : #(A_arc i1 d') * #(B_arc i1 d') * k ≤ k * k * k :=
      Nat.mul_le_mul_right k (Nat.mul_le_mul (le_of_lt hAE'_lt) (by omega))
    have h5 : k * k * k = k ^ 3 := by ring
    omega
  have hBad_lt : #(BadArc ∪ (BadRays1 ∪ BadRays2)) < t := by
    have hu1 := Finset.card_union_le BadArc (BadRays1 ∪ BadRays2)
    have hu2 := Finset.card_union_le BadRays1 BadRays2
    have hpow : 2 * k + 2 * k ^ 3 < 10 * k ^ 4 := by
      have hk1 : k ≤ k ^ 3 := Nat.le_self_pow (by omega) k
      have hk3 : k ^ 3 * 3 ≤ k ^ 3 * k := Nat.mul_le_mul_left _ hk
      have h4 : k ^ 4 = k ^ 3 * k := by ring
      omega
    omega
  have hex_good : ∃ r : Fin V_B.length, r ∉ BadArc ∪ (BadRays1 ∪ BadRays2) := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin V_B.length)) ⊆ BadArc ∪ (BadRays1 ∪ BadRays2) :=
      fun r _ => hall r
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨r, hr_good⟩ := hex_good
  have hr_arc : d + d' < cdist i0 r := by
    by_contra hle; push Not at hle
    exact hr_good (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hle⟩))
  have hr_d1 : d < cdist i0 r := by omega
  have hr_d2 : d' < cdist i1 r := by
    have htri := cdist_triangle_of_lt i0 i1 r (by
      rw [cdist_cadd_of_lt i0 (by omega)]; omega)
    rw [cdist_cadd_of_lt i0 (by omega)] at htri
    omega
  have hr_nz1 : ∀ a ∈ A_arc i0 d, ∀ q ∈ B_arc i0 d, ccw (V_B.get r) q a ≠ 0 := by
    intro a ha q hq h0
    apply hr_good
    refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
    rw [Finset.mem_biUnion]
    exact ⟨(a, q), Finset.mem_product.mpr ⟨ha, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h0⟩⟩
  have hr_nz2 : ∀ a ∈ A_arc i1 d', ∀ q ∈ B_arc i1 d', ccw (V_B.get r) q a ≠ 0 := by
    intro a ha q hq h0
    apply hr_good
    refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
    rw [Finset.mem_biUnion]
    exact ⟨(a, q), Finset.mem_product.mpr ⟨ha, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h0⟩⟩
  set c := V_B.get r
  -- Helper: V_B[i0], V_B[i1] ∈ B_arc i0 d and V_B[i1], V_B[cadd i1 d'] ∈ B_arc i1 d'
  have hi0_in_BE : V_B.get i0 ∈ B_arc i0 d := Finset.mem_biUnion.mpr
    ⟨0, Finset.mem_range.mpr hd_pos, Finset.mem_filter.mpr
      ⟨(hVB_sub _ (List.get_mem _ _)).1, hVB.mem_convPoly_vert _, by rw [cadd_zero, ccw_self_outer]⟩⟩
  have hi1_in_BE : V_B.get i1 ∈ B_arc i0 d := Finset.mem_biUnion.mpr
    ⟨d - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr
      ⟨(hVB_sub _ (List.get_mem _ _)).1, hVB.mem_convPoly_vert _, by
        have : cnext (cadd i0 (d - 1)) = i1 := by dsimp only [i1]; rw [← cadd_succ, Nat.sub_add_cancel hd_pos]
        rw [this, ccw_self_right]⟩⟩
  have hi1_in_BE' : V_B.get i1 ∈ B_arc i1 d' := Finset.mem_biUnion.mpr
    ⟨0, Finset.mem_range.mpr hd'_pos, Finset.mem_filter.mpr
      ⟨(hVB_sub _ (List.get_mem _ _)).1, hVB.mem_convPoly_vert _, by rw [cadd_zero, ccw_self_outer]⟩⟩
  have hi2_in_BE' : V_B.get (cadd i1 d') ∈ B_arc i1 d' := Finset.mem_biUnion.mpr
    ⟨d' - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr
      ⟨(hVB_sub _ (List.get_mem _ _)).1, hVB.mem_convPoly_vert _, by
        have : cnext (cadd i1 (d' - 1)) = cadd i1 d' := by rw [← cadd_succ, Nat.sub_add_cancel hd'_pos]
        rw [this, ccw_self_right]⟩⟩
  -- Step 7: Apply Arc-Sector Counting + Cone-Escape to E to get distinct xL, xR ∈ A_arc i0 d \ Cone
  let AE_in := (A_arc i0 d).filter fun a => (0 : ℝ) < ccw c (V_B.get i0) a ∧ ccw c (V_B.get i1) a < (0 : ℝ)
  have hAE_in_le : #AE_in + 1 ≤ #(B_arc i0 d) :=
    card_cone_le_arc_points hno5 hVA hVA4 hVA_sub hVB hVB_sub hVB_hull i0 d hd_pos (by omega) r hr_d1 AE_in
      (fun a ha => by
        rw [Finset.mem_filter] at ha
        have haA := Finset.mem_filter.mp (Finset.mem_filter.mp ha.1).1
        exact ⟨haA.1, haA.2, ha.2.1, ha.2.2⟩)
      (fun a ha s hs q hqP hqconv hq0 => hr_nz1 a (Finset.mem_filter.mp ha).1 q
        (Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hs, Finset.mem_filter.mpr ⟨hqP, hqconv, hq0⟩⟩))
  have hAE_out_ge2 : 2 ≤ #(A_arc i0 d \ AE_in) := by
    have hsub : AE_in ⊆ A_arc i0 d := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub]
    have : #AE_in ≤ #(A_arc i0 d) := Finset.card_le_card hsub
    omega
  obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < #(A_arc i0 d \ AE_in))
  have hE_escape : ∀ a ∈ A_arc i0 d \ AE_in,
      ccw (V_B.get (cprev i0)) (V_B.get i0) a < (0 : ℝ) ∨
      ccw (V_B.get i1) (V_B.get (cnext i1)) a < (0 : ℝ) := by
    intro a ha
    rw [Finset.mem_sdiff] at ha
    by_contra hboth; push Not at hboth
    have hcone := cone_escape hVB i0 d hd_pos (by omega) r hr_d1 a
      (Finset.mem_filter.mp ha.1).2 hboth.1 hboth.2
    have hnz1 := hr_nz1 a ha.1 (V_B.get i0) hi0_in_BE
    have hnz2 := hr_nz1 a ha.1 (V_B.get i1) hi1_in_BE
    apply ha.2
    exact Finset.mem_filter.mpr ⟨ha.1, lt_of_le_of_ne hcone.1 (Ne.symm hnz1), lt_of_le_of_ne hcone.2 hnz2⟩
  -- Since f (cprev i0) ≠ f0 and f1 ≠ f0, x1 and x2 cannot both escape on the same side!
  have hex_xLR : ∃ xL xR, xL ≠ xR ∧ xL ∈ A_arc i0 d \ AE_in ∧ xR ∈ A_arc i0 d \ AE_in ∧
      ccw (V_B.get (cprev i0)) (V_B.get i0) xL < (0 : ℝ) ∧
      ccw (V_B.get i1) (V_B.get (cnext i1)) xR < (0 : ℝ) := by
    have hnot_both_L : ¬ (ccw (V_B.get (cprev i0)) (V_B.get i0) x1 < 0 ∧
        ccw (V_B.get (cprev i0)) (V_B.get i0) x2 < 0) := by
      rintro ⟨h1, h2⟩
      have hx1A := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1).1).1
      have hx2A := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx2).1).1
      have heq := hVA.two_edge_lines_eq hi0_prev
        (by have := hf_spec (cprev i0) x1 hx1A.1 hx1A.2 (by rwa [cnext_cprev]); exact this)
        (by have := hf_spec (cprev i0) x2 hx2A.1 hx2A.2 (by rwa [cnext_cprev]); exact this)
        (hAE_edge x1 (Finset.mem_sdiff.mp hx1).1) (hAE_edge x2 (Finset.mem_sdiff.mp hx2).1)
      exact hx12 heq
    have hnot_both_R : ¬ (ccw (V_B.get i1) (V_B.get (cnext i1)) x1 < 0 ∧
        ccw (V_B.get i1) (V_B.get (cnext i1)) x2 < 0) := by
      rintro ⟨h1, h2⟩
      have hx1A := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1).1).1
      have hx2A := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx2).1).1
      have heq := hVA.two_edge_lines_eq hf01
        (hAE_edge x1 (Finset.mem_sdiff.mp hx1).1) (hAE_edge x2 (Finset.mem_sdiff.mp hx2).1)
        (hf_spec i1 x1 hx1A.1 hx1A.2 h1) (hf_spec i1 x2 hx2A.1 hx2A.2 h2)
      exact hx12 heq
    rcases hE_escape x1 hx1 with h1L | h1R <;> rcases hE_escape x2 hx2 with h2L | h2R
    · exact absurd ⟨h1L, h2L⟩ hnot_both_L
    · exact ⟨x1, x2, hx12, hx1, hx2, h1L, h2R⟩
    · exact ⟨x2, x1, hx12.symm, hx2, hx1, h2L, h1R⟩
    · exact absurd ⟨h1R, h2R⟩ hnot_both_R
  obtain ⟨xL, xR, hxLR_ne, hxL_out, hxR_out, hxL_left, hxR_right⟩ := hex_xLR
  -- Step 8: Symmetrically on E' to get distinct yL, yR ∈ A_arc i1 d' \ Cone'
  let AE'_in := (A_arc i1 d').filter fun a => (0 : ℝ) < ccw c (V_B.get i1) a ∧ ccw c (V_B.get (cadd i1 d')) a < (0 : ℝ)
  have hAE'_in_le : #AE'_in + 1 ≤ #(B_arc i1 d') :=
    card_cone_le_arc_points hno5 hVA hVA4 hVA_sub hVB hVB_sub hVB_hull i1 d' hd'_pos (by omega) r hr_d2 AE'_in
      (fun a ha => by
        rw [Finset.mem_filter] at ha
        have haA := Finset.mem_filter.mp (Finset.mem_filter.mp ha.1).1
        exact ⟨haA.1, haA.2, ha.2.1, ha.2.2⟩)
      (fun a ha s hs q hqP hqconv hq0 => hr_nz2 a (Finset.mem_filter.mp ha).1 q
        (Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hs, Finset.mem_filter.mpr ⟨hqP, hqconv, hq0⟩⟩))
  have hAE'_out_ge2 : 2 ≤ #(A_arc i1 d' \ AE'_in) := by
    have hsub : AE'_in ⊆ A_arc i1 d' := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub]
    have : #AE'_in ≤ #(A_arc i1 d') := Finset.card_le_card hsub
    omega
  obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < #(A_arc i1 d' \ AE'_in))
  have hE'_escape : ∀ a ∈ A_arc i1 d' \ AE'_in,
      ccw (V_B.get (cprev i1)) (V_B.get i1) a < (0 : ℝ) ∨
      ccw (V_B.get (cadd i1 d')) (V_B.get (cnext (cadd i1 d'))) a < (0 : ℝ) := by
    intro a ha
    rw [Finset.mem_sdiff] at ha
    by_contra hboth; push Not at hboth
    have hcone := cone_escape hVB i1 d' hd'_pos (by omega) r hr_d2 a
      (Finset.mem_filter.mp ha.1).2 hboth.1 hboth.2
    have hnz1 := hr_nz2 a ha.1 (V_B.get i1) hi1_in_BE'
    have hnz2 := hr_nz2 a ha.1 (V_B.get (cadd i1 d')) hi2_in_BE'
    apply ha.2
    exact Finset.mem_filter.mpr ⟨ha.1, lt_of_le_of_ne hcone.1 (Ne.symm hnz1), lt_of_le_of_ne hcone.2 hnz2⟩
  have hprev_i1_eq : f (cprev i1) = f0 := by
    have : cprev i1 = cadd i0 (d - 1) := by
      dsimp only [i1]
      have h : d = (d - 1) + 1 := by omega
      conv_lhs => rw [h]; exact cprev_cadd_succ i0 (d - 1)
    rw [this]; exact hd_const (d - 1) (by omega)
  have hf_right' : f (cadd i1 d') ≠ f1 := hd'Sd.2
  have hex_yLR : ∃ yL yR, yL ≠ yR ∧ yL ∈ A_arc i1 d' \ AE'_in ∧ yR ∈ A_arc i1 d' \ AE'_in ∧
      ccw (V_B.get (cprev i1)) (V_B.get i1) yL < (0 : ℝ) ∧
      ccw (V_B.get (cadd i1 d')) (V_B.get (cnext (cadd i1 d'))) yR < (0 : ℝ) := by
    have hnot_both_L : ¬ (ccw (V_B.get (cprev i1)) (V_B.get i1) y1 < 0 ∧
        ccw (V_B.get (cprev i1)) (V_B.get i1) y2 < 0) := by
      rintro ⟨h1, h2⟩
      have hy1A := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1).1).1
      have hy2A := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy2).1).1
      have heq := hVA.two_edge_lines_eq hf01
        (by have := hf_spec (cprev i1) y1 hy1A.1 hy1A.2 (by rwa [cnext_cprev]); rwa [hprev_i1_eq] at this)
        (by have := hf_spec (cprev i1) y2 hy2A.1 hy2A.2 (by rwa [cnext_cprev]); rwa [hprev_i1_eq] at this)
        (hAE'_edge y1 (Finset.mem_sdiff.mp hy1).1) (hAE'_edge y2 (Finset.mem_sdiff.mp hy2).1)
      exact hy12 heq
    have hnot_both_R : ¬ (ccw (V_B.get (cadd i1 d')) (V_B.get (cnext (cadd i1 d'))) y1 < 0 ∧
        ccw (V_B.get (cadd i1 d')) (V_B.get (cnext (cadd i1 d'))) y2 < 0) := by
      rintro ⟨h1, h2⟩
      have hy1A := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1).1).1
      have hy2A := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy2).1).1
      have heq := hVA.two_edge_lines_eq hf_right'
        (hf_spec (cadd i1 d') y1 hy1A.1 hy1A.2 h1) (hf_spec (cadd i1 d') y2 hy2A.1 hy2A.2 h2)
        (hAE'_edge y1 (Finset.mem_sdiff.mp hy1).1) (hAE'_edge y2 (Finset.mem_sdiff.mp hy2).1)
      exact hy12 heq
    rcases hE'_escape y1 hy1 with h1L | h1R <;> rcases hE'_escape y2 hy2 with h2L | h2R
    · exact absurd ⟨h1L, h2L⟩ hnot_both_L
    · exact ⟨y1, y2, hy12, hy1, hy2, h1L, h2R⟩
    · exact ⟨y2, y1, hy12.symm, hy2, hy1, h2L, h1R⟩
    · exact absurd ⟨h1R, h2R⟩ hnot_both_R
  obtain ⟨yL, yR, hyLR_ne, hyL_out, hyR_out, hyL_left, hyR_right⟩ := hex_yLR
  -- Step 9: Pin w := xR = yL via two_edge_lines_eq on f0 ≠ f1!
  have hxR_A := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxR_out).1).1
  have hyL_A := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyL_out).1).1
  have hw_eq : xR = yL := hVA.two_edge_lines_eq hf01
    (hAE_edge xR (Finset.mem_sdiff.mp hxR_out).1)
    (by have := hf_spec (cprev i1) yL hyL_A.1 hyL_A.2 (by rwa [cnext_cprev]); rwa [hprev_i1_eq] at this)
    (hf_spec i1 xR hxR_A.1 hxR_A.2 hxR_right)
    (hAE'_edge yL (Finset.mem_sdiff.mp hyL_out).1)
  -- Step 10: Apply Cone-Escape to big arc E ∪ E' (i0, d + d') at xR (= yL)!
  have hbig_escape : ccw (V_B.get (cprev i0)) (V_B.get i0) xR < (0 : ℝ) ∨
      ccw (V_B.get (cadd i0 (d + d'))) (V_B.get (cnext (cadd i0 (d + d')))) xR < (0 : ℝ) := by
    by_contra hboth; push Not at hboth
    obtain ⟨s0, hs0, hm0⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxR_out).1).2
    have hcone := cone_escape hVB i0 (d + d') (by omega) hdd'_small r hr_arc xR
      ⟨s0, by omega, hm0⟩ hboth.1 hboth.2
    have hnz0 := hr_nz1 xR (Finset.mem_sdiff.mp hxR_out).1 (V_B.get i0) hi0_in_BE
    have hnz1 := hr_nz1 xR (Finset.mem_sdiff.mp hxR_out).1 (V_B.get i1) hi1_in_BE
    have hnz2 : ccw c (V_B.get (cadd i0 (d + d'))) xR ≠ 0 := by
      have : cadd i0 (d + d') = cadd i1 d' := (cadd_add i0 d d').symm
      rw [this, hw_eq]
      exact hr_nz2 yL (Finset.mem_sdiff.mp hyL_out).1 (V_B.get (cadd i1 d')) hi2_in_BE'
    have hpos0 : (0 : ℝ) < ccw c (V_B.get i0) xR := lt_of_le_of_ne hcone.1 (Ne.symm hnz0)
    have hneg2 : ccw c (V_B.get (cadd i0 (d + d'))) xR < (0 : ℝ) := lt_of_le_of_ne hcone.2 hnz2
    rcases lt_or_gt_of_ne hnz1 with hneg1 | hpos1
    · exact (Finset.mem_sdiff.mp hxR_out).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hxR_out).1, hpos0, hneg1⟩)
    · apply (Finset.mem_sdiff.mp hyL_out).2
      have hadd_eq : cadd i1 d' = cadd i0 (d + d') := cadd_add i0 d d'
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyL_out).1, ?_, ?_⟩
      · rw [← hw_eq]; exact hpos1
      · rw [hadd_eq, ← hw_eq]; exact hneg2
  rcases hbig_escape with hL | hR
  · -- Both distinct xL and xR lie on f0 and f (cprev i0) ⇒ contradiction!
    have hxL_A := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxL_out).1).1
    have heq := hVA.two_edge_lines_eq hi0_prev
      (by have := hf_spec (cprev i0) xL hxL_A.1 hxL_A.2 (by rwa [cnext_cprev]); exact this)
      (by have := hf_spec (cprev i0) xR hxR_A.1 hxR_A.2 (by rwa [cnext_cprev]); exact this)
      (hAE_edge xL (Finset.mem_sdiff.mp hxL_out).1) (hAE_edge xR (Finset.mem_sdiff.mp hxR_out).1)
    exact hxLR_ne heq
  · -- Both distinct yL (= xR) and yR lie on f1 and f (cadd i1 d') ⇒ contradiction!
    have hyR_A := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyR_out).1).1
    have hadd_eq : cadd i0 (d + d') = cadd i1 d' := (cadd_add i0 d d').symm
    rw [hadd_eq, hw_eq] at hR
    have heq := hVA.two_edge_lines_eq hf_right'
      (hf_spec (cadd i1 d') yL hyL_A.1 hyL_A.2 hR)
      (hf_spec (cadd i1 d') yR hyR_A.1 hyR_A.2 hyR_right)
      (hAE'_edge yL (Finset.mem_sdiff.mp hyL_out).1) (hAE'_edge yR (Finset.mem_sdiff.mp hyR_out).1)
    exact hyLR_ne heq

end Internal

theorem green_70.variants.empty_pentagon :
    ∀ k : ℕ, 2 ≤ k → ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ),
      n₀ ≤ #P → HasCollinear k P ∨ HasEmptyPentagon P := by
  classical
  intro k hk
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨2, fun P hP => Or.inl ?_⟩
    obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq hP
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hScard
    refine ⟨{a, b}, hSP, Finset.card_pair hab, ?_⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using collinear_pair ℝ a b
  · have hk3 : 3 ≤ k := by omega
    let M : ℕ := 10 * k ^ 5
    refine ⟨es M M + es M M * es M M * k, fun P hP => ?_⟩
    by_contra h
    push Not at h
    rcases h with ⟨hcol, hno5⟩
    have hM3 : 3 ≤ M := by
      have : 1 ≤ k ^ 5 := Nat.one_le_pow 5 k (by omega)
      dsimp only [M]; omega
    obtain ⟨V0, hV0, hV0_len, hV0_sub⟩ := exists_convexPoly_of_large hM3 hcol hP
    have hV0_bdry : M ≤ #(P.filter fun p => p ∈ bdryPoly V0) := by
      have hsub : V0.toFinset ⊆ P.filter fun p => p ∈ bdryPoly V0 := by
        intro v hv
        have hv' : v ∈ V0 := List.mem_toFinset.mp hv
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hv'
        exact Finset.mem_filter.mpr ⟨hV0_sub _ hv', hV0.vert_mem_bdryPoly j⟩
      calc M = V0.length := hV0_len.symm
        _ = #V0.toFinset := (List.toFinset_card_of_nodup hV0.nodup).symm
        _ ≤ #(P.filter fun p => p ∈ bdryPoly V0) := Finset.card_le_card hsub
    exact weakly_convex_bound hk3 hcol hno5 hV0 hV0_sub hV0_bdry

theorem green_70.variants.five_visible :
    ∀ k : ℕ, ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ),
      n₀ ≤ #P → HasCollinear k P ∨ HasMutuallyVisible 5 P := by
  intro k
  match k with
  | 0 =>
    refine ⟨0, fun P _ => Or.inl ⟨∅, Finset.empty_subset P, rfl, ?_⟩⟩
    simpa only [Finset.coe_empty] using collinear_empty ℝ (ℝ × ℝ)
  | 1 =>
    refine ⟨1, fun P hP => Or.inl ?_⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #P)
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x, ?_⟩
    simpa only [Finset.coe_singleton] using collinear_singleton ℝ x
  | k + 2 =>
    obtain ⟨n₀, hn₀⟩ := green_70.variants.empty_pentagon (k + 2) (by omega)
    refine ⟨n₀, fun P hP => ?_⟩
    rcases hn₀ P hP with hcol | h5
    · exact Or.inl hcol
    · exact Or.inr (hasMutuallyVisible_of_hasEmptyPentagon h5)

end Green70
