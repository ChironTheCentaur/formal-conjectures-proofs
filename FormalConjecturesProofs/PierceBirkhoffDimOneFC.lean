module

public import Mathlib

@[expose] public section

namespace PierceBirkhoff

def IsSemiAlgebraic₁ (S : Set ℝ) : Prop :=
  ∃ (ι₀ ι₁ : Type) (p₀ : ι₀ → Polynomial ℝ) (p₁ : ι₁ → Polynomial ℝ), Finite ι₀ ∧ Finite ι₁ ∧
    S = (⋃ i, {x | Polynomial.eval x (p₀ i) = 0}) ∪ ⋃ i, {x | Polynomial.eval x (p₁ i) > 0}

open scoped Polynomial

def IsPiecewisePolynomial (f : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (P : ι → Set ℝ)
    (g : ι → Polynomial ℝ),
    Finite ι ∧
    (∀ (i : ι), IsClosed (P i)) ∧
    (∀ (i : ι), IsSemiAlgebraic₁ (P i)) ∧
    (⋃ (i : ι), P i) = Set.univ ∧
    ∀ᵉ (i : ι) (x ∈ P i), f x = Polynomial.eval x (g i)

private lemma abs_pow_le_one_add_pow_two_mul (t : ℝ) (j D : ℕ) (hj : j ≤ 2 * D) :
    |t| ^ j ≤ 1 + t ^ (2 * D) := by
  have heven : t ^ (2 * D) = |t| ^ (2 * D) := by
    rw [pow_mul, pow_mul, sq_abs]
  rw [heven]
  rcases le_total |t| 1 with hle | hge
  · calc |t| ^ j ≤ 1 ^ j := pow_le_pow_left₀ (abs_nonneg t) hle j
      _ = 1 := one_pow j
      _ ≤ 1 + |t| ^ (2 * D) := le_add_of_nonneg_right (pow_nonneg (abs_nonneg t) _)
  · calc |t| ^ j ≤ |t| ^ (2 * D) := pow_le_pow_right₀ hge hj
      _ ≤ 1 + |t| ^ (2 * D) := le_add_of_nonneg_left zero_le_one

private lemma poly_abs_bound_zero (P : Polynomial ℝ) (D : ℕ) (hD : P.natDegree ≤ 2 * D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |Polynomial.eval t P| ≤ M * (1 + t ^ (2 * D)) := by
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|,
    Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun t => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  calc |∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * t ^ j|
      ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j * t ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * |t| ^ j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [abs_mul, abs_pow]
    _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (1 + t ^ (2 * D)) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hj' : j ≤ 2 * D := by
          have := Finset.mem_range.mp hj
          omega
        exact mul_le_mul_of_nonneg_left (abs_pow_le_one_add_pow_two_mul t j D hj') (abs_nonneg _)

private lemma poly_abs_bound (P : Polynomial ℝ) (c : ℝ) (D : ℕ) (hD : P.natDegree ≤ 2 * D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |Polynomial.eval x P| ≤ M * (1 + (x - c) ^ (2 * D)) := by
  let Q : Polynomial ℝ := P.comp (Polynomial.X + Polynomial.C c)
  have hQ_deg : Q.natDegree ≤ 2 * D := by
    have h1 : Q.natDegree ≤ P.natDegree * (Polynomial.X + Polynomial.C c).natDegree :=
      Polynomial.natDegree_comp_le
    have h2 : (Polynomial.X + Polynomial.C c).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _) (by simp)
    have h3 : P.natDegree * (Polynomial.X + Polynomial.C c).natDegree ≤ P.natDegree * 1 :=
      Nat.mul_le_mul_left _ h2
    omega
  obtain ⟨M, hM, hbound⟩ := poly_abs_bound_zero Q D hQ_deg
  refine ⟨M, hM, fun x => ?_⟩
  have heval : Polynomial.eval (x - c) Q = Polynomial.eval x P := by
    simp [Q, Polynomial.eval_comp]
  rw [← heval]
  exact hbound (x - c)

private def closedCell {m : ℕ} (r : Fin m ↪o ℝ) (k : Fin (m + 1)) : Set ℝ :=
  {x : ℝ | (∀ h : 0 < k.val, r ⟨k.val - 1, by omega⟩ ≤ x) ∧
           (∀ h : k.val < m, x ≤ r ⟨k.val, h⟩)}

private def openCell {m : ℕ} (r : Fin m ↪o ℝ) (k : Fin (m + 1)) : Set ℝ :=
  {x : ℝ | (∀ h : 0 < k.val, r ⟨k.val - 1, by omega⟩ < x) ∧
           (∀ h : k.val < m, x < r ⟨k.val, h⟩)}

private lemma openCell_nonempty {m : ℕ} (r : Fin m ↪o ℝ) (k : Fin (m + 1)) :
    (openCell r k).Nonempty := by
  by_cases h0 : 0 < k.val <;> by_cases hm : k.val < m
  · refine ⟨(r ⟨k.val - 1, by omega⟩ + r ⟨k.val, hm⟩) / 2, ?_, ?_⟩
    · intro h
      have hlt : r ⟨k.val - 1, by omega⟩ < r ⟨k.val, hm⟩ :=
        r.strictMono (show (⟨k.val - 1, by omega⟩ : Fin m) < ⟨k.val, hm⟩ by
          simp only [Fin.lt_def]; omega)
      linarith
    · intro h
      have hlt : r ⟨k.val - 1, by omega⟩ < r ⟨k.val, h⟩ :=
        r.strictMono (show (⟨k.val - 1, by omega⟩ : Fin m) < ⟨k.val, h⟩ by
          simp only [Fin.lt_def]; omega)
      linarith
  · refine ⟨r ⟨k.val - 1, by omega⟩ + 1, ?_, ?_⟩
    · intro h; linarith
    · intro h; exact absurd h hm
  · refine ⟨r ⟨k.val, hm⟩ - 1, ?_, ?_⟩
    · intro h; exact absurd h h0
    · intro h; linarith
  · refine ⟨0, ?_, ?_⟩
    · intro h; exact absurd h h0
    · intro h; exact absurd h hm

private lemma openCell_isPreconnected {m : ℕ} (r : Fin m ↪o ℝ) (k : Fin (m + 1)) :
    IsPreconnected (openCell r k) := by
  have hord : Set.OrdConnected (openCell r k) := by
    refine ⟨fun x hx y hy z hz => ⟨?_, ?_⟩⟩
    · intro h
      exact lt_of_lt_of_le (hx.1 h) hz.1
    · intro h
      exact lt_of_le_of_lt hz.2 (hy.2 h)
  exact hord.isPreconnected

private lemma openCell_disjoint_range {m : ℕ} (r : Fin m ↪o ℝ) (k : Fin (m + 1))
    {x : ℝ} (hx : x ∈ openCell r k) (j : Fin m) : r j ≠ x := by
  intro hEq
  by_cases hjk : j.val < k.val
  · have h0 : 0 < k.val := by omega
    have hle : r j ≤ r ⟨k.val - 1, by omega⟩ :=
      r.monotone (show j ≤ ⟨k.val - 1, by omega⟩ by simp only [Fin.le_def]; omega)
    have hlt : r ⟨k.val - 1, by omega⟩ < x := hx.1 h0
    linarith
  · have hkm : k.val < m := by omega
    have hle : r ⟨k.val, hkm⟩ ≤ r j :=
      r.monotone (show ⟨k.val, hkm⟩ ≤ j by simp only [Fin.le_def]; omega)
    have hlt : x < r ⟨k.val, hkm⟩ := hx.2 hkm
    linarith

private lemma closedCell_subset_closure_openCell {m : ℕ} (r : Fin m ↪o ℝ) (k : Fin (m + 1)) :
    closedCell r k ⊆ closure (openCell r k) := by
  intro x hx
  obtain ⟨y, hy⟩ := openCell_nonempty r k
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hxy : x = y
  · exact ⟨y, hy, by simpa [hxy] using hε⟩
  · have hdist_pos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    let t : ℝ := min 1 (ε / (2 * |y - x|))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_eps : t ≤ ε / (2 * |y - x|) := min_le_right _ _
    refine ⟨(1 - t) * x + t * y, ⟨?_, ?_⟩, ?_⟩
    · intro h
      have hx1 : r ⟨k.val - 1, by omega⟩ ≤ x := hx.1 h
      have hy1 : r ⟨k.val - 1, by omega⟩ < y := hy.1 h
      nlinarith
    · intro h
      have hx2 : x ≤ r ⟨k.val, h⟩ := hx.2 h
      have hy2 : y < r ⟨k.val, h⟩ := hy.2 h
      nlinarith
    · rw [Real.dist_eq]
      have hsub : x - ((1 - t) * x + t * y) = -(t * (y - x)) := by ring
      rw [hsub, abs_neg, abs_mul, abs_of_pos ht_pos]
      calc t * |y - x| ≤ (ε / (2 * |y - x|)) * |y - x| :=
            mul_le_mul_of_nonneg_right ht_le_eps (abs_nonneg _)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε

private lemma exists_mem_closedCell {m : ℕ} (r : Fin m ↪o ℝ) (x : ℝ) :
    ∃ k : Fin (m + 1), x ∈ closedCell r k := by
  classical
  have hex : ∃ n : ℕ, ∀ h : n < m, x ≤ r ⟨n, h⟩ :=
    ⟨m, fun h => absurd h (lt_irrefl m)⟩
  let n : ℕ := Nat.find hex
  have hn_le : n ≤ m := Nat.find_min' hex (fun h => absurd h (lt_irrefl m))
  refine ⟨⟨n, Nat.lt_succ_of_le hn_le⟩, ?_, ?_⟩
  · intro h0
    have h0' : 0 < n := h0
    have hmin : ¬ ∀ h : n - 1 < m, x ≤ r ⟨n - 1, h⟩ :=
      Nat.find_min hex (by omega)
    push Not at hmin
    obtain ⟨_, hlt⟩ := hmin
    exact le_of_lt hlt
  · intro hm
    exact Nat.find_spec hex hm

private lemma endpoint_mem_left {m : ℕ} (r : Fin m ↪o ℝ) (k : Fin (m + 1)) (hk : k.val < m) :
    r ⟨k.val, hk⟩ ∈ closedCell r k := by
  refine ⟨fun h0 => ?_, fun _ => le_rfl⟩
  exact r.monotone (show (⟨k.val - 1, by omega⟩ : Fin m) ≤ ⟨k.val, hk⟩ by
    simp only [Fin.le_def]; omega)

private lemma endpoint_mem_right {m : ℕ} (r : Fin m ↪o ℝ) (k : Fin (m + 1)) (hk : k.val < m) :
    r ⟨k.val, hk⟩ ∈ closedCell r ⟨k.val + 1, by omega⟩ := by
  refine ⟨fun _ => ?_, fun hm => ?_⟩
  · exact le_of_eq (congrArg r (Fin.ext (by dsimp)))
  · exact r.monotone (show (⟨k.val, hk⟩ : Fin m) ≤ ⟨k.val + 1, hm⟩ by
      simp only [Fin.le_def]; omega)

private lemma exists_sep_of_lt {m : ℕ} (r : Fin m ↪o ℝ) (k l : Fin (m + 1)) (hkl : k < l)
    (p q : Polynomial ℝ)
    (heq : ∀ h : k.val + 1 = l.val,
      Polynomial.eval (r ⟨k.val, by omega⟩) p = Polynomial.eval (r ⟨k.val, by omega⟩) q) :
    ∃ h : Polynomial ℝ,
      (∀ x ∈ closedCell r k, Polynomial.eval x p ≤ Polynomial.eval x h) ∧
      (∀ x ∈ closedCell r l, Polynomial.eval x h ≤ Polynomial.eval x q) := by
  have hklt : k.val < l.val := hkl
  have hkm : k.val < m := by omega
  by_cases hadj : k.val + 1 = l.val
  · let c : ℝ := r ⟨k.val, hkm⟩
    have hroot : (p - q).IsRoot c := by
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
      exact heq hadj
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    let D : ℕ := Q.natDegree
    obtain ⟨M, hM, hbound⟩ := poly_abs_bound Q c D (by omega)
    let h : Polynomial ℝ :=
      p - Polynomial.C M * (Polynomial.X - Polynomial.C c) *
        (1 + (Polynomial.X - Polynomial.C c) ^ (2 * D))
    refine ⟨h, ?_, ?_⟩
    · intro x hx
      have hxc : x ≤ c := hx.2 hkm
      have hpow : 0 ≤ (x - c) ^ (2 * D) := Even.pow_nonneg (even_two_mul D) _
      have heval : Polynomial.eval x h =
          Polynomial.eval x p - M * (x - c) * (1 + (x - c) ^ (2 * D)) := by
        simp [h]
      rw [heval]
      have hprod : M * (x - c) * (1 + (x - c) ^ (2 * D)) ≤ 0 := by
        have h1 : M * (x - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM (by linarith)
        exact mul_nonpos_of_nonpos_of_nonneg h1 (by linarith)
      linarith
    · intro x hx
      have hl0 : 0 < l.val := by omega
      have hcx : c ≤ x := by
        have h1 := hx.1 hl0
        have heq_idx : (⟨l.val - 1, by omega⟩ : Fin m) = ⟨k.val, hkm⟩ := Fin.ext (by dsimp; omega)
        rw [heq_idx] at h1
        exact h1
      have hsub : Polynomial.eval x p - Polynomial.eval x q = (x - c) * Polynomial.eval x Q := by
        have := congrArg (Polynomial.eval x) hQ
        simpa [Polynomial.eval_sub, Polynomial.eval_mul] using this
      have heval : Polynomial.eval x h - Polynomial.eval x q =
          (x - c) * (Polynomial.eval x Q - M * (1 + (x - c) ^ (2 * D))) := by
        have h1 : Polynomial.eval x h =
            Polynomial.eval x p - M * (x - c) * (1 + (x - c) ^ (2 * D)) := by
          simp [h]
        linarith
      have hQle : Polynomial.eval x Q ≤ M * (1 + (x - c) ^ (2 * D)) :=
        le_trans (le_abs_self _) (hbound x)
      have hprod : (x - c) * (Polynomial.eval x Q - M * (1 + (x - c) ^ (2 * D))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
  · have hfar : k.val + 1 < l.val := by omega
    have hl0 : 0 < l.val := by omega
    have hlm : l.val - 1 < m := by omega
    let a : ℝ := r ⟨k.val, hkm⟩
    let b : ℝ := r ⟨l.val - 1, hlm⟩
    have hab : a < b :=
      r.strictMono (show (⟨k.val, hkm⟩ : Fin m) < ⟨l.val - 1, hlm⟩ by
        simp only [Fin.lt_def]; omega)
    let c : ℝ := (a + b) / 2
    let δ : ℝ := (b - a) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let D : ℕ := max p.natDegree q.natDegree
    obtain ⟨M₁, hM₁, hbound₁⟩ := poly_abs_bound p c D (by omega)
    obtain ⟨M₂, hM₂, hbound₂⟩ := poly_abs_bound q c D (by omega)
    let M : ℝ := (M₁ + M₂) / δ
    have hM : 0 ≤ M := div_nonneg (by linarith) (le_of_lt hδ)
    have hMδ : M * δ = M₁ + M₂ := div_mul_cancel₀ (M₁ + M₂) (ne_of_gt hδ)
    let h : Polynomial ℝ :=
      -(Polynomial.C M * (Polynomial.X - Polynomial.C c) *
        (1 + (Polynomial.X - Polynomial.C c) ^ (2 * D)))
    refine ⟨h, ?_, ?_⟩
    · intro x hx
      have hxa : x ≤ a := hx.2 hkm
      have hpow : 0 ≤ (x - c) ^ (2 * D) := Even.pow_nonneg (even_two_mul D) _
      have hpos : 0 ≤ 1 + (x - c) ^ (2 * D) := by linarith
      have hcx : δ ≤ c - x := by dsimp [c, δ]; linarith
      have heval : Polynomial.eval x h = M * (c - x) * (1 + (x - c) ^ (2 * D)) := by
        simp [h]; ring
      rw [heval]
      have h1 : M * δ * (1 + (x - c) ^ (2 * D)) ≤ M * (c - x) * (1 + (x - c) ^ (2 * D)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcx hM) hpos
      have h2 : M₁ * (1 + (x - c) ^ (2 * D)) ≤ (M₁ + M₂) * (1 + (x - c) ^ (2 * D)) :=
        mul_le_mul_of_nonneg_right (by linarith) hpos
      have h3 : Polynomial.eval x p ≤ M₁ * (1 + (x - c) ^ (2 * D)) :=
        le_trans (le_abs_self _) (hbound₁ x)
      rw [hMδ] at h1
      linarith
    · intro x hx
      have hbx : b ≤ x := hx.1 hl0
      have hpow : 0 ≤ (x - c) ^ (2 * D) := Even.pow_nonneg (even_two_mul D) _
      have hpos : 0 ≤ 1 + (x - c) ^ (2 * D) := by linarith
      have hxc : δ ≤ x - c := by dsimp [c, δ]; linarith
      have heval : Polynomial.eval x h = -(M * (x - c) * (1 + (x - c) ^ (2 * D))) := by
        simp [h]
      rw [heval]
      have h1 : M * δ * (1 + (x - c) ^ (2 * D)) ≤ M * (x - c) * (1 + (x - c) ^ (2 * D)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxc hM) hpos
      have h2 : M₂ * (1 + (x - c) ^ (2 * D)) ≤ (M₁ + M₂) * (1 + (x - c) ^ (2 * D)) :=
        mul_le_mul_of_nonneg_right (by linarith) hpos
      have h3 : -Polynomial.eval x q ≤ M₂ * (1 + (x - c) ^ (2 * D)) :=
        le_trans (neg_le_abs _) (hbound₂ x)
      rw [hMδ] at h1
      linarith

theorem pierce_birkhoff_conjecture_dim_one (f : ℝ → ℝ)
    (hf : IsPiecewisePolynomial f) :
    ∃ (ι κ : Type) (g : ι → κ → Polynomial ℝ), Finite ι ∧ Finite κ ∧
      ∀ x, f x = ⨆ i, ⨅ j, Polynomial.eval x (g i j) := by
  classical
  obtain ⟨ι, P, g, hι_fin, hP_closed, hP_sa, hP_cover, hf_eq⟩ := hf
  choose ι₀ ι₁ p₀ p₁ hι₀_fin hι₁_fin hP_eq using hP_sa
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, Fintype (ι₀ i) := fun i => Fintype.ofFinite (ι₀ i)
  have : ∀ i, Fintype (ι₁ i) := fun i => Fintype.ofFinite (ι₁ i)
  let R : Finset ℝ :=
    Finset.univ.biUnion fun i : ι =>
      (Finset.univ.biUnion fun j : ι₀ i => (p₀ i j).roots.toFinset) ∪
      (Finset.univ.biUnion fun j : ι₁ i => (p₁ i j).roots.toFinset)
  let m : ℕ := R.card
  let r : Fin m ↪o ℝ := R.orderEmbOfFin rfl
  have hr_range : Set.range r = (R : Set ℝ) := Finset.range_orderEmbOfFin R rfl
  have hnot_mem_R : ∀ (k : Fin (m + 1)) {x : ℝ}, x ∈ openCell r k → x ∉ R := by
    intro k x hx hxR
    have hx_range : x ∈ Set.range r := by
      rw [hr_range]
      exact hxR
    obtain ⟨j, hj⟩ := hx_range
    exact openCell_disjoint_range r k hx j hj
  have hcell_poly : ∀ k : Fin (m + 1), ∃ q : Polynomial ℝ,
      ∀ x ∈ closedCell r k, f x = Polynomial.eval x q := by
    intro k
    obtain ⟨x₀, hx₀⟩ := openCell_nonempty r k
    have hx₀_univ : x₀ ∈ ⋃ i, P i := by
      rw [hP_cover]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx₀_univ
    have hopen_sub : openCell r k ⊆ P i := by
      have hi' := hi
      rw [hP_eq i] at hi'
      rcases hi' with hi₀ | hi₁
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi₀
        have heval0 : Polynomial.eval x₀ (p₀ i j) = 0 := hj
        have hp0 : p₀ i j = 0 := by
          by_contra hne
          have hmem : x₀ ∈ R := by
            simp only [R, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
              Multiset.mem_toFinset]
            exact ⟨i, Or.inl ⟨j, (Polynomial.mem_roots hne).mpr heval0⟩⟩
          exact hnot_mem_R k hx₀ hmem
        intro x _
        rw [hP_eq i]
        exact Or.inl (Set.mem_iUnion.mpr ⟨j, by simp [hp0]⟩)
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi₁
        have hpos₀ : Polynomial.eval x₀ (p₁ i j) > 0 := hj
        have hne : p₁ i j ≠ 0 := by
          intro h0
          simp [h0] at hpos₀
        have hno_root : ∀ x ∈ openCell r k, Polynomial.eval x (p₁ i j) ≠ 0 := by
          intro x hx heval0
          have hmem : x ∈ R := by
            simp only [R, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
              Multiset.mem_toFinset]
            exact ⟨i, Or.inr ⟨j, (Polynomial.mem_roots hne).mpr heval0⟩⟩
          exact hnot_mem_R k hx hmem
        intro x hx
        have hpos : Polynomial.eval x (p₁ i j) > 0 := by
          by_contra hnotpos
          have hneg : Polynomial.eval x (p₁ i j) < 0 :=
            lt_of_le_of_ne (le_of_not_gt hnotpos) (hno_root x hx)
          have hzero_mem : (0 : ℝ) ∈ Set.Icc (Polynomial.eval x (p₁ i j))
              (Polynomial.eval x₀ (p₁ i j)) := ⟨le_of_lt hneg, le_of_lt hpos₀⟩
          have himg : (0 : ℝ) ∈ (fun t => Polynomial.eval t (p₁ i j)) '' openCell r k :=
            (openCell_isPreconnected r k).intermediate_value hx hx₀
              (p₁ i j).continuous.continuousOn hzero_mem
          obtain ⟨c, hc, hceval⟩ := himg
          exact hno_root c hc hceval
        rw [hP_eq i]
        exact Or.inr (Set.mem_iUnion.mpr ⟨j, hpos⟩)
    have hclosed_sub : closedCell r k ⊆ P i :=
      Set.Subset.trans (closedCell_subset_closure_openCell r k)
        (closure_minimal hopen_sub (hP_closed i))
    exact ⟨g i, fun x hx => hf_eq i x (hclosed_sub hx)⟩
  choose q hq using hcell_poly
  have hsep : ∀ k l : Fin (m + 1), ∃ h : Polynomial ℝ,
      (∀ x ∈ closedCell r k, Polynomial.eval x (q k) ≤ Polynomial.eval x h) ∧
      (∀ x ∈ closedCell r l, Polynomial.eval x h ≤ Polynomial.eval x (q l)) := by
    intro k l
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · refine exists_sep_of_lt r k l hkl (q k) (q l) (fun hadj => ?_)
      have hkm : k.val < m := by omega
      have h1 : f (r ⟨k.val, hkm⟩) = Polynomial.eval (r ⟨k.val, hkm⟩) (q k) :=
        hq k _ (endpoint_mem_left r k hkm)
      have h2 : f (r ⟨k.val, hkm⟩) = Polynomial.eval (r ⟨k.val, hkm⟩) (q l) := by
        have hl_eq : l = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hl_eq]
        exact hq ⟨k.val + 1, by omega⟩ _ (endpoint_mem_right r k hkm)
      linarith
    · exact ⟨q k, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
    · have hadj_eq : ∀ hadj : l.val + 1 = k.val,
          Polynomial.eval (r ⟨l.val, by omega⟩) (-q l) =
          Polynomial.eval (r ⟨l.val, by omega⟩) (-q k) := by
        intro hadj
        have hlm : l.val < m := by omega
        have h1 : f (r ⟨l.val, hlm⟩) = Polynomial.eval (r ⟨l.val, hlm⟩) (q l) :=
          hq l _ (endpoint_mem_left r l hlm)
        have h2 : f (r ⟨l.val, hlm⟩) = Polynomial.eval (r ⟨l.val, hlm⟩) (q k) := by
          have hk_eq : k = ⟨l.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hk_eq]
          exact hq ⟨l.val + 1, by omega⟩ _ (endpoint_mem_right r l hlm)
        simp only [Polynomial.eval_neg]
        linarith
      obtain ⟨h', hleft, hright⟩ := exists_sep_of_lt r l k hlk (-q l) (-q k) hadj_eq
      refine ⟨-h', ?_, ?_⟩
      · intro x hx
        have := hright x hx
        simp only [Polynomial.eval_neg] at this ⊢
        linarith
      · intro x hx
        have := hleft x hx
        simp only [Polynomial.eval_neg] at this ⊢
        linarith
  choose h hh_left hh_right using hsep
  refine ⟨Fin (m + 1), Fin (m + 1), h, inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨k, hk⟩ := exists_mem_closedCell r x
  rw [hq k x hk]
  apply le_antisymm
  · refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove k)
    exact le_ciInf (fun l => hh_left k l x hk)
  · refine ciSup_le (fun k' => ?_)
    exact le_trans (ciInf_le (Set.finite_range _).bddBelow k) (hh_right k' k x hk)

end PierceBirkhoff
