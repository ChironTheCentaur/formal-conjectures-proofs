module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

open Filter


namespace Erdos651

def IsInGeneralPosition {k : ℕ} (X : Finset (ℝ^k)) : Prop :=
  ∀ Y ⊆ X, Y.card ≤ k + 1 → AffineIndependent ℝ ((↑) : ↥(Y : Set (ℝ^k)) → ℝ^k)

def HasConvexSubset {k : ℕ} (n : ℕ) (X : Finset (ℝ^k)) : Prop :=
  ∃ Y ⊆ X, Y.card = n ∧ ConvexIndependent ℝ ((↑) : ↥(Y : Set (ℝ^k)) → ℝ^k)

def cardSet (k n : ℕ) : Set ℕ :=
  {N | ∀ X : Finset (ℝ^k), IsInGeneralPosition X → N ≤ X.card → HasConvexSubset n X}

noncomputable def f (k n : ℕ) : ℕ := sInf (cardSet k n)

/-! ### Linear-algebra helpers -/

lemma wvs_eq {E ι : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset ι) (p : ι → E)
    (w : ι → ℝ) (hw : ∑ i ∈ s, w i = 0) : s.weightedVSub p w = ∑ i ∈ s, w i • p i := by
  rw [s.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero w p hw 0,
    Finset.weightedVSubOfPoint_apply]
  simp

lemma ai_wts {E : Type*} [AddCommGroup E] [Module ℝ E] {Y : Finset E}
    (h : AffineIndependent ℝ ((↑) : ↥(Y : Set E) → E)) (w : E → ℝ)
    (h1 : ∑ y ∈ Y, w y = 0) (h2 : ∑ y ∈ Y, w y • y = 0) : ∀ y ∈ Y, w y = 0 := by
  intro y hy
  have hs : ∑ i : ↥(Y : Set E), w i = 0 := by rw [Finset.sum_finset_coe]; exact h1
  refine h Finset.univ (fun i => w i) hs ?_ ⟨y, hy⟩ (Finset.mem_univ _)
  rw [wvs_eq _ _ _ hs, Finset.sum_finset_coe (fun y => w y • y)]
  exact h2

lemma ai_map {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : ι → E} (hp : AffineIndependent ℝ p) (π : E →ₗ[ℝ] F)
    (h : ∀ u ∈ vectorSpan ℝ (Set.range p), π u = 0 → u = 0) :
    AffineIndependent ℝ (π ∘ p) := by
  intro s w hw h0
  apply hp s w hw
  apply h _ (weightedVSub_mem_vectorSpan hw p)
  rw [wvs_eq s p w hw, map_sum]
  rw [wvs_eq s (π ∘ p) w hw] at h0
  simpa using h0

lemma avoid {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Finset (Submodule ℝ E))
    (hS : ∀ W ∈ S, W ≠ ⊤) : ∃ v : E, ∀ W ∈ S, v ∉ W := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert W0 S hW0 ih =>
    obtain ⟨v, hv⟩ := ih (fun W hW => hS W (Finset.mem_insert_of_mem hW))
    obtain ⟨u, hu⟩ : ∃ u, u ∉ W0 := by
      by_contra hcon
      exact hS W0 (Finset.mem_insert_self _ _)
        (eq_top_iff.2 fun x _ => not_not.1 fun hx => hcon ⟨x, hx⟩)
    have hfin : (⋃ W ∈ ((insert W0 S : Finset (Submodule ℝ E)) : Set (Submodule ℝ E)),
        {t : ℝ | v + t • u ∈ W}).Finite := by
      refine Set.Finite.biUnion (Finset.finite_toSet _) fun W hW => ?_
      refine Set.Subsingleton.finite fun t1 ht1 t2 ht2 => ?_
      by_contra hne
      have h1 : (t1 - t2) • u ∈ W := by
        have := W.sub_mem ht1 ht2
        rwa [show v + t1 • u - (v + t2 • u) = (t1 - t2) • u by rw [sub_smul]; abel] at this
      have huW : u ∈ W := by
        have := W.smul_mem (t1 - t2)⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at this
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hW) with rfl | hWS
      · exact hu huW
      · apply hv W hWS
        have := W.sub_mem ht1 (W.smul_mem t1 huW)
        simpa using this
    obtain ⟨t, ht⟩ := hfin.exists_notMem
    refine ⟨v + t • u, fun W hW hmem => ht ?_⟩
    exact Set.mem_biUnion (Finset.mem_coe.2 hW) hmem

lemma exists_inner_ne {k : ℕ} (S : Finset (ℝ^k)) (hS : ∀ c ∈ S, c ≠ 0) :
    ∃ w : ℝ^k, ∀ c ∈ S, inner ℝ w c ≠ 0 := by
  classical
  obtain ⟨w, hw⟩ := avoid (S.image fun c => LinearMap.ker (innerₛₗ ℝ c)) (by
    intro W hW htop
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hW
    have : c ∈ LinearMap.ker (innerₛₗ ℝ c) := by rw [htop]; exact Submodule.mem_top
    rw [LinearMap.mem_ker, innerₛₗ_apply_apply] at this
    exact hS c hc (inner_self_eq_zero.1 this))
  refine ⟨w, fun c hc => ?_⟩
  have := hw _ (Finset.mem_image_of_mem _ hc)
  rw [LinearMap.mem_ker, innerₛₗ_apply_apply] at this
  rwa [real_inner_comm]

/-- Two linear functionals giving a "generic" planar picture of a set in general position. -/
lemma exists_good_maps {k : ℕ} (hk : 2 ≤ k) (X : Finset (ℝ^k)) (hX : IsInGeneralPosition X) :
    ∃ φ ψ : ℝ^k →ₗ[ℝ] ℝ, (∀ x ∈ X, ∀ y ∈ X, φ x = φ y → x = y) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, φ x < φ y → φ y < φ z →
        ψ (φ (z - y) • (y - x) - φ (y - x) • (z - y)) ≠ 0) := by
  classical
  obtain ⟨w, hw⟩ := exists_inner_ne (((X ×ˢ X).image fun t => t.1 - t.2).erase 0)
    (fun c hc => (Finset.mem_erase.1 hc).1)
  let φ : ℝ^k →ₗ[ℝ] ℝ := innerₛₗ ℝ w
  have hφ : ∀ x ∈ X, ∀ y ∈ X, φ x = φ y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    have hmem : x - y ∈ ((X ×ˢ X).image fun t => t.1 - t.2).erase 0 :=
      Finset.mem_erase.2 ⟨sub_ne_zero.2 hne,
        Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩⟩
    apply hw _ hmem
    simp only [φ, innerₛₗ_apply_apply] at hxy
    rw [inner_sub_right, hxy, sub_self]
  have hd : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, φ x < φ y → φ y < φ z →
      φ (z - y) • (y - x) - φ (y - x) • (z - y) ≠ 0 := by
    intro x hx y hy z hz hxy hyz hd0
    have hxy' : x ≠ y := fun h => by rw [h] at hxy; exact lt_irrefl _ hxy
    have hyz' : y ≠ z := fun h => by rw [h] at hyz; exact lt_irrefl _ hyz
    have hxz' : x ≠ z := fun h => by rw [h] at hxy; exact lt_irrefl _ (hxy.trans hyz)
    have hsub : ({x, y, z} : Finset (ℝ^k)) ⊆ X := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have hai := hX _ hsub (Finset.card_le_three.trans (by omega))
    have hα : 0 < φ (z - y) := by rw [map_sub]; linarith
    have := ai_wts hai (fun p => if p = x then -φ (z - y) else
      if p = y then φ (z - y) + φ (y - x) else -φ (y - x)) ?_ ?_ x (by simp)
    · simp only [↓reduceIte] at this
      linarith
    · rw [Finset.sum_insert (by simp [hxy', hxz']), Finset.sum_insert (by simp [hyz']),
        Finset.sum_singleton]
      simp only [↓reduceIte, hxy'.symm, hxz'.symm, hyz'.symm]
      ring
    · rw [Finset.sum_insert (by simp [hxy', hxz']), Finset.sum_insert (by simp [hyz']),
        Finset.sum_singleton]
      simp only [↓reduceIte, hxy'.symm, hxz'.symm, hyz'.symm]
      rw [← hd0]
      module
  obtain ⟨w', hw'⟩ := exists_inner_ne
    (((X ×ˢ X ×ˢ X).filter (fun t => φ t.1 < φ t.2.1 ∧ φ t.2.1 < φ t.2.2)).image
      fun t => φ (t.2.2 - t.2.1) • (t.2.1 - t.1) - φ (t.2.1 - t.1) • (t.2.2 - t.2.1)) (by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hc
    simp only [Finset.mem_filter, Finset.mem_product] at ht
    exact hd _ ht.1.1 _ ht.1.2.1 _ ht.1.2.2 ht.2.1 ht.2.2)
  refine ⟨φ, innerₛₗ ℝ w', hφ, fun x hx y hy z hz hxy hyz => ?_⟩
  rw [innerₛₗ_apply_apply]
  exact hw' _ (Finset.mem_image.2 ⟨(x, y, z),
    Finset.mem_filter.2 ⟨by simp [hx, hy, hz], hxy, hyz⟩, rfl⟩)

lemma filter_image {α β : Type*} [DecidableEq β] (X : Finset α) (F : α → β)
    (hF : Set.InjOn F X) (Q : Finset β) (hQ : Q ⊆ X.image F) :
    (X.filter (fun x => F x ∈ Q)).image F = Q ∧ (X.filter (fun x => F x ∈ Q)).card = Q.card := by
  have h1 : (X.filter (fun x => F x ∈ Q)).image F = Q := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx
    · intro hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hQ hq)
      exact ⟨x, ⟨hx, hq⟩, rfl⟩
  refine ⟨h1, ?_⟩
  conv_rhs => rw [← h1]
  exact (Finset.card_image_of_injOn
    (Set.InjOn.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) hF)).symm

/-! ### Planar combinatorics: cups and caps -/

noncomputable def sl (p q : ℝ × ℝ) : ℝ := (q.2 - p.2) / (q.1 - p.1)

lemma m1 {p q r : ℝ × ℝ} (h1 : p.1 < q.1) (h2 : q.1 < r.1) (h : sl p q < sl q r) :
    sl p q < sl p r := by
  unfold sl at *
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h ⊢
  nlinarith

lemma m2 {p q r : ℝ × ℝ} (h1 : p.1 < q.1) (h2 : q.1 < r.1) (h : sl p q < sl q r) :
    sl p r < sl q r := by
  unfold sl at *
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h ⊢
  nlinarith

lemma m3 {p q r : ℝ × ℝ} (h1 : p.1 < q.1) (h2 : q.1 < r.1) (h : sl q r < sl p q) :
    sl p r < sl p q := by
  unfold sl at *
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h ⊢
  nlinarith

lemma m4 {p q r : ℝ × ℝ} (h1 : p.1 < q.1) (h2 : q.1 < r.1) (h : sl q r < sl p q) :
    sl q r < sl p r := by
  unfold sl at *
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h ⊢
  nlinarith

def Good (P : Finset (ℝ × ℝ)) : Prop :=
  (∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q) ∧
    ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p.1 < q.1 → q.1 < r.1 → sl p q ≠ sl q r

def IsCup (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ C, p.1 < q.1 → q.1 < r.1 → sl p q < sl q r

def IsCap (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ C, p.1 < q.1 → q.1 < r.1 → sl q r < sl p q

lemma Good.mono {P Q : Finset (ℝ × ℝ)} (h : Good P) (hQ : Q ⊆ P) : Good Q :=
  ⟨fun p hp q hq => h.1 p (hQ hp) q (hQ hq),
    fun p hp q hq r hr => h.2 p (hQ hp) q (hQ hq) r (hQ hr)⟩

lemma IsCup.mono {P Q : Finset (ℝ × ℝ)} (h : IsCup P) (hQ : Q ⊆ P) : IsCup Q :=
  fun p hp q hq r hr => h p (hQ hp) q (hQ hq) r (hQ hr)

lemma IsCap.mono {P Q : Finset (ℝ × ℝ)} (h : IsCap P) (hQ : Q ⊆ P) : IsCap Q :=
  fun p hp q hq r hr => h p (hQ hp) q (hQ hq) r (hQ hr)

lemma no_triple {C : Finset (ℝ × ℝ)} (hC : C.card = 2) {p q r : ℝ × ℝ} (hp : p ∈ C)
    (hq : q ∈ C) (hr : r ∈ C) (h1 : p.1 < q.1) (h2 : q.1 < r.1) : False := by
  have : 2 < C.card := Finset.two_lt_card.2 ⟨p, hp, q, hq, r, hr,
    fun h => by rw [h] at h1; exact lt_irrefl _ h1,
    fun h => by rw [h] at h1; linarith,
    fun h => by rw [h] at h2; exact lt_irrefl _ h2⟩
  omega

lemma cup_ext {C : Finset (ℝ × ℝ)} (hC : IsCup C)
    (hinj : ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q)
    {r q0 q1 : ℝ × ℝ} (hr : r ∈ C) (hq0 : q0 ∈ C) (hrq : r.1 < q0.1)
    (hmax : ∀ p ∈ C, p.1 ≤ q0.1) (h2 : ∀ p ∈ C, p ≠ q0 → p.1 ≤ r.1)
    (h01 : q0.1 < q1.1) (hs : sl r q0 < sl q0 q1) : IsCup (insert q1 C) := by
  have hA : ∀ p ∈ C, p.1 < q0.1 → sl p q0 ≤ sl r q0 := by
    intro p hp hpq
    rcases eq_or_ne p r with rfl | hpr
    · exact le_rfl
    · have hpr' : p.1 < r.1 := lt_of_le_of_ne (h2 p hp (fun h => by rw [h] at hpq; linarith))
        (fun h => hpr (hinj p hp r hr h))
      exact le_of_lt (m2 hpr' hrq (hC p hp r hr q0 hq0 hpr' hrq))
  have hB : ∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → sl p q < sl q q1 := by
    intro p hp q hq hpq
    by_cases hqq : q = q0
    · subst hqq
      exact lt_of_le_of_lt (hA p hp hpq) hs
    · have hq' : q.1 < q0.1 := lt_of_le_of_lt (h2 q hq hqq) hrq
      have e1 := hC p hp q hq q0 hq0 hpq hq'
      have e2 := hA q hq hq'
      have e3 := m1 hq' h01 (lt_of_le_of_lt e2 hs)
      linarith
  have hle : ∀ t ∈ insert q1 C, t.1 ≤ q1.1 := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact le_rfl
    · linarith [hmax t ht]
  intro p hp q hq s hs' hpq hqs
  have hpC : p ∈ C := by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · linarith [hle s hs']
    · exact hp
  have hqC : q ∈ C := by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · linarith [hle s hs']
    · exact hq
  rcases Finset.mem_insert.1 hs' with rfl | hsC
  · exact hB p hpC q hqC hpq
  · exact hC p hpC q hqC s hsC hpq hqs

lemma cap_ext {D : Finset (ℝ × ℝ)} (hD : IsCap D)
    (hinj : ∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 → p = q)
    {r q0 q1 : ℝ × ℝ} (hq0 : q0 ∈ D) (hq1 : q1 ∈ D) (h01 : q0.1 < q1.1)
    (hmin : ∀ p ∈ D, q0.1 ≤ p.1) (h2 : ∀ p ∈ D, p ≠ q0 → q1.1 ≤ p.1)
    (hr0 : r.1 < q0.1) (hs : sl q0 q1 < sl r q0) : IsCap (insert r D) := by
  have hA : ∀ s ∈ D, q0.1 < s.1 → sl q0 s ≤ sl q0 q1 := by
    intro s hs0 hqs
    rcases eq_or_ne s q1 with rfl | hsq
    · exact le_rfl
    · have hs' : q1.1 < s.1 := lt_of_le_of_ne (h2 s hs0 (fun h => by rw [h] at hqs; linarith))
        (fun h => hsq (hinj s hs0 q1 hq1 h.symm))
      exact le_of_lt (m3 h01 hs' (hD q0 hq0 q1 hq1 s hs0 h01 hs'))
  have hB : ∀ q ∈ D, ∀ s ∈ D, q.1 < s.1 → sl q s < sl r q := by
    intro q hq s hs0 hqs
    by_cases hqq : q = q0
    · subst hqq
      exact lt_of_le_of_lt (hA s hs0 hqs) hs
    · have hq' : q0.1 < q.1 := lt_of_lt_of_le h01 (h2 q hq hqq)
      have e1 := hD q0 hq0 q hq s hs0 hq' hqs
      have e2 := hA q hq hq'
      have e3 := m4 hr0 hq' (lt_of_le_of_lt e2 hs)
      linarith
  have hle : ∀ t ∈ insert r D, r.1 ≤ t.1 := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact le_rfl
    · linarith [hmin t ht]
  intro p hp q hq s hs' hpq hqs
  have hqD : q ∈ D := by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · linarith [hle p hp]
    · exact hq
  have hsD : s ∈ D := by
    rcases Finset.mem_insert.1 hs' with rfl | hs'
    · linarith [hle p hp]
    · exact hs'
  rcases Finset.mem_insert.1 hp with rfl | hpD
  · exact hB q hqD s hsD hqs
  · exact hD p hpD q hqD s hsD hpq hqs

/-- Erdős–Szekeres cups-and-caps theorem. -/
lemma es (a b : ℕ) : ∀ P : Finset (ℝ × ℝ), Good P → (a + b).choose a < P.card →
    (∃ C ⊆ P, C.card = a + 2 ∧ IsCup C) ∨ (∃ D ⊆ P, D.card = b + 2 ∧ IsCap D) := by
  classical
  induction a generalizing b with
  | zero =>
    intro P _ hc
    left
    simp only [zero_add, Nat.choose_zero_right] at hc
    obtain ⟨C, hCP, hCc⟩ := Finset.exists_subset_card_eq (show 2 ≤ P.card by omega)
    exact ⟨C, hCP, hCc, fun p hp q hq r hr h1 h2 => (no_triple hCc hp hq hr h1 h2).elim⟩
  | succ a iha =>
    induction b with
    | zero =>
      intro P _ hc
      right
      simp only [add_zero, Nat.choose_self] at hc
      obtain ⟨D, hDP, hDc⟩ := Finset.exists_subset_card_eq (show 2 ≤ P.card by omega)
      exact ⟨D, hDP, hDc, fun p hp q hq r hr h1 h2 => (no_triple hDc hp hq hr h1 h2).elim⟩
    | succ b ihb =>
      intro P hP hc
      have hpas : (a + 1 + (b + 1)).choose (a + 1) =
          (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
        rw [show a + 1 + (b + 1) = a + (b + 1) + 1 by omega, Nat.choose_succ_succ,
          show a + 1 + b = a + (b + 1) by omega]
      set E := P.filter (fun p => ∃ C ⊆ P, C.card = a + 2 ∧ IsCup C ∧ p ∈ C ∧
        ∀ t ∈ C, t.1 ≤ p.1) with hE
      have hEP : E ⊆ P := Finset.filter_subset _ _
      have hinj := hP.1
      by_cases hcase : (a + (b + 1)).choose a < (P \ E).card
      · rcases iha (b + 1) (P \ E) (hP.mono Finset.sdiff_subset) hcase with
          ⟨C, hC, hCc, hCup⟩ | ⟨D, hD, hDc, hDcap⟩
        · exfalso
          have hCne : C.Nonempty := by rw [← Finset.card_pos, hCc]; omega
          obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image C Prod.fst hCne
          have hpE : p ∈ E := Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 (hC hp)).1, C,
            hC.trans Finset.sdiff_subset, hCc, hCup, hp, hpmax⟩
          exact (Finset.mem_sdiff.1 (hC hp)).2 hpE
        · right
          exact ⟨D, hD.trans Finset.sdiff_subset, hDc, hDcap⟩
      · have hcard := Finset.card_sdiff_add_card_eq_card hEP
        have hEc : (a + 1 + b).choose (a + 1) < E.card := by omega
        rcases ihb E (hP.mono hEP) hEc with ⟨C, hC, hCc, hCup⟩ | ⟨D, hD, hDc, hDcap⟩
        · left
          exact ⟨C, hC.trans hEP, hCc, hCup⟩
        · have hDne : D.Nonempty := by rw [← Finset.card_pos, hDc]; omega
          obtain ⟨q0, hq0, hq0min⟩ := Finset.exists_min_image D Prod.fst hDne
          have hD1ne : (D.erase q0).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hq0, hDc]; omega
          obtain ⟨q1, hq1, hq1min⟩ := Finset.exists_min_image (D.erase q0) Prod.fst hD1ne
          obtain ⟨C, hCP, hCc, hCup, hq0C, hq0max⟩ := (Finset.mem_filter.1 (hD hq0)).2
          have hC1ne : (C.erase q0).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hq0C, hCc]; omega
          obtain ⟨r, hr, hrmax⟩ := Finset.exists_max_image (C.erase q0) Prod.fst hC1ne
          have hrC := Finset.mem_of_mem_erase hr
          have hq1D := Finset.mem_of_mem_erase hq1
          have hrq0 : r.1 < q0.1 := lt_of_le_of_ne (hq0max r hrC)
            (fun h => Finset.ne_of_mem_erase hr (hinj r (hCP hrC) q0 (hCP hq0C) h))
          have hq01 : q0.1 < q1.1 := lt_of_le_of_ne (hq0min q1 hq1D)
            (fun h => Finset.ne_of_mem_erase hq1
              (hinj q1 (hEP (hD hq1D)) q0 (hEP (hD hq0)) h.symm))
          rcases lt_or_gt_of_ne (hP.2 r (hCP hrC) q0 (hCP hq0C) q1 (hEP (hD hq1D)) hrq0 hq01)
            with hs | hs
          · left
            refine ⟨insert q1 C, Finset.insert_subset (hEP (hD hq1D)) hCP, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem (fun h => by linarith [hq0max q1 h]), hCc]
            · exact cup_ext hCup (fun p hp q hq h => hinj p (hCP hp) q (hCP hq) h) hrC hq0C
                hrq0 hq0max (fun p hp hne => hrmax p (Finset.mem_erase.2 ⟨hne, hp⟩)) hq01 hs
          · right
            refine ⟨insert r D, Finset.insert_subset (hCP hrC) (hD.trans hEP), ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem (fun h => by linarith [hq0min r h]), hDc]
            · exact cap_ext hDcap
                (fun p hp q hq h => hinj p (hEP (hD hp)) q (hEP (hD hq)) h) hq0 hq1D hq01
                hq0min (fun p hp hne => hq1min p (Finset.mem_erase.2 ⟨hne, hp⟩)) hrq0 hs

/-! ### From cups/caps to convex independence -/

def Exposed (Q : Finset (ℝ × ℝ)) : Prop :=
  ∀ q ∈ Q, ∃ α β : ℝ, ∀ q' ∈ Q, q' ≠ q → α * q.1 + β * q.2 < α * q'.1 + β * q'.2

lemma exists_between_finset (A B : Finset ℝ) (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∃ m, (∀ a ∈ A, a < m) ∧ ∀ b ∈ B, m < b := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨B.min' hB - 1, by simp, fun b hb => by linarith [B.min'_le b hb]⟩
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨A.max' hA + 1, fun a ha => by linarith [A.le_max' a ha], by simp⟩
    · have := h _ (A.max'_mem hA) _ (B.min'_mem hB)
      exact ⟨(A.max' hA + B.min' hB) / 2, fun a ha => by linarith [A.le_max' a ha],
        fun b hb => by linarith [B.min'_le b hb]⟩

lemma cup_exposed {Q : Finset (ℝ × ℝ)} (hinj : ∀ p ∈ Q, ∀ q ∈ Q, p.1 = q.1 → p = q)
    (hQ : IsCup Q) : Exposed Q := by
  classical
  intro q hq
  obtain ⟨m, hA, hB⟩ := exists_between_finset
    ((Q.filter (fun l => l.1 < q.1)).image (fun l => sl l q))
    ((Q.filter (fun r => q.1 < r.1)).image (fun r => sl q r)) (by
      simp only [Finset.mem_image, Finset.mem_filter]
      rintro _ ⟨l, ⟨hl, hlq⟩, rfl⟩ _ ⟨r, ⟨hr, hqr⟩, rfl⟩
      exact hQ l hl q hq r hr hlq hqr)
  refine ⟨-m, 1, fun q' hq' hne => ?_⟩
  rcases lt_trichotomy q'.1 q.1 with h | h | h
  · have := hA _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq', h⟩))
    unfold sl at this
    rw [div_lt_iff₀ (by linarith)] at this
    linarith
  · exact absurd (hinj q' hq' q hq h) hne
  · have := hB _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq', h⟩))
    unfold sl at this
    rw [lt_div_iff₀ (by linarith)] at this
    linarith

lemma cap_exposed {Q : Finset (ℝ × ℝ)} (hinj : ∀ p ∈ Q, ∀ q ∈ Q, p.1 = q.1 → p = q)
    (hQ : IsCap Q) : Exposed Q := by
  classical
  intro q hq
  obtain ⟨m, hA, hB⟩ := exists_between_finset
    ((Q.filter (fun r => q.1 < r.1)).image (fun r => sl q r))
    ((Q.filter (fun l => l.1 < q.1)).image (fun l => sl l q)) (by
      simp only [Finset.mem_image, Finset.mem_filter]
      rintro _ ⟨r, ⟨hr, hqr⟩, rfl⟩ _ ⟨l, ⟨hl, hlq⟩, rfl⟩
      exact hQ l hl q hq r hr hlq hqr)
  refine ⟨m, -1, fun q' hq' hne => ?_⟩
  rcases lt_trichotomy q'.1 q.1 with h | h | h
  · have := hB _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq', h⟩))
    unfold sl at this
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  · exact absurd (hinj q' hq' q hq h) hne
  · have := hA _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq', h⟩))
    unfold sl at this
    rw [div_lt_iff₀ (by linarith)] at this
    linarith

lemma pullback_exposed {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Finset E)
    (φ ψ : E →ₗ[ℝ] ℝ) (hinj : Set.InjOn (fun x => (φ x, ψ x)) X) (Q : Finset (ℝ × ℝ))
    (hQ : Q ⊆ X.image (fun x => (φ x, ψ x))) (hexp : Exposed Q) :
    ∃ Y ⊆ X, Y.card = Q.card ∧ ConvexIndependent ℝ ((↑) : ↥(Y : Set E) → E) := by
  classical
  obtain ⟨_, hcard⟩ := filter_image X _ hinj Q hQ
  refine ⟨_, Finset.filter_subset _ _, hcard, ?_⟩
  rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
  intro y hy hyc
  have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
  obtain ⟨α, β, hαβ⟩ := hexp _ hy'.2
  let g : E →ₗ[ℝ] ℝ := α • φ + β • ψ
  have hg : ∀ z, g z = α * φ z + β * ψ z := fun z => by simp [g]
  have hsub : (↑(X.filter fun x => (φ x, ψ x) ∈ Q) : Set E) \ {y} ⊆
      g ⁻¹' Set.Ioi (g y) := by
    intro z hz
    obtain ⟨hzY, hzy⟩ := hz
    have hz' := Finset.mem_filter.1 (Finset.mem_coe.1 hzY)
    have hne : (φ z, ψ z) ≠ (φ y, ψ y) := fun h => hzy (hinj hz'.1 hy'.1 h)
    have := hαβ _ hz'.2 hne
    simp only [Set.mem_preimage, Set.mem_Ioi, hg]
    exact this
  have := convexHull_min hsub ((convex_Ioi (g y)).linear_preimage g) hyc
  exact lt_irrefl (g y) this

/-! ### Generic projection from dimension `k + 1` to dimension `k` -/

lemma vectorSpan_ne_top {k : ℕ} (Z : Finset (ℝ^(k+1))) (hZ : Z.card ≤ k + 1) :
    vectorSpan ℝ (Z : Set (ℝ^(k+1))) ≠ ⊤ := by
  classical
  intro htop
  have hfr : Module.finrank ℝ (vectorSpan ℝ (Z : Set (ℝ^(k+1)))) = k + 1 := by
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  rcases Nat.eq_zero_or_pos Z.card with h0 | hpos
  · rw [Finset.card_eq_zero.1 h0, Finset.coe_empty, vectorSpan_empty, finrank_bot] at hfr
    omega
  · obtain ⟨m, hm⟩ : ∃ m, Z.card = m + 1 := ⟨Z.card - 1, by omega⟩
    have := finrank_vectorSpan_image_finset_le ℝ (id : ℝ^(k+1) → ℝ^(k+1)) Z hm
    rw [Finset.image_id] at this
    omega

lemma exists_proj {k : ℕ} (v : ℝ^(k+1)) (hv : v ≠ 0) :
    ∃ π : ℝ^(k+1) →ₗ[ℝ] ℝ^k, ∀ u, π u = 0 → ∃ c : ℝ, u = c • v := by
  have : Fact (Module.finrank ℝ (ℝ^(k+1)) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  let K : Submodule ℝ (ℝ^(k+1)) := Submodule.span ℝ {v}
  have hfr : Module.finrank ℝ Kᗮ = Module.finrank ℝ (ℝ^k) := by
    rw [Submodule.finrank_orthogonal_span_singleton (n := k) hv, finrank_euclideanSpace_fin]
  let e := LinearEquiv.ofFinrankEq Kᗮ (ℝ^k) hfr
  refine ⟨e.toLinearMap ∘ₗ (Kᗮ.orthogonalProjectionOnto).toLinearMap, fun u hu => ?_⟩
  have h1 : Kᗮ.orthogonalProjectionOnto u = 0 := by
    simpa using hu
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  exact ⟨c, hc.symm⟩

lemma cardSet_subset {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : cardSet k n ⊆ cardSet (k + 1) n := by
  classical
  intro N hN X hX hcard
  obtain ⟨v, hv⟩ := avoid ((X.powerset.filter (fun Z => Z.card ≤ k + 1)).image
      (fun Z : Finset (ℝ^(k+1)) => vectorSpan ℝ (Z : Set (ℝ^(k+1))))) (by
    intro W hW
    obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.1 hW
    exact vectorSpan_ne_top Z (Finset.mem_filter.1 hZ).2)
  have hvZ : ∀ Z ⊆ X, Z.card ≤ k + 1 → v ∉ vectorSpan ℝ (Z : Set (ℝ^(k+1))) :=
    fun Z hZ hc =>
      hv _ (Finset.mem_image.2 ⟨Z, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hZ, hc⟩, rfl⟩)
  have hv0 : v ≠ 0 := by
    intro h
    apply hvZ ∅ (Finset.empty_subset _) (by simp)
    rw [h]
    exact Submodule.zero_mem _
  obtain ⟨π, hπ⟩ := exists_proj v hv0
  have key : ∀ Z ⊆ X, Z.card ≤ k + 1 →
      ∀ u ∈ vectorSpan ℝ (Z : Set (ℝ^(k+1))), π u = 0 → u = 0 := by
    intro Z hZ hc u hu hπu
    obtain ⟨c, rfl⟩ := hπ u hπu
    by_cases hc0 : c = 0
    · simp [hc0]
    · exfalso
      apply hvZ Z hZ hc
      have := Submodule.smul_mem _ c⁻¹ hu
      rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  have hinj : Set.InjOn π X := by
    intro x hx y hy hxy
    have hsub : ({x, y} : Finset (ℝ^(k+1))) ⊆ X := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have := key _ hsub ((Finset.card_le_two).trans (by omega)) (x - y)
      (vsub_mem_vectorSpan ℝ (by simp) (by simp)) (by rw [map_sub, hxy, sub_self])
    exact sub_eq_zero.1 this
  have hX'card : (X.image π).card = X.card := Finset.card_image_of_injOn hinj
  have hX'gp : IsInGeneralPosition (X.image π) := by
    intro Z' hZ' hZ'c
    obtain ⟨himg, hcardZ⟩ := filter_image X π hinj Z' hZ'
    have hZX : X.filter (fun x => π x ∈ Z') ⊆ X := Finset.filter_subset _ _
    have hZc : (X.filter (fun x => π x ∈ Z')).card ≤ k + 1 := by rw [hcardZ]; exact hZ'c
    have hai := hX _ hZX (hZc.trans (Nat.le_succ _))
    have hai2 := (ai_map hai π (by rw [Subtype.range_coe]; exact key _ hZX hZc)).range
    have hrange : Set.range (π ∘ ((↑) : ↥((X.filter (fun x => π x ∈ Z') : Finset (ℝ^(k+1))) :
        Set (ℝ^(k+1))) → ℝ^(k+1))) = (Z' : Set (ℝ^k)) := by
      rw [Set.range_comp, Subtype.range_coe, ← Finset.coe_image, himg]
    rw [hrange] at hai2
    exact hai2
  obtain ⟨Y', hY'X', hY'c, hY'ci⟩ := hN (X.image π) hX'gp (by rw [hX'card]; exact hcard)
  obtain ⟨_, hcardY⟩ := filter_image X π hinj Y' hY'X'
  refine ⟨X.filter (fun x => π x ∈ Y'), Finset.filter_subset _ _, by rw [hcardY, hY'c], ?_⟩
  rw [convexIndependent_set_iff_notMem_convexHull_sdiff] at hY'ci ⊢
  intro y hy hyc
  have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
  apply hY'ci (π y) (Finset.mem_coe.2 hy'.2)
  have h1 : π y ∈ π '' convexHull ℝ
      ((↑(X.filter fun x => π x ∈ Y') : Set (ℝ^(k+1))) \ {y}) := ⟨y, hyc, rfl⟩
  rw [LinearMap.image_convexHull] at h1
  refine convexHull_mono ?_ h1
  rintro _ ⟨z, ⟨hzY, hzy⟩, rfl⟩
  have hz' := Finset.mem_filter.1 (Finset.mem_coe.1 hzY)
  exact ⟨Finset.mem_coe.2 hz'.2, fun h => hzy (hinj hz'.1 hy'.1 h)⟩

/-! ### Main theorems -/

theorem nonempty_cardSet {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : (cardSet k n).Nonempty := by
  classical
  refine ⟨(n + n).choose n + 1, fun X hX hcard => ?_⟩
  obtain ⟨φ, ψ, hφ, hψ⟩ := exists_good_maps hk X hX
  have hinj : Set.InjOn (fun x => (φ x, ψ x)) X :=
    fun x hx y hy h => hφ x hx y hy (congrArg Prod.fst h)
  have hgood : Good (X.image fun x => (φ x, ψ x)) := by
    constructor
    · intro p hp q hq hpq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
      rw [hφ x hx y hy hpq]
    · intro p hp q hq r hr h1 h2 heq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr
      simp only at h1 h2
      apply hψ x hx y hy z hz h1 h2
      unfold sl at heq
      simp only at heq
      rw [div_eq_div_iff (by linarith) (by linarith)] at heq
      simp only [map_sub, map_smul, smul_eq_mul]
      linear_combination heq
  have hcardP : (X.image fun x => (φ x, ψ x)).card = X.card := Finset.card_image_of_injOn hinj
  have hlt : (n + n).choose n < (X.image fun x => (φ x, ψ x)).card := by omega
  have hinjP := hgood.1
  rcases es n n _ hgood hlt with ⟨C, hCP, hCc, hC⟩ | ⟨C, hCP, hCc, hC⟩
  · obtain ⟨Q, hQC, hQc⟩ := Finset.exists_subset_card_eq (show n ≤ C.card by omega)
    obtain ⟨Y, hYX, hYc, hYci⟩ := pullback_exposed X φ ψ hinj Q (hQC.trans hCP)
      (cup_exposed (fun p hp q hq h => hinjP p (hCP (hQC hp)) q (hCP (hQC hq)) h)
        (hC.mono hQC))
    exact ⟨Y, hYX, hYc.trans hQc, hYci⟩
  · obtain ⟨Q, hQC, hQc⟩ := Finset.exists_subset_card_eq (show n ≤ C.card by omega)
    obtain ⟨Y, hYX, hYc, hYci⟩ := pullback_exposed X φ ψ hinj Q (hQC.trans hCP)
      (cap_exposed (fun p hp q hq h => hinjP p (hCP (hQC hp)) q (hCP (hQC hq)) h)
        (hC.mono hQC))
    exact ⟨Y, hYX, hYc.trans hQc, hYci⟩

theorem erdos_651.variants.antitone {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : f (k + 1) n ≤ f k n :=
  Nat.sInf_le (cardSet_subset (by omega) n (Nat.sInf_mem (nonempty_cardSet hk n)))

end Erdos651
