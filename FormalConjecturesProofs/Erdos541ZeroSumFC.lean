module

public import Mathlib

@[expose] public section

open Filter

namespace Erdos541

section Helpers

/-- The finset of all subset sums (including the empty sum `0`) of `a` over `s`. -/
private def subsetSums {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (a : ι → G) : Finset G :=
  s.powerset.image (fun T => ∑ i ∈ T, a i)

private lemma mem_subsetSums {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    {s : Finset ι} {a : ι → G} {x : G} :
    x ∈ subsetSums s a ↔ ∃ T ⊆ s, ∑ i ∈ T, a i = x := by
  simp [subsetSums]

private lemma zero_mem_subsetSums {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (a : ι → G) : (0 : G) ∈ subsetSums s a :=
  mem_subsetSums.mpr ⟨∅, Finset.empty_subset s, by simp⟩

private lemma sum_mem_subsetSums {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (a : ι → G) : (∑ i ∈ s, a i) ∈ subsetSums s a :=
  mem_subsetSums.mpr ⟨s, Finset.Subset.rfl, rfl⟩

private lemma subsetSums_mono {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    {s t : Finset ι} {a : ι → G} (hst : s ⊆ t) :
    subsetSums s a ⊆ subsetSums t a :=
  Finset.image_subset_image (Finset.powerset_mono.mpr hst)

private lemma subsetSums_eq_union_shift {ι G : Type*} [DecidableEq ι] [AddCommMonoid G] [DecidableEq G]
    {s : Finset ι} {a : ι → G} {i₀ : ι} (hi₀ : i₀ ∈ s) :
    subsetSums s a =
      subsetSums (s.erase i₀) a ∪ (subsetSums (s.erase i₀) a).image (a i₀ + ·) := by
  ext x
  simp only [mem_subsetSums, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨T, hTs, rfl⟩
    by_cases h : i₀ ∈ T
    · right
      refine ⟨∑ i ∈ T.erase i₀, a i, ⟨T.erase i₀, Finset.erase_subset_erase i₀ hTs, rfl⟩, ?_⟩
      rw [Finset.add_sum_erase _ _ h]
    · left
      exact ⟨T, fun j hj => Finset.mem_erase.mpr ⟨fun hje => h (hje ▸ hj), hTs hj⟩, rfl⟩
  · rintro (⟨T, hT, rfl⟩ | ⟨y, ⟨T, hT, rfl⟩, rfl⟩)
    · exact ⟨T, hT.trans (Finset.erase_subset _ _), rfl⟩
    · have hiT : i₀ ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
      refine ⟨insert i₀ T, Finset.insert_subset_iff.mpr ⟨hi₀, hT.trans (Finset.erase_subset _ _)⟩, ?_⟩
      rw [Finset.sum_insert hiT]

/-- Pigeonhole on prefix sums: in any finite additive abelian group `G`, any indexed family
over a finset of cardinality at least `|G|` has a nonempty zero-sum subset. -/
private lemma exists_nonempty_zero_sum {ι G : Type*} [AddCommGroup G] [Fintype G]
    (s : Finset ι) (a : ι → G) (hs : Fintype.card G ≤ s.card) :
    ∃ W ⊆ s, W.Nonempty ∧ ∑ i ∈ W, a i = 0 := by
  classical
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hs
  set n := Fintype.card G
  let e : Fin n ≃ t := (Fintype.equivFinOfCardEq (by simp [htc])).symm
  let pref : Fin (n + 1) → G := fun k => ∑ j : Fin n with j.val < k.val, a (e j).val
  have hlt : Fintype.card G < Fintype.card (Fin (n + 1)) := by simp [n]
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hlt
  wlog hlt_k : k₁.val < k₂.val generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm heq.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt_k) (Fin.val_ne_of_ne hne).symm)
  let I : Finset (Fin n) := Finset.univ.filter (fun j => k₁.val ≤ j.val ∧ j.val < k₂.val)
  let W : Finset ι := I.image (fun j => (e j).val)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact hts (e j).property
  · have hmem : (⟨k₁.val, lt_of_lt_of_le hlt_k (Nat.lt_succ_iff.mp k₂.isLt)⟩ : Fin n) ∈ I := by
      simp [I, hlt_k]
    exact ⟨_, Finset.mem_image_of_mem _ hmem⟩
  · have hinj : Set.InjOn (fun j : Fin n => (e j).val) ↑I := fun j₁ _ j₂ _ h =>
      e.injective (Subtype.ext h)
    rw [Finset.sum_image hinj]
    let A : Finset (Fin n) := Finset.univ.filter (fun j => j.val < k₁.val)
    let B : Finset (Fin n) := Finset.univ.filter (fun j => j.val < k₂.val)
    have hdisj : Disjoint A I := by
      rw [Finset.disjoint_left]
      intro j hjA hjI
      simp only [A, I, Finset.mem_filter, Finset.mem_univ, true_and] at hjA hjI
      omega
    have hunion : A ∪ I = B := by
      ext j
      simp only [A, I, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hsum : ∑ j ∈ A, a (e j).val + ∑ j ∈ I, a (e j).val = ∑ j ∈ B, a (e j).val := by
      rw [← Finset.sum_union hdisj, hunion]
    have heq' : ∑ j ∈ A, a (e j).val = ∑ j ∈ B, a (e j).val := heq
    rw [heq'] at hsum
    exact add_left_cancel (hsum.trans (add_zero _).symm)

/-- Helper: injectivity of `k ↦ k • g` on `{k | k < addOrderOf g}`. -/
private lemma nsmul_injOn_range_addOrderOf {G : Type*} [AddCommGroup G] (g : G) :
    Set.InjOn (fun k : ℕ => k • g) (Finset.range (addOrderOf g) : Set ℕ) := by
  have aux : ∀ k₁ k₂ : ℕ, k₁ < addOrderOf g → k₂ < addOrderOf g →
      k₁ • g = k₂ • g → k₁ ≤ k₂ → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ heq hle
    have hsub : (k₂ - k₁) • g = 0 := by
      have h1 : k₁ • g + (k₂ - k₁) • g = k₂ • g := by
        rw [← add_nsmul, Nat.add_sub_cancel' hle]
      rw [heq] at h1
      exact add_left_cancel (h1.trans (add_zero _).symm)
    have hdvd : addOrderOf g ∣ (k₂ - k₁) := addOrderOf_dvd_of_nsmul_eq_zero hsub
    have hzero : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  intro k₁ hk₁ k₂ hk₂ heq
  dsimp only at heq
  simp only [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
  rcases le_total k₁ k₂ with hle | hle
  · exact aux k₁ k₂ hk₁ hk₂ heq hle
  · exact (aux k₂ k₁ hk₂ hk₁ heq.symm hle).symm

/-- Helper: every element of `AddSubgroup.zmultiples g` in a finite group is `k • g`
for some `k < addOrderOf g`. -/
private lemma exists_nsmul_lt_addOrderOf {G : Type*} [AddCommGroup G] [Fintype G]
    {g x : G} (hx : x ∈ AddSubgroup.zmultiples g) :
    ∃ k < addOrderOf g, k • g = x := by
  obtain ⟨z, rfl⟩ := hx
  have hd_pos : 0 < addOrderOf g :=
    addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g)
  set d := addOrderOf g
  have hmod_nonneg : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (by positivity)
  have hmod_lt : z % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos z (by positivity)
  refine ⟨(z % (d : ℤ)).toNat, by omega, ?_⟩
  have hcast : ((z % (d : ℤ)).toNat : ℤ) = z % (d : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  rw [← natCast_zsmul, hcast]
  have hdiv : (d : ℤ) * (z / (d : ℤ)) + z % (d : ℤ) = z := Int.mul_ediv_add_emod z d
  have hdg : (d : ℤ) • g = 0 := by
    rw [natCast_zsmul]
    exact addOrderOf_nsmul_eq_zero g
  calc
    (z % (d : ℤ)) • g = ((d : ℤ) * (z / (d : ℤ))) • g + (z % (d : ℤ)) • g := by
      rw [mul_comm, mul_zsmul, hdg, smul_zero, zero_add]
    _ = ((d : ℤ) * (z / (d : ℤ)) + z % (d : ℤ)) • g := (add_zsmul _ _ _).symm
    _ = z • g := by rw [hdiv]

/-- **Universal Savchev–Chen Theorem** (for any finite additive abelian group `G`):
If `a` is zero-sum-free on a nonempty finset `s` and `|subsetSums s a| ≤ 2 |s| - 1`,
then all values `a i` (`i ∈ s`) are positive integer multiples `c i • g` of a single element `g`
with `∑ i ∈ s, c i = |subsetSums s a| - 1 < addOrderOf g` and
`subsetSums s a = {0, g, 2g, ..., (∑ c i) g}`. -/
private lemma universal_savchev_chen {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    ∀ n : ℕ, ∀ (s : Finset ι) (a : ι → G),
      s.card = n → s.Nonempty →
      (∀ T ⊆ s, T.Nonempty → ∑ i ∈ T, a i ≠ 0) →
      (subsetSums s a).card ≤ 2 * s.card - 1 →
      ∃ g : G, ∃ c : ι → ℕ,
        (∀ i ∈ s, 1 ≤ c i) ∧
        (∀ i ∈ s, a i = c i • g) ∧
        (∑ i ∈ s, c i = (subsetSums s a).card - 1) ∧
        (∑ i ∈ s, c i < addOrderOf g) ∧
        (subsetSums s a = (Finset.range (∑ i ∈ s, c i + 1)).image (· • g)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s a hcard hs hzsf hsig
    -- First, total sum σ is in subsetSums s a but not in subsetSums (s.erase i) a
    set σ := ∑ i ∈ s, a i
    have hσ_ne : σ ≠ 0 := hzsf s Finset.Subset.rfl hs
    have hσ_not_mem : ∀ i ∈ s, σ ∉ subsetSums (s.erase i) a := by
      intro i hi hmem
      obtain ⟨T, hT, hsum⟩ := mem_subsetSums.mp hmem
      have hTs : T ⊆ s := hT.trans (Finset.erase_subset _ _)
      have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
      have hne : (s \ T).Nonempty := ⟨i, Finset.mem_sdiff.mpr ⟨hi, hiT⟩⟩
      have hzero : ∑ j ∈ s \ T, a j = 0 := by
        have h1 := Finset.sum_sdiff hTs (f := a)
        rw [hsum] at h1
        exact add_right_cancel (h1.trans (zero_add σ).symm)
      exact hzsf (s \ T) Finset.sdiff_subset hne hzero
    have hstep_ge : ∀ i ∈ s, (subsetSums (s.erase i) a).card + 1 ≤ (subsetSums s a).card := by
      intro i hi
      have hsub : subsetSums (s.erase i) a ⊆ (subsetSums s a).erase σ := by
        intro y hy
        exact Finset.mem_erase.mpr ⟨fun hyσ => hσ_not_mem i hi (hyσ ▸ hy),
          subsetSums_mono (Finset.erase_subset i s) hy⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (sum_mem_subsetSums s a)] at hc
      have hpos : 1 ≤ (subsetSums s a).card :=
        Finset.one_le_card.mpr ⟨0, zero_mem_subsetSums s a⟩
      omega
    -- Case split: either some element increases |subsetSums| by ≥ 2, or every element increases by 1
    by_cases hcase : ∃ i₀ ∈ s, (subsetSums (s.erase i₀) a).card + 2 ≤ (subsetSums s a).card
    · -- Case 1: ∃ i₀ ∈ s with Δ(i₀) ≥ 2
      obtain ⟨i₀, hi₀, hΔ⟩ := hcase
      set s' := s.erase i₀
      have hs'_card : s'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hi₀, hcard]
      have hn_ge2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by
          have : 1 ≤ s.card := Finset.one_le_card.mpr hs
          omega
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hn1)
        have h2 : (subsetSums {j} a).card = 2 := by
          have hne0 : a j ≠ 0 := by
            simpa using hzsf {j} Finset.Subset.rfl (Finset.singleton_nonempty j)
          have heq : subsetSums {j} a = {0, a j} := by
            ext x
            simp only [mem_subsetSums, Finset.subset_singleton_iff, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨T, rfl | rfl, rfl⟩ <;> simp
            · rintro (rfl | rfl)
              · exact ⟨∅, Or.inl rfl, by simp⟩
              · exact ⟨{j}, Or.inr rfl, by simp⟩
          rw [heq, Finset.card_pair hne0.symm]
        simp only [Finset.card_singleton] at hsig
        omega
      have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by omega)
      have hzsf' : ∀ T ⊆ s', T.Nonempty → ∑ i ∈ T, a i ≠ 0 :=
        fun T hT => hzsf T (hT.trans (Finset.erase_subset _ _))
      have hsig' : (subsetSums s' a).card ≤ 2 * s'.card - 1 := by omega
      obtain ⟨g, c', hc'_pos, hc'_eq, hc'_sum, hc'_ord, hc'_img⟩ :=
        ih (n - 1) (by omega) s' a hs'_card hs'_ne hzsf' hsig'
      set S_sum := ∑ i ∈ s', c' i
      set d := addOrderOf g
      have hS_ge : n - 1 ≤ S_sum := by
        calc
          n - 1 = s'.card := hs'_card.symm
          _ = ∑ _i ∈ s', 1 := by simp
          _ ≤ ∑ i ∈ s', c' i := Finset.sum_le_sum hc'_pos
      have hsig'_card : (subsetSums s' a).card = S_sum + 1 := by
        have hpos : 1 ≤ (subsetSums s' a).card :=
          Finset.one_le_card.mpr ⟨0, zero_mem_subsetSums s' a⟩
        omega
      have hunion : subsetSums s a =
          subsetSums s' a ∪ (subsetSums s' a).image (a i₀ + ·) :=
        subsetSums_eq_union_shift hi₀
      have hshift_card : ((subsetSums s' a).image (a i₀ + ·)).card = (subsetSums s' a).card :=
        Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
      -- Subcase 1a: a i₀ ∉ zmultiples g
      by_cases hmem_g : a i₀ ∈ AddSubgroup.zmultiples g
      · -- Subcase 1b: a i₀ = k • g with 1 ≤ k < d
        obtain ⟨k, hk_lt, hk_eq⟩ := exists_nsmul_lt_addOrderOf hmem_g
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          rw [hk0', zero_nsmul] at hk_eq
          exact hzsf {i₀} (Finset.singleton_subset_iff.mpr hi₀) (Finset.singleton_nonempty i₀)
            (by simpa using hk_eq.symm)
        -- Show S_sum + k < d
        have hSk_lt : S_sum + k < d := by
          by_contra hge
          have hdk_le : d - k ≤ S_sum := by omega
          have hdk_mem : (d - k) • g ∈ subsetSums s' a := by
            rw [hc'_img]
            exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
          obtain ⟨T, hTs', hTsum⟩ := mem_subsetSums.mp hdk_mem
          have hi₀T : i₀ ∉ T := fun h => (Finset.mem_erase.mp (hTs' h)).1 rfl
          have hzero : ∑ i ∈ insert i₀ T, a i = 0 := by
            rw [Finset.sum_insert hi₀T, hTsum, ← hk_eq, ← add_nsmul,
              Nat.add_sub_cancel' (Nat.le_of_lt hk_lt)]
            exact addOrderOf_nsmul_eq_zero g
          exact hzsf (insert i₀ T)
            (Finset.insert_subset_iff.mpr ⟨hi₀, hTs'.trans (Finset.erase_subset _ _)⟩)
            (Finset.insert_nonempty _ _) hzero
        -- Show k ≤ S_sum + 1
        have hk_le : k ≤ S_sum + 1 := by
          by_contra hgt
          have hdisj : Disjoint (subsetSums s' a) ((subsetSums s' a).image (a i₀ + ·)) := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            rw [hc'_img] at hy1
            obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hy1
            obtain ⟨z, hz, hz_eq⟩ := Finset.mem_image.mp hy2
            rw [hc'_img] at hz
            obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hz
            simp only [Finset.mem_range] at hm₁ hm₂
            have heq_smul : (k + m₂) • g = m₁ • g := by
              rw [add_nsmul, hk_eq, hz_eq]
            have hm_eq := nsmul_injOn_range_addOrderOf g
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
              heq_smul
            omega
          have htot : (subsetSums s a).card = 2 * (S_sum + 1) := by
            rw [hunion, Finset.card_union_of_disjoint hdisj, hshift_card, hsig'_card]
            omega
          omega
        -- Build c on s
        let c : ι → ℕ := fun i => if i = i₀ then k else c' i
        have hc_sum : ∑ i ∈ s, c i = k + S_sum := by
          rw [← Finset.add_sum_erase s c hi₀]
          have h1 : c i₀ = k := by simp [c]
          have h2 : ∑ i ∈ s', c i = S_sum := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [c, (Finset.mem_erase.mp hi).1]
          rw [h1, h2]
        have hrange_eq : subsetSums s a = (Finset.range (∑ i ∈ s, c i + 1)).image (· • g) := by
          rw [hc_sum, hunion, hc'_img]
          ext y
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro (⟨m, hm, rfl⟩ | ⟨z, ⟨m, hm, rfl⟩, rfl⟩)
            · exact ⟨m, by omega, rfl⟩
            · refine ⟨k + m, by omega, ?_⟩
              rw [add_nsmul, hk_eq]
          · rintro ⟨m, hm, rfl⟩
            by_cases hms : m ≤ S_sum
            · left; exact ⟨m, by omega, rfl⟩
            · right
              refine ⟨(m - k) • g, ⟨m - k, by omega, rfl⟩, ?_⟩
              rw [← hk_eq, ← add_nsmul, Nat.add_sub_cancel' (by omega)]
        have hsig_eq : (subsetSums s a).card = k + S_sum + 1 := by
          rw [hrange_eq, hc_sum, Finset.card_image_of_injOn]
          · simp
          · intro m₁ hm₁ m₂ hm₂ heq
            exact nsmul_injOn_range_addOrderOf g
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by
                have := Finset.mem_range.mp (Finset.mem_coe.mp hm₁); omega)))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by
                have := Finset.mem_range.mp (Finset.mem_coe.mp hm₂); omega)))
              heq
        refine ⟨g, c, ?_, ?_, ?_, ?_, hrange_eq⟩
        · intro i hi
          by_cases h : i = i₀
          · subst h; simp [c, hk_pos]
          · simp [c, h, hc'_pos i (Finset.mem_erase.mpr ⟨h, hi⟩)]
        · intro i hi
          by_cases h : i = i₀
          · subst h; simp [c, hk_eq]
          · simp [c, h, hc'_eq i (Finset.mem_erase.mpr ⟨h, hi⟩)]
        · omega
        · omega
      · -- Subcase 1a: a i₀ ∉ zmultiples g → disjoint!
        have hdisj : Disjoint (subsetSums s' a) ((subsetSums s' a).image (a i₀ + ·)) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rw [hc'_img] at hy1
          obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hy1
          obtain ⟨z, hz, hz_eq⟩ := Finset.mem_image.mp hy2
          rw [hc'_img] at hz
          obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp hz
          apply hmem_g
          refine ⟨(m₁ : ℤ) - (m₂ : ℤ), ?_⟩
          dsimp only
          rw [sub_zsmul, natCast_zsmul, natCast_zsmul, ← sub_eq_add_neg]
          exact (eq_sub_of_add_eq hz_eq).symm
        have htot : (subsetSums s a).card = 2 * (S_sum + 1) := by
          rw [hunion, Finset.card_union_of_disjoint hdisj, hshift_card, hsig'_card]
          omega
        omega
    · -- Case 2: ∀ i ∈ s, Δ(i) = 1 → a is constant on s!
      push Not at hcase
      have hΔ1 : ∀ i ∈ s, (subsetSums (s.erase i) a).card = (subsetSums s a).card - 1 := by
        intro i hi
        have h1 := hstep_ge i hi
        have h2 := hcase i hi
        omega
      set A := (subsetSums s a).erase σ
      have hA_eq : ∀ i ∈ s, subsetSums (s.erase i) a = A := by
        intro i hi
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          exact Finset.mem_erase.mpr ⟨fun hyσ => hσ_not_mem i hi (hyσ ▸ hy),
            subsetSums_mono (Finset.erase_subset i s) hy⟩
        · rw [Finset.card_erase_of_mem (sum_mem_subsetSums s a), hΔ1 i hi]
      have h0A : (0 : G) ∈ A :=
        Finset.mem_erase.mpr ⟨hσ_ne.symm, zero_mem_subsetSums s a⟩
      have hσA : σ ∉ A := Finset.notMem_erase σ _
      have h0_not_shift : ∀ i ∈ s, (0 : G) ∉ A.image (a i + ·) := by
        intro i hi hmem
        obtain ⟨y, hyA, hy0⟩ := Finset.mem_image.mp hmem
        rw [← hA_eq i hi] at hyA
        obtain ⟨T, hT, rfl⟩ := mem_subsetSums.mp hyA
        have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
        have hzero : ∑ j ∈ insert i T, a j = 0 := by
          rw [Finset.sum_insert hiT]; exact hy0
        exact hzsf (insert i T)
          (Finset.insert_subset_iff.mpr ⟨hi, hT.trans (Finset.erase_subset _ _)⟩)
          (Finset.insert_nonempty _ _) hzero
      have hshift_eq : ∀ i ∈ s, A.image (a i + ·) = insert σ (A.erase 0) := by
        intro i hi
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          have hy_ne0 : y ≠ 0 := fun h0 => h0_not_shift i hi (h0 ▸ hy)
          have hy_sig : y ∈ subsetSums s a := by
            rw [subsetSums_eq_union_shift hi, hA_eq i hi]
            exact Finset.mem_union_right _ hy
          by_cases hyσ : y = σ
          · exact Finset.mem_insert.mpr (Or.inl hyσ)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hy_ne0,
              Finset.mem_erase.mpr ⟨hyσ, hy_sig⟩⟩))
        · have hcard_lhs : (A.image (a i + ·)).card = A.card :=
            Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
          have hσ_not_erase : σ ∉ A.erase 0 := fun h => hσA (Finset.mem_of_mem_erase h)
          rw [hcard_lhs, Finset.card_insert_of_notMem hσ_not_erase,
            Finset.card_erase_of_mem h0A]
          have hpos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨0, h0A⟩
          omega
      have hconst : ∀ i ∈ s, ∀ j ∈ s, a i = a j := by
        intro i hi j hj
        by_contra hne
        set h := a i - a j
        have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne
        have heq_img : A.image (a i + ·) = A.image (a j + ·) := by
          rw [hshift_eq i hi, hshift_eq j hj]
        have hstabA : ∀ x, x ∈ A ↔ h + x ∈ A := by
          intro x
          have h1 : a i + x ∈ A.image (a i + ·) ↔ a i + x ∈ A.image (a j + ·) := by
            rw [heq_img]
          simp only [Finset.mem_image] at h1
          constructor
          · intro hx
            obtain ⟨y, hyA, hy_eq⟩ := h1.mp ⟨x, hx, rfl⟩
            have : y = h + x := by
              have : a j + y = a j + (h + x) := by
                rw [hy_eq]; dsimp only [h]; abel
              exact add_left_cancel this
            rwa [← this]
          · intro hhx
            obtain ⟨y, hyA, hy_eq⟩ := h1.mpr ⟨h + x, hhx, by dsimp only [h]; abel⟩
            have : y = x := add_left_cancel hy_eq
            rwa [← this]
        have hh_in_A : h ∈ A := by
          have := (hstabA 0).mp h0A
          simpa using this
        have hh_in_img : h ∈ A.image (a i + ·) := by
          rw [hshift_eq i hi]
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hh_ne, hh_in_A⟩))
        obtain ⟨y, hyA, hy_eq⟩ := Finset.mem_image.mp hh_in_img
        have hy_sub_in_A : y - h ∈ A := by
          rw [hstabA]
          simpa using hyA
        have h0_in_img : (0 : G) ∈ A.image (a i + ·) := by
          refine Finset.mem_image.mpr ⟨y - h, hy_sub_in_A, ?_⟩
          calc
            a i + (y - h) = (a i + y) - h := by abel
            _ = h - h := by rw [hy_eq]
            _ = 0 := sub_self h
        exact h0_not_shift i hi h0_in_img
      obtain ⟨i₀, hi₀⟩ := hs
      set g := a i₀
      have hall : ∀ i ∈ s, a i = g := fun i hi => hconst i hi i₀ hi₀
      have hord_gt : s.card < addOrderOf g := by
        by_contra hle
        have hd_pos : 0 < addOrderOf g :=
          addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g)
        obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_lt hle)
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        have hzero : ∑ i ∈ T, a i = 0 := by
          calc
            ∑ i ∈ T, a i = ∑ _i ∈ T, g := Finset.sum_congr rfl (fun i hi => hall i (hTs hi))
            _ = T.card • g := by simp
            _ = (addOrderOf g) • g := by rw [hTc]
            _ = 0 := addOrderOf_nsmul_eq_zero g
        exact hzsf T hTs hTne hzero
      have hrange : subsetSums s a = (Finset.range (s.card + 1)).image (· • g) := by
        ext y
        simp only [mem_subsetSums, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨T, hTs, rfl⟩
          refine ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_card hTs), ?_⟩
          calc
            T.card • g = ∑ _i ∈ T, g := by simp
            _ = ∑ i ∈ T, a i := Finset.sum_congr rfl (fun i hi => (hall i (hTs hi)).symm)
        · rintro ⟨k, hk, rfl⟩
          obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq (Nat.lt_succ_iff.mp hk)
          refine ⟨T, hTs, ?_⟩
          calc
            ∑ i ∈ T, a i = ∑ _i ∈ T, g := Finset.sum_congr rfl (fun i hi => hall i (hTs hi))
            _ = T.card • g := by simp
            _ = k • g := by rw [hTc]
      have hsig_card : (subsetSums s a).card = s.card + 1 := by
        rw [hrange, Finset.card_image_of_injOn]
        · simp
        · intro m₁ hm₁ m₂ hm₂ heq
          exact nsmul_injOn_range_addOrderOf g
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by
              have := Finset.mem_range.mp (Finset.mem_coe.mp hm₁); omega)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by
              have := Finset.mem_range.mp (Finset.mem_coe.mp hm₂); omega)))
            heq
      refine ⟨g, fun _ => 1, fun _ _ => le_rfl, fun i hi => by simp [hall i hi], ?_, ?_, ?_⟩
      · simp [hsig_card]
      · simpa using hord_gt
      · simpa using hrange

/-- Corollary: a zero-sum-free sequence of length `|G| - 1` in any finite additive abelian group `G`
of order `|G| ≥ 2` is constant. -/
private lemma zsf_card_eq_sub_one_const {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G]
    [DecidableEq G] (s : Finset ι) (a : ι → G)
    (hG : 2 ≤ Fintype.card G) (hs : s.card = Fintype.card G - 1)
    (hzsf : ∀ T ⊆ s, T.Nonempty → ∑ i ∈ T, a i ≠ 0) :
    ∃ g : G, ∀ i ∈ s, a i = g := by
  by_cases hG2 : Fintype.card G = 2
  · have hs1 : s.card = 1 := by omega
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hs1
    exact ⟨a i₀, fun i hi => by simp [Finset.mem_singleton.mp hi]⟩
  · have hG3 : 3 ≤ Fintype.card G := by omega
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hsig : (subsetSums s a).card ≤ 2 * s.card - 1 := by
      have hle : (subsetSums s a).card ≤ Fintype.card G := Finset.card_le_univ _
      omega
    obtain ⟨g, c, hc_pos, hc_eq, _, hc_ord, _⟩ :=
      universal_savchev_chen s.card s a rfl hs_ne hzsf hsig
    have hord_le : addOrderOf g ≤ Fintype.card G :=
      Nat.le_of_dvd (by omega) addOrderOf_dvd_card
    have hsum_le : ∑ i ∈ s, c i ≤ s.card := by omega
    have hall1 : ∀ i ∈ s, c i = 1 := by
      intro i hi
      by_contra hne1
      have hge2 : 2 ≤ c i := by have := hc_pos i hi; omega
      have hsum_ge : s.card + 1 ≤ ∑ j ∈ s, c j := by
        rw [← Finset.add_sum_erase s c hi]
        have hrest : s.card - 1 ≤ ∑ j ∈ s.erase i, c j := by
          calc
            s.card - 1 = (s.erase i).card := (Finset.card_erase_of_mem hi).symm
            _ = ∑ _j ∈ s.erase i, 1 := by simp
            _ ≤ ∑ j ∈ s.erase i, c j :=
              Finset.sum_le_sum (fun j hj => hc_pos j (Finset.mem_of_mem_erase hj))
        have hs1 : 1 ≤ s.card := by omega
        omega
      omega
    exact ⟨g, fun i hi => by rw [hc_eq i hi, hall1 i hi, one_nsmul]⟩

/-- **Savchev–Chen Theorem in `ZMod n`**:
Every zero-sum-free sequence of length `> n / 2` in `ZMod n` can be scaled by a unit
`u : (ZMod n)ˣ` so that its positive integer representatives sum to `< n`. -/
private lemma savchev_chen_zmod {ι : Type*} [DecidableEq ι] {n : ℕ} [NeZero n]
    (s : Finset ι) (a : ι → ZMod n)
    (hzsf : ∀ T ⊆ s, T.Nonempty → ∑ i ∈ T, a i ≠ 0)
    (hcard : n < 2 * s.card) :
    ∃ u : (ZMod n)ˣ,
      (∀ i ∈ s, 1 ≤ ((u : ZMod n) * a i).val) ∧
      ∑ i ∈ s, ((u : ZMod n) * a i).val < n := by
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hsig : (subsetSums s a).card ≤ 2 * s.card - 1 := by
    have hle : (subsetSums s a).card ≤ Fintype.card (ZMod n) := Finset.card_le_univ _
    rw [ZMod.card] at hle
    omega
  obtain ⟨g, c, hc_pos, hc_eq, _, hc_ord, _⟩ :=
    universal_savchev_chen s.card s a rfl hs_ne hzsf hsig
  have hS_ge : s.card ≤ ∑ i ∈ s, c i := by
    calc
      s.card = ∑ _i ∈ s, 1 := by simp
      _ ≤ ∑ i ∈ s, c i := Finset.sum_le_sum hc_pos
  have hord_dvd : addOrderOf g ∣ n := by
    simpa [ZMod.card] using (addOrderOf_dvd_card (x := g))
  have hord_eq : addOrderOf g = n := by
    obtain ⟨k, hk⟩ := hord_dvd
    have hk_pos : 1 ≤ k := by
      rcases k with _ | k
      · simp at hk; omega
      · omega
    have hk_le : k ≤ 1 := by
      by_contra hge2
      have : 2 * addOrderOf g ≤ n := by nlinarith
      omega
    have hk1 : k = 1 := by omega
    nlinarith
  -- Show Nat.Coprime g.val n
  have hcop : Nat.Coprime g.val n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd g.val n
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hn_pos
    have hd_g : d ∣ g.val := Nat.gcd_dvd_left _ _
    have hd_n : d ∣ n := Nat.gcd_dvd_right _ _
    have hzero : (n / d) • g = 0 := by
      rw [← ZMod.natCast_zmod_val g, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      obtain ⟨k, hk⟩ := hd_g
      refine ⟨k, ?_⟩
      calc
        n / d * g.val = n / d * (d * k) := by rw [hk]
        _ = (n / d * d) * k := by ring
        _ = n * k := by rw [Nat.div_mul_cancel hd_n]
    have hdvd : n ∣ (n / d) := by
      have h1 := addOrderOf_dvd_of_nsmul_eq_zero hzero
      rwa [hord_eq] at h1
    have hle : n ≤ n / d := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn_pos hd_n) hd_pos) hdvd
    have hmul : n * d ≤ n := by
      calc
        n * d ≤ (n / d) * d := Nat.mul_le_mul_right d hle
        _ = n := Nat.div_mul_cancel hd_n
    nlinarith
  let gu : (ZMod n)ˣ := ZMod.unitOfCoprime g.val hcop
  have hgu : (gu : ZMod n) = g := by
    simp [gu, ZMod.coe_unitOfCoprime]
  have hval : ∀ i ∈ s, (((gu⁻¹ : (ZMod n)ˣ) : ZMod n) * a i).val = c i := by
    intro i hi
    have hmul : (((gu⁻¹ : (ZMod n)ˣ) : ZMod n) * a i) = (c i : ZMod n) := by
      rw [hc_eq i hi, nsmul_eq_mul, ← mul_assoc, mul_comm _ (c i : ZMod n), mul_assoc,
        ← hgu, Units.inv_mul, mul_one]
    rw [hmul, ZMod.val_natCast_of_lt]
    have hci_le : c i ≤ ∑ j ∈ s, c j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    omega
  refine ⟨gu⁻¹, ?_, ?_⟩
  · intro i hi
    rw [hval i hi]
    exact hc_pos i hi
  · rw [Finset.sum_congr rfl hval]
    exact hord_eq ▸ hc_ord

/-- Extending a zero-sum-free sequence by `-x` for any `x ∉ subsetSums s a`:
if `n < 2 * (s.card + 1)`, then Savchev–Chen yields a unit scaling with sum `≤ n - 2`. -/
private lemma savchev_chen_zmod_extend {ι : Type*} [DecidableEq ι] {n : ℕ} [NeZero n]
    (s : Finset ι) (a : ι → ZMod n) {x : ZMod n}
    (hzsf : ∀ T ⊆ s, T.Nonempty → ∑ i ∈ T, a i ≠ 0)
    (hx : x ∉ subsetSums s a)
    (hcard : n < 2 * (s.card + 1)) :
    ∃ u : (ZMod n)ˣ,
      (∀ i ∈ s, 1 ≤ ((u : ZMod n) * a i).val) ∧
      ∑ i ∈ s, ((u : ZMod n) * a i).val ≤ n - 2 := by
  let s' : Finset (Option ι) := insert none (s.image some)
  let a' : Option ι → ZMod n := fun o => match o with
    | none => -x
    | some i => a i
  have hnone : (none : Option ι) ∉ s.image some := by simp
  have hs'_card : s'.card = s.card + 1 := by
    rw [Finset.card_insert_of_notMem hnone, Finset.card_image_of_injective _ (Option.some_injective ι)]
  have hzsf' : ∀ T ⊆ s', T.Nonempty → ∑ o ∈ T, a' o ≠ 0 := by
    intro T hTs' hTne hzero
    by_cases hmem : (none : Option ι) ∈ T
    · let T₀ : Finset ι := (T.erase none).preimage some (fun _ _ _ _ h => Option.some.inj h)
      have hT₀_sub : T₀ ⊆ s := by
        intro i hi
        have h1 := Finset.mem_preimage.mp hi
        have h2 := hTs' (Finset.mem_of_mem_erase h1)
        rcases Finset.mem_insert.mp h2 with h | h
        · exact absurd h (by simp)
        · obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp h
          exact Option.some.inj hje ▸ hj
      have hT_eq : T.erase none = T₀.image some := by
        ext o
        rcases o with _ | i
        · simp
        · simp only [Finset.mem_erase, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
            Finset.mem_image]
          exact ⟨fun h => ⟨i, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨by simp, h⟩), rfl⟩,
            fun ⟨j, hj, hje⟩ => Option.some.inj hje ▸ Finset.mem_of_mem_erase (Finset.mem_preimage.mp hj)⟩
      have hsum_eq : ∑ i ∈ T₀, a i = x := by
        have h1 : a' none + ∑ o ∈ T.erase none, a' o = 0 := by
          rw [Finset.add_sum_erase _ _ hmem, hzero]
        rw [hT_eq, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at h1
        change -x + ∑ i ∈ T₀, a i = 0 at h1
        exact neg_add_eq_zero.mp h1 |>.symm
      exact hx (mem_subsetSums.mpr ⟨T₀, hT₀_sub, hsum_eq⟩)
    · let T₀ : Finset ι := T.preimage some (fun _ _ _ _ h => Option.some.inj h)
      have hT₀_sub : T₀ ⊆ s := by
        intro i hi
        have h1 := hTs' (Finset.mem_preimage.mp hi)
        rcases Finset.mem_insert.mp h1 with h | h
        · exact absurd h (by simp)
        · obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp h
          exact Option.some.inj hje ▸ hj
      have hT_eq : T = T₀.image some := by
        ext o
        rcases o with _ | i
        · simp [hmem]
        · simp only [Finset.mem_image]
          exact ⟨fun h => ⟨i, Finset.mem_preimage.mpr h, rfl⟩,
            fun ⟨j, hj, hje⟩ => Option.some.inj hje ▸ Finset.mem_preimage.mp hj⟩
      have hT₀_ne : T₀.Nonempty := by
        obtain ⟨o, ho⟩ := hTne
        rcases o with _ | i
        · exact absurd ho hmem
        · exact ⟨i, Finset.mem_preimage.mpr ho⟩
      have hsum_eq : ∑ i ∈ T₀, a i = 0 := by
        have h1 := hzero
        rw [hT_eq, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at h1
        exact h1
      exact hzsf T₀ hT₀_sub hT₀_ne hsum_eq
  obtain ⟨u, hu_pos, hu_sum⟩ := savchev_chen_zmod s' a' hzsf' (by omega)
  refine ⟨u, ?_, ?_⟩
  · intro i hi
    exact hu_pos (some i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
  · have h1 : ((u : ZMod n) * a' none).val + ∑ o ∈ s.image some, ((u : ZMod n) * a' o).val < n := by
      simpa [s', Finset.sum_insert hnone] using hu_sum
    have h2 : ∑ o ∈ s.image some, ((u : ZMod n) * a' o).val =
        ∑ i ∈ s, ((u : ZMod n) * a i).val := by
      rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have h3 : 1 ≤ ((u : ZMod n) * a' none).val := hu_pos none (Finset.mem_insert_self _ _)
    omega

/-- Helper: if `∀ i ∈ s, 1 ≤ b i` and `∑ i ∈ s, b i = s.card`, then `∀ i ∈ s, b i = 1`. -/
private lemma eq_one_of_sum_eq_card {ι : Type*} {s : Finset ι} {b : ι → ℕ}
    (hb : ∀ i ∈ s, 1 ≤ b i) (hsum : ∑ i ∈ s, b i = s.card) :
    ∀ i ∈ s, b i = 1 := by
  classical
  intro i hi
  by_contra hne
  have hge2 : 2 ≤ b i := by have := hb i hi; omega
  have hrest : s.card - 1 ≤ ∑ j ∈ s.erase i, b j := by
    calc
      s.card - 1 = (s.erase i).card := (Finset.card_erase_of_mem hi).symm
      _ = ∑ _j ∈ s.erase i, 1 := by simp
      _ ≤ ∑ j ∈ s.erase i, b j :=
        Finset.sum_le_sum (fun j hj => hb j (Finset.mem_of_mem_erase hj))
  have htot := Finset.add_sum_erase s b hi
  have hs1 : 1 ≤ s.card := Finset.one_le_card.mpr ⟨i, hi⟩
  omega

/-- Property that a finset of positive integers has no gaps in its subset sums, and every
sum `≥ 2` is realized by a subset of cardinality `≥ 2`. -/
private def IsGapless {ι : Type*} (s : Finset ι) (b : ι → ℕ) : Prop :=
  (∀ k, 1 ≤ k → k ≤ ∑ i ∈ s, b i → ∃ A ⊆ s, A.Nonempty ∧ ∑ i ∈ A, b i = k) ∧
  (∀ k, 2 ≤ k → k ≤ ∑ i ∈ s, b i → ∃ A ⊆ s, 2 ≤ A.card ∧ ∑ i ∈ A, b i = k)

/-- **Gapless Sum Lemma (Strict & Borderline)**:
For any nonempty finset `s` of `ℓ` positive integers with `S = ∑_{i ∈ s} b i ≤ 2 ℓ - 1`,
either `IsGapless s b` holds, or `S = 2 ℓ - 1`, `2 ≤ ℓ`, and the multiset of values is either
`(1, 2, 2, ..., 2)` or `(1, 1, ..., 1, ℓ)`. -/
private lemma nat_gapless_or_extremal {ι : Type*} [DecidableEq ι] :
    ∀ ℓ : ℕ, ∀ (s : Finset ι) (b : ι → ℕ),
      s.card = ℓ → 1 ≤ ℓ →
      (∀ i ∈ s, 1 ≤ b i) →
      ∑ i ∈ s, b i ≤ 2 * ℓ - 1 →
      IsGapless s b ∨
      (∑ i ∈ s, b i = 2 * ℓ - 1 ∧ 2 ≤ ℓ ∧
        ∃ i₁ ∈ s, b i₁ = 1 ∧ ∀ i ∈ s.erase i₁, b i = 2) ∨
      (∑ i ∈ s, b i = 2 * ℓ - 1 ∧ 2 ≤ ℓ ∧
        ∃ i₁ ∈ s, b i₁ = ℓ ∧ ∀ i ∈ s.erase i₁, b i = 1) := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    intro s b hcard hℓ hb hsum
    by_cases hℓ1 : ℓ = 1
    · left
      obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hℓ1)
      have hb0 : b i₀ = 1 := by
        have := hb i₀ (Finset.mem_singleton_self i₀)
        simp only [Finset.sum_singleton] at hsum
        omega
      refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
      · simp only [Finset.sum_singleton, hb0] at hk2
        exact ⟨{i₀}, Finset.Subset.rfl, Finset.singleton_nonempty i₀, by simp [hb0]; omega⟩
      · simp only [Finset.sum_singleton, hb0] at hk2
        omega
    · have hℓ2 : 2 ≤ ℓ := by omega
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i_max, hi_max, hmax⟩ := Finset.exists_max_image s b hs_ne
      set M := b i_max
      set s' := s.erase i_max
      set S' := ∑ i ∈ s', b i
      have hs'_card : s'.card = ℓ - 1 := by rw [Finset.card_erase_of_mem hi_max, hcard]
      have htot : M + S' = ∑ i ∈ s, b i := Finset.add_sum_erase s b hi_max
      by_cases hM1 : M = 1
      · -- All elements are 1
        left
        have hall1 : ∀ i ∈ s, b i = 1 := fun i hi =>
          le_antisymm (hM1 ▸ hmax i hi) (hb i hi)
        have hS_eq : ∑ i ∈ s, b i = s.card := by
          calc
            ∑ i ∈ s, b i = ∑ _i ∈ s, 1 := Finset.sum_congr rfl hall1
            _ = s.card := by simp
        refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
        · rw [hS_eq] at hk2
          obtain ⟨A, hAs, hAc⟩ := Finset.exists_subset_card_eq hk2
          refine ⟨A, hAs, Finset.card_pos.mp (by omega), ?_⟩
          calc
            ∑ i ∈ A, b i = ∑ _i ∈ A, 1 := Finset.sum_congr rfl (fun i hi => hall1 i (hAs hi))
            _ = k := by simp [hAc]
        · rw [hS_eq] at hk2
          obtain ⟨A, hAs, hAc⟩ := Finset.exists_subset_card_eq hk2
          refine ⟨A, hAs, by omega, ?_⟩
          calc
            ∑ i ∈ A, b i = ∑ _i ∈ A, 1 := Finset.sum_congr rfl (fun i hi => hall1 i (hAs hi))
            _ = k := by simp [hAc]
      · have hM2 : 2 ≤ M := by have := hb i_max hi_max; omega
        have hS'_ge : ℓ - 1 ≤ S' := by
          calc
            ℓ - 1 = s'.card := hs'_card.symm
            _ = ∑ _i ∈ s', 1 := by simp
            _ ≤ ∑ i ∈ s', b i := Finset.sum_le_sum (fun i hi => hb i (Finset.mem_of_mem_erase hi))
        by_cases hjump : S' + 1 ≤ M
        · -- Option 2: S = 2ℓ - 1, S' = ℓ - 1, M = ℓ
          right; right
          have hS'_eq : S' = s'.card := by omega
          have hM_eq : M = ℓ := by omega
          refine ⟨by omega, hℓ2, i_max, hi_max, hM_eq, ?_⟩
          exact eq_one_of_sum_eq_card (fun i hi => hb i (Finset.mem_of_mem_erase hi)) hS'_eq
        · -- M ≤ S', apply IH to s'
          have hM_le : M ≤ S' := by omega
          have hS'_le : S' ≤ 2 * (ℓ - 1) - 1 := by omega
          rcases ih (ℓ - 1) (by omega) s' b hs'_card (by omega)
              (fun i hi => hb i (Finset.mem_of_mem_erase hi)) hS'_le with
            ⟨hG1, hG2⟩ | ⟨hS'_eq, hℓ'_ge, i₁, hi₁, hbi₁, hrest⟩ |
            ⟨hS'_eq, hℓ'_ge, i₁, hi₁, hbi₁, hrest⟩
          · -- s' is gapless → s is gapless!
            left
            refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
            · by_cases hkS' : k ≤ S'
              · obtain ⟨A, hAs', hAne, hAsum⟩ := hG1 k hk1 hkS'
                exact ⟨A, hAs'.trans (Finset.erase_subset _ _), hAne, hAsum⟩
              · obtain ⟨A, hAs', hAne, hAsum⟩ := hG1 (k - M) (by omega) (by omega)
                have hni : i_max ∉ A := fun h => (Finset.mem_erase.mp (hAs' h)).1 rfl
                refine ⟨insert i_max A,
                  Finset.insert_subset_iff.mpr ⟨hi_max, hAs'.trans (Finset.erase_subset _ _)⟩,
                  Finset.insert_nonempty _ _, ?_⟩
                rw [Finset.sum_insert hni, hAsum]
                omega
            · by_cases hkS' : k ≤ S'
              · obtain ⟨A, hAs', hAc, hAsum⟩ := hG2 k hk1 hkS'
                exact ⟨A, hAs'.trans (Finset.erase_subset _ _), hAc, hAsum⟩
              · obtain ⟨A, hAs', hAne, hAsum⟩ := hG1 (k - M) (by omega) (by omega)
                have hni : i_max ∉ A := fun h => (Finset.mem_erase.mp (hAs' h)).1 rfl
                refine ⟨insert i_max A,
                  Finset.insert_subset_iff.mpr ⟨hi_max, hAs'.trans (Finset.erase_subset _ _)⟩, ?_, ?_⟩
                · rw [Finset.card_insert_of_notMem hni]
                  have := Finset.one_le_card.mpr hAne
                  omega
                · rw [Finset.sum_insert hni, hAsum]
                  omega
          · -- s' is Option 1 → M = 2, s is Option 1
            right; left
            have hM_eq2 : M = 2 := by omega
            refine ⟨by omega, hℓ2, i₁, Finset.mem_of_mem_erase hi₁, hbi₁, ?_⟩
            intro i hi
            by_cases him : i = i_max
            · subst him; exact hM_eq2
            · exact hrest i (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,
                Finset.mem_erase.mpr ⟨him, Finset.mem_of_mem_erase hi⟩⟩)
          · -- s' is Option 2 → M = 2 and ℓ - 1 ≤ M = 2 → ℓ = 3, s is Option 1!
            right; left
            have hM_eq2 : M = 2 := by omega
            have hbi₁_le : b i₁ ≤ M := hmax i₁ (Finset.mem_of_mem_erase hi₁)
            have hℓ_eq3 : ℓ = 3 := by omega
            have hs'_e_card : (s'.erase i₁).card = 1 := by
              rw [Finset.card_erase_of_mem hi₁, hs'_card]; omega
            obtain ⟨i₂, hi₂_eq⟩ := Finset.card_eq_one.mp hs'_e_card
            have hi₂_mem : i₂ ∈ s'.erase i₁ := by rw [hi₂_eq]; simp
            have hi₂_s : i₂ ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₂_mem)
            refine ⟨by omega, hℓ2, i₂, hi₂_s, hrest i₂ hi₂_mem, ?_⟩
            intro i hi
            by_cases him : i = i_max
            · subst him; exact hM_eq2
            · by_cases hi1 : i = i₁
              · subst hi1; omega
              · have himem : i ∈ s'.erase i₁ :=
                  Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨him, Finset.mem_of_mem_erase hi⟩⟩
                rw [hi₂_eq, Finset.mem_singleton] at himem
                exact absurd himem (Finset.mem_erase.mp hi).1

private lemma nat_gapless_of_lt {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {b : ι → ℕ} (hs : s.Nonempty)
    (hb : ∀ i ∈ s, 1 ≤ b i) (hsum : ∑ i ∈ s, b i < 2 * s.card - 1) :
    IsGapless s b := by
  have hℓ : 1 ≤ s.card := Finset.one_le_card.mpr hs
  rcases nat_gapless_or_extremal s.card s b rfl hℓ hb (by omega) with
    h | ⟨heq, _, _⟩ | ⟨heq, _, _⟩
  · exact h
  · omega
  · omega

private lemma opt1_sums_ge_two {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {b : ι → ℕ} {i₁ : ι}
    (hi₁ : i₁ ∈ s) (hb1 : b i₁ = 1) (hrest : ∀ i ∈ s.erase i₁, b i = 2)
    {k : ℕ} (hk3 : 3 ≤ k) (hkmax : k ≤ 2 * s.card - 1) :
    ∃ A ⊆ s, 2 ≤ A.card ∧ ∑ i ∈ A, b i = k := by
  have herase_card : (s.erase i₁).card = s.card - 1 := Finset.card_erase_of_mem hi₁
  by_cases heven : k % 2 = 0
  · have ht_le : k / 2 ≤ (s.erase i₁).card := by omega
    obtain ⟨A, hAsub, hAc⟩ := Finset.exists_subset_card_eq ht_le
    refine ⟨A, hAsub.trans (Finset.erase_subset _ _), by omega, ?_⟩
    calc
      ∑ i ∈ A, b i = ∑ _i ∈ A, 2 := Finset.sum_congr rfl (fun i hi => hrest i (hAsub hi))
      _ = A.card * 2 := by simp
      _ = k := by omega
  · have ht_le : (k - 1) / 2 ≤ (s.erase i₁).card := by omega
    obtain ⟨A', hA'sub, hA'c⟩ := Finset.exists_subset_card_eq ht_le
    have hni₁ : i₁ ∉ A' := fun h => (Finset.mem_erase.mp (hA'sub h)).1 rfl
    refine ⟨insert i₁ A',
      Finset.insert_subset_iff.mpr ⟨hi₁, hA'sub.trans (Finset.erase_subset _ _)⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hni₁]; omega
    · rw [Finset.sum_insert hni₁, hb1]
      have hsumA' : ∑ i ∈ A', b i = A'.card * 2 := by
        calc
          ∑ i ∈ A', b i = ∑ _i ∈ A', 2 := Finset.sum_congr rfl (fun i hi => hrest i (hA'sub hi))
          _ = A'.card * 2 := by simp
      omega

private lemma opt2_sums_ge_two {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {b : ι → ℕ} {i₁ : ι}
    (hi₁ : i₁ ∈ s) (hb1 : b i₁ = s.card) (hrest : ∀ i ∈ s.erase i₁, b i = 1)
    {k : ℕ} (hk2 : 2 ≤ k) (hkmax : k ≤ 2 * s.card - 1) (hkne : k ≠ s.card) :
    ∃ A ⊆ s, 2 ≤ A.card ∧ ∑ i ∈ A, b i = k := by
  have herase_card : (s.erase i₁).card = s.card - 1 := Finset.card_erase_of_mem hi₁
  by_cases hlt : k < s.card
  · obtain ⟨A, hAsub, hAc⟩ := Finset.exists_subset_card_eq (n := k) (s := s.erase i₁) (by omega)
    refine ⟨A, hAsub.trans (Finset.erase_subset _ _), by omega, ?_⟩
    calc
      ∑ i ∈ A, b i = ∑ _i ∈ A, 1 := Finset.sum_congr rfl (fun i hi => hrest i (hAsub hi))
      _ = k := by simp [hAc]
  · obtain ⟨A', hA'sub, hA'c⟩ :=
      Finset.exists_subset_card_eq (n := k - s.card) (s := s.erase i₁) (by omega)
    have hni₁ : i₁ ∉ A' := fun h => (Finset.mem_erase.mp (hA'sub h)).1 rfl
    refine ⟨insert i₁ A',
      Finset.insert_subset_iff.mpr ⟨hi₁, hA'sub.trans (Finset.erase_subset _ _)⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hni₁]; omega
    · rw [Finset.sum_insert hni₁, hb1]
      have hsumA' : ∑ i ∈ A', b i = A'.card := by
        calc
          ∑ i ∈ A', b i = ∑ _i ∈ A', 1 := Finset.sum_congr rfl (fun i hi => hrest i (hA'sub hi))
          _ = A'.card := by simp
      omega

/-- Helper: if `range f ⊆ {x, y}`, then `(Set.range f).ncard ≤ 2`. -/
private lemma ncard_range_le_two_of_pair {α β : Type*} (f : α → β) (x y : β)
    (h : ∀ i, f i = x ∨ f i = y) : (Set.range f).ncard ≤ 2 := by
  have hsub : Set.range f ⊆ {x, y} := by
    rintro _ ⟨i, rfl⟩
    exact h i
  calc
    (Set.range f).ncard ≤ ({x, y} : Set β).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ({y} : Set β).ncard + 1 := Set.ncard_insert_le x {y}
    _ = 2 := by simp

/-- Helper: multiplying a `ZMod p`-valued sequence by a unit preserves `(Set.range a).ncard`. -/
private lemma range_ncard_unit_mul {p : ℕ} (a : Fin p → ZMod p) (u : (ZMod p)ˣ) :
    (Set.range (fun i => (u : ZMod p) * a i)).ncard = (Set.range a).ncard := by
  have heq : Set.range (fun i => (u : ZMod p) * a i) =
      (fun x => (u : ZMod p) * x) '' Set.range a := by
    ext z; simp
  rw [heq]
  exact Set.ncard_image_of_injective _ (fun x y hxy => by
    have h1 := congrArg (fun t => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * t) hxy
    simpa [← mul_assoc] using h1)

/-- Helper: multiplying a Graham sequence by a unit preserves the unique-length zero-sum property. -/
private lemma graham_unit_mul {p r : ℕ} {a : Fin p → ZMod p} (u : (ZMod p)ˣ)
    (ha : ∀ S : Finset (Fin p), S ≠ ∅ → ∑ i ∈ S, a i = 0 → S.card = r) :
    ∀ S : Finset (Fin p), S ≠ ∅ → ∑ i ∈ S, (u : ZMod p) * a i = 0 → S.card = r := by
  intro S hSne hsum
  apply ha S hSne
  rw [← Finset.mul_sum] at hsum
  have h1 := congrArg (fun t => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * t) hsum
  simpa [← mul_assoc] using h1

/-- Unified solver when `U = Wᶜ` is gapless (`2 * r - 1 ≤ p`, `s = ∑_{U} val ≤ p - 1`).
Covers Case 1 (`2r < p`), Case B Branch 2 (`2r = p`), and Case A Branch 2 Subcase A2.0 (`2r = p + 1`). -/
private lemma solve_from_U_good {p r : ℕ} [NeZero p]
    {a : Fin p → ZMod p}
    (hr2 : 2 ≤ r) (h2r : 2 * r - 1 ≤ p)
    (ha : ∀ S : Finset (Fin p), S ≠ ∅ → ∑ i ∈ S, a i = 0 → S.card = r)
    (hnonzero : ∀ i, a i ≠ 0)
    {W : Finset (Fin p)} (hW_card : W.card = r) (hW_sum : ∑ i ∈ W, a i = 0)
    (hgap : IsGapless Wᶜ (fun i => (a i).val)) :
    (Set.range a).ncard ≤ 2 := by
  set U := Wᶜ
  set b : Fin p → ℕ := fun i => (a i).val
  set s := ∑ j ∈ U, b j
  have hb_pos : ∀ i, 1 ≤ b i := by
    intro i
    have h0 : (a i).val ≠ 0 := fun h => hnonzero i ((ZMod.val_eq_zero (a i)).mp h)
    change 1 ≤ (a i).val
    omega
  have hb_lt : ∀ i, b i < p := fun i => ZMod.val_lt (a i)
  have hU_card : U.card = p - r := by
    rw [Finset.card_compl, Fintype.card_fin, hW_card]
  have hs_ge : p - r ≤ s := by
    calc
      p - r = U.card := hU_card.symm
      _ = ∑ _j ∈ U, 1 := by simp
      _ ≤ ∑ j ∈ U, b j := Finset.sum_le_sum (fun j _ => hb_pos j)
  have hW_case : ∀ i ∈ W, b i = 1 ∨ (s = p - r ∧ b i = p - r + 1) := by
    intro i hiW
    by_cases h1 : b i = 1
    · exact Or.inl h1
    · by_cases hle_s : b i ≤ s
      · -- 2 ≤ b i ≤ s → replace i by A ⊆ U with A.card ≥ 2
        obtain ⟨A, hAU, hAc, hAsum⟩ := hgap.2 (b i) (by have := hb_pos i; omega) hle_s
        have hdisj : Disjoint (W.erase i) A := by
          rw [Finset.disjoint_left]
          intro j hjW hjA
          exact (Finset.mem_compl.mp (hAU hjA)) (Finset.mem_of_mem_erase hjW)
        have hTne : ((W.erase i) ∪ A) ≠ ∅ :=
          Finset.Nonempty.ne_empty (Finset.Nonempty.inr (Finset.card_pos.mp (by omega)))
        have hTsum : ∑ j ∈ (W.erase i) ∪ A, a j = 0 := by
          rw [Finset.sum_union hdisj]
          have hA_zmod : ∑ j ∈ A, a j = a i := by
            have hcast : ((∑ j ∈ A, b j : ℕ) : ZMod p) = ((b i : ℕ) : ZMod p) := by rw [hAsum]
            simpa [b, ZMod.natCast_zmod_val] using hcast
          rw [hA_zmod, Finset.sum_erase_eq_sub hiW, hW_sum, zero_sub, neg_add_cancel]
        have hTcard := ha _ hTne hTsum
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hiW, hW_card] at hTcard
        omega
      · -- s + 1 ≤ b i → k = p - b i ∈ [1, s]
        right
        set k := p - b i
        have hk1 : 1 ≤ k := by have := hb_lt i; omega
        have hks : k ≤ s := by omega
        obtain ⟨A, hAU, hAne, hAsum⟩ := hgap.1 k hk1 hks
        have hiA : i ∉ A := fun h => (Finset.mem_compl.mp (hAU h)) hiW
        have hTne : insert i A ≠ ∅ := (Finset.insert_nonempty i A).ne_empty
        have hTsum : ∑ j ∈ insert i A, a j = 0 := by
          rw [Finset.sum_insert hiA]
          have hA_zmod : ∑ j ∈ A, a j = ((k : ℕ) : ZMod p) := by
            have hcast : ((∑ j ∈ A, b j : ℕ) : ZMod p) = ((k : ℕ) : ZMod p) := by rw [hAsum]
            simpa [b, ZMod.natCast_zmod_val] using hcast
          rw [hA_zmod, ← ZMod.natCast_zmod_val (a i), ← Nat.cast_add]
          have hadd : b i + k = p := by have := hb_lt i; omega
          change ((b i + k : ℕ) : ZMod p) = 0
          rw [hadd, ZMod.natCast_self]
        have hTcard := ha _ hTne hTsum
        rw [Finset.card_insert_of_notMem hiA] at hTcard
        have hA_ge : A.card ≤ ∑ j ∈ A, b j := by
          calc
            A.card = ∑ _j ∈ A, 1 := by simp
            _ ≤ ∑ j ∈ A, b j := Finset.sum_le_sum (fun j _ => hb_pos j)
        omega
  -- At least one element of W must have b i ≠ 1 (otherwise ∑_W a = r ≠ 0 mod p)
  have hex : ∃ i ∈ W, b i ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsum_r : ∑ i ∈ W, a i = (r : ZMod p) := by
      have h1 : ∀ i ∈ W, a i = (1 : ZMod p) := by
        intro i hi
        have hi1 : (a i).val = 1 := hall i hi
        rw [← ZMod.natCast_zmod_val (a i), hi1, Nat.cast_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hW_card, nsmul_eq_mul, mul_one]
    rw [hW_sum] at hsum_r
    have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp hsum_r.symm
    have hle : p ≤ r := Nat.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨i₀, hi₀W, hi₀_ne1⟩ := hex
  have hs_eq : s = p - r := by
    rcases hW_case i₀ hi₀W with h1 | ⟨hs', _⟩
    · exact absurd h1 hi₀_ne1
    · exact hs'
  have hU_all1 : ∀ j ∈ U, b j = 1 :=
    eq_one_of_sum_eq_card (fun j _ => hb_pos j) (by rw [hU_card]; exact hs_eq)
  apply ncard_range_le_two_of_pair a (1 : ZMod p) ((p - r + 1 : ℕ) : ZMod p)
  intro k
  by_cases hkW : k ∈ W
  · rcases hW_case k hkW with h1 | ⟨_, h2⟩
    · left; change (a k).val = 1 at h1; rw [← ZMod.natCast_zmod_val (a k), h1, Nat.cast_one]
    · right; change (a k).val = p - r + 1 at h2; rw [← ZMod.natCast_zmod_val (a k), h2]
  · left
    have h1 : (a k).val = 1 := hU_all1 k (Finset.mem_compl.mpr hkW)
    rw [← ZMod.natCast_zmod_val (a k), h1, Nat.cast_one]

/-- Unified solver when `W' = W.erase i₀` is gapless (`p ≤ 2 * (r - 1)`, `s = ∑_{W'} val ≤ p - 1`).
Covers Case 2 (`p + 2 < 2r`) and Case C Branch 2 (`2r = p + 2`). -/
private lemma solve_from_W'_good {p r : ℕ} [NeZero p]
    {a : Fin p → ZMod p}
    (hr2 : 2 ≤ r) (hrp : r ≤ p - 1) (h2r : p ≤ 2 * (r - 1))
    (ha : ∀ S : Finset (Fin p), S ≠ ∅ → ∑ i ∈ S, a i = 0 → S.card = r)
    (hnonzero : ∀ i, a i ≠ 0)
    {W : Finset (Fin p)} (hW_card : W.card = r) (hW_sum : ∑ i ∈ W, a i = 0)
    {i₀ : Fin p} (hi₀ : i₀ ∈ W)
    (hs_le : ∑ i ∈ W.erase i₀, (a i).val ≤ p - 1)
    (hgap : IsGapless (W.erase i₀) (fun i => (a i).val)) :
    (Set.range a).ncard ≤ 2 := by
  set W' := W.erase i₀
  set U := Wᶜ
  set b : Fin p → ℕ := fun i => (a i).val
  set s := ∑ i ∈ W', b i
  have hb_pos : ∀ i, 1 ≤ b i := by
    intro i
    have h0 : (a i).val ≠ 0 := fun h => hnonzero i ((ZMod.val_eq_zero (a i)).mp h)
    change 1 ≤ (a i).val
    omega
  have hb_lt : ∀ i, b i < p := fun i => ZMod.val_lt (a i)
  have hW'_card : W'.card = r - 1 := by rw [Finset.card_erase_of_mem hi₀, hW_card]
  have hU_card : U.card = p - r := by rw [Finset.card_compl, Fintype.card_fin, hW_card]
  have hs_ge : r - 1 ≤ s := by
    calc
      r - 1 = W'.card := hW'_card.symm
      _ = ∑ _i ∈ W', 1 := by simp
      _ ≤ ∑ i ∈ W', b i := Finset.sum_le_sum (fun i _ => hb_pos i)
  -- Determine b i₀ = p - s
  have hbi₀ : b i₀ = p - s := by
    have hcast : ((b i₀ + s : ℕ) : ZMod p) = 0 := by
      have h1 := Finset.add_sum_erase W a hi₀
      rw [hW_sum] at h1
      have h2 : ((b i₀ + s : ℕ) : ZMod p) = a i₀ + ∑ i ∈ W', a i := by
        simp [b, s]
      rw [h2, h1]
    have hdvd : p ∣ (b i₀ + s) := (ZMod.natCast_eq_zero_iff _ p).mp hcast
    obtain ⟨q, hq⟩ := hdvd
    have hbi₀_lt := hb_lt i₀
    have hbi₀_pos := hb_pos i₀
    have hq1 : q = 1 := by
      have hs_lt : s < p := by omega
      rcases q with _ | _ | q
      · omega
      · rfl
      · nlinarith
    rw [hq1, mul_one] at hq
    omega
  -- Every j ∈ U has b j = 1
  have hU_all1 : ∀ j ∈ U, b j = 1 := by
    intro j hjU
    have hjW : j ∉ W := Finset.mem_compl.mp hjU
    by_contra hne1
    by_cases hle_s : b j ≤ s
    · -- 2 ≤ b j ≤ s → replace A ⊆ W' by j
      obtain ⟨A, hAW', hAc, hAsum⟩ := hgap.2 (b j) (by have := hb_pos j; omega) hle_s
      have hAW : A ⊆ W := hAW'.trans (Finset.erase_subset _ _)
      have hj_sdiff : j ∉ W \ A := fun h => hjW (Finset.mem_sdiff.mp h).1
      have hTne : insert j (W \ A) ≠ ∅ := (Finset.insert_nonempty _ _).ne_empty
      have hTsum : ∑ k ∈ insert j (W \ A), a k = 0 := by
        rw [Finset.sum_insert hj_sdiff]
        have hA_zmod : ∑ k ∈ A, a k = a j := by
          have hcast : ((∑ k ∈ A, b k : ℕ) : ZMod p) = ((b j : ℕ) : ZMod p) := by rw [hAsum]
          simpa [b, ZMod.natCast_zmod_val] using hcast
        have hsdiff := Finset.sum_sdiff hAW (f := a)
        rw [hW_sum, hA_zmod] at hsdiff
        exact add_comm (a j) _ ▸ hsdiff
      have hTcard := ha _ hTne hTsum
      rw [Finset.card_insert_of_notMem hj_sdiff, Finset.card_sdiff_of_subset hAW, hW_card] at hTcard
      have hAc_le : A.card ≤ r := by
        have := Finset.card_le_card hAW; omega
      omega
    · -- s + 1 ≤ b j → k = p - b j satisfies 1 ≤ k < s
      set k := p - b j
      have hk1 : 1 ≤ k := by have := hb_lt j; omega
      have hks : k < s := by omega
      obtain ⟨A, hAW', _, hAsum⟩ := hgap.1 k hk1 (by omega)
      have hA_ne_W' : A ≠ W' := fun h => by rw [h] at hAsum; omega
      have hAc_lt : A.card < W'.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAW', hA_ne_W'⟩)
      have hjA : j ∉ A := fun h => hjW (Finset.erase_subset _ _ (hAW' h))
      have hTne : insert j A ≠ ∅ := (Finset.insert_nonempty _ _).ne_empty
      have hTsum : ∑ i ∈ insert j A, a i = 0 := by
        rw [Finset.sum_insert hjA]
        have hA_zmod : ∑ i ∈ A, a i = ((k : ℕ) : ZMod p) := by
          have hcast : ((∑ i ∈ A, b i : ℕ) : ZMod p) = ((k : ℕ) : ZMod p) := by rw [hAsum]
          simpa [b, ZMod.natCast_zmod_val] using hcast
        rw [hA_zmod, ← ZMod.natCast_zmod_val (a j), ← Nat.cast_add]
        have hadd : b j + k = p := by have := hb_lt j; omega
        change ((b j + k : ℕ) : ZMod p) = 0
        rw [hadd, ZMod.natCast_self]
      have hTcard := ha _ hTne hTsum
      rw [Finset.card_insert_of_notMem hjA] at hTcard
      omega
  -- Check whether any element of W' has b i ≥ 2
  by_cases hex : ∃ i₁ ∈ W', 2 ≤ b i₁
  · obtain ⟨i₁, hi₁W', hbi₁_ge2⟩ := hex
    have hi₁W : i₁ ∈ W := Finset.mem_of_mem_erase hi₁W'
    have hbi₁_gt : p - r < b i₁ := by
      by_contra hle
      have hle' : b i₁ ≤ U.card := by omega
      obtain ⟨B, hBU, hBc⟩ := Finset.exists_subset_card_eq hle'
      have hdisj : Disjoint (W.erase i₁) B := by
        rw [Finset.disjoint_left]
        intro j hjW hjB
        exact (Finset.mem_compl.mp (hBU hjB)) (Finset.mem_of_mem_erase hjW)
      have hTne : (W.erase i₁) ∪ B ≠ ∅ :=
        Finset.Nonempty.ne_empty (Finset.Nonempty.inr (Finset.card_pos.mp (by omega)))
      have hTsum : ∑ j ∈ (W.erase i₁) ∪ B, a j = 0 := by
        rw [Finset.sum_union hdisj]
        have hB_zmod : ∑ j ∈ B, a j = a i₁ := by
          have h1 : ∀ j ∈ B, a j = (1 : ZMod p) := by
            intro j hj
            have hj1 : (a j).val = 1 := hU_all1 j (hBU hj)
            rw [← ZMod.natCast_zmod_val (a j), hj1, Nat.cast_one]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, hBc, nsmul_eq_mul, mul_one,
            ZMod.natCast_zmod_val]
        rw [hB_zmod, Finset.sum_erase_eq_sub hi₁W, hW_sum, zero_sub, neg_add_cancel]
      have hTcard := ha _ hTne hTsum
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hi₁W, hW_card] at hTcard
      omega
    have hrest_ge : (W'.erase i₁).card ≤ ∑ i ∈ W'.erase i₁, b i := by
      calc
        (W'.erase i₁).card = ∑ _i ∈ W'.erase i₁, 1 := by simp
        _ ≤ ∑ i ∈ W'.erase i₁, b i := Finset.sum_le_sum (fun i _ => hb_pos i)
    have hsplit : b i₁ + ∑ i ∈ W'.erase i₁, b i = s := Finset.add_sum_erase W' b hi₁W'
    have hrest_card : (W'.erase i₁).card = r - 2 := by
      rw [Finset.card_erase_of_mem hi₁W', hW'_card]; omega
    have hs_eq : s = p - 1 := by omega
    have hbi₀_eq1 : b i₀ = 1 := by omega
    have hrest_eq : ∑ i ∈ W'.erase i₁, b i = (W'.erase i₁).card := by omega
    have hrest_all1 : ∀ i ∈ W'.erase i₁, b i = 1 :=
      eq_one_of_sum_eq_card (fun i _ => hb_pos i) hrest_eq
    apply ncard_range_le_two_of_pair a (1 : ZMod p) (a i₁)
    intro k
    by_cases hk1 : k = i₁
    · right; rw [hk1]
    · left
      have hbk1 : (a k).val = 1 := by
        by_cases hk0 : k = i₀
        · rw [hk0]; exact hbi₀_eq1
        · by_cases hkW : k ∈ W
          · exact hrest_all1 k (Finset.mem_erase.mpr ⟨hk1, Finset.mem_erase.mpr ⟨hk0, hkW⟩⟩)
          · exact hU_all1 k (Finset.mem_compl.mpr hkW)
      rw [← ZMod.natCast_zmod_val (a k), hbk1, Nat.cast_one]
  · push Not at hex
    apply ncard_range_le_two_of_pair a (1 : ZMod p) (a i₀)
    intro k
    by_cases hk0 : k = i₀
    · right; rw [hk0]
    · left
      have hbk1 : (a k).val = 1 := by
        by_cases hkW : k ∈ W
        · have hlt : (a k).val < 2 := hex k (Finset.mem_erase.mpr ⟨hk0, hkW⟩)
          have hpos : 1 ≤ (a k).val := hb_pos k
          omega
        · exact hU_all1 k (Finset.mem_compl.mpr hkW)
      rw [← ZMod.natCast_zmod_val (a k), hbk1, Nat.cast_one]

end Helpers

/-- Gao, Hamidoune, and Wang [GHW10] solved this for all moduli `p` (not necessarily prime). -/
theorem erdos_541.variants.general_moduli (p : ℕ) (a : Fin p → ZMod p)
    (ha₀ : ∃ r, ∀ (S : Finset (Fin p)), S ≠ ∅ → ∑ i ∈ S, a i = 0 → S.card = r) :
      (Set.range a).ncard ≤ 2 := by
  by_cases hp2 : p ≤ 2
  · have hrange : Set.range a = ↑(Finset.univ.image a) := by ext x; simp
    rw [hrange, Set.ncard_coe_finset]
    calc
      (Finset.univ.image a).card ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_image_le
      _ = p := by simp
      _ ≤ 2 := hp2
  · have hp3 : 3 ≤ p := by omega
    have : NeZero p := ⟨by omega⟩
    obtain ⟨r, ha⟩ := ha₀
    -- Existence of a nonempty zero-sum subset W₀
    obtain ⟨W₀, _, hW₀_ne, hW₀_sum⟩ :=
      exists_nonempty_zero_sum (Finset.univ : Finset (Fin p)) a (by simp [ZMod.card])
    have hW₀_card : W₀.card = r := ha W₀ hW₀_ne.ne_empty hW₀_sum
    have hr1 : 1 ≤ r := hW₀_card ▸ Finset.one_le_card.mpr hW₀_ne
    have hrp_le : r ≤ p := hW₀_card ▸ (Finset.card_le_univ W₀).trans (by simp)
    -- Edge case r = 1
    by_cases hr_eq1 : r = 1
    · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp (hW₀_card.trans hr_eq1)
      have hai₀ : a i₀ = 0 := by simpa using hW₀_sum
      set U := (Finset.univ : Finset (Fin p)).erase i₀
      have hzsf_U : ∀ T ⊆ U, T.Nonempty → ∑ i ∈ T, a i ≠ 0 := by
        intro T hTU hTne hTsum
        have hi₀T : i₀ ∉ T := fun h => (Finset.mem_erase.mp (hTU h)).1 rfl
        have hsum' : ∑ i ∈ insert i₀ T, a i = 0 := by
          rw [Finset.sum_insert hi₀T, hai₀, hTsum, add_zero]
        have hc := ha (insert i₀ T) (Finset.insert_nonempty _ _).ne_empty hsum'
        rw [Finset.card_insert_of_notMem hi₀T] at hc
        have := Finset.one_le_card.mpr hTne
        omega
      have hU_card : U.card = Fintype.card (ZMod p) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          ZMod.card]
      obtain ⟨g, hg⟩ := zsf_card_eq_sub_one_const U a (by rw [ZMod.card]; omega) hU_card hzsf_U
      apply ncard_range_le_two_of_pair a 0 g
      intro k
      by_cases hk : k = i₀
      · left; rw [hk, hai₀]
      · right; exact hg k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    -- Edge case r = p
    by_cases hr_eqp : r = p
    · have hzsf_erase : ∀ k : Fin p, ∀ T ⊆ (Finset.univ : Finset (Fin p)).erase k,
          T.Nonempty → ∑ i ∈ T, a i ≠ 0 := by
        intro k T hT hTne hTsum
        have hc := ha T hTne.ne_empty hTsum
        have hle : T.card ≤ ((Finset.univ : Finset (Fin p)).erase k).card := Finset.card_le_card hT
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
        omega
      let i₀ : Fin p := ⟨0, by omega⟩
      let i₁ : Fin p := ⟨1, by omega⟩
      let i₂ : Fin p := ⟨2, by omega⟩
      have hcard_e : ∀ k : Fin p,
          ((Finset.univ : Finset (Fin p)).erase k).card = Fintype.card (ZMod p) - 1 := by
        intro k
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          ZMod.card]
      obtain ⟨g₀, hg₀⟩ :=
        zsf_card_eq_sub_one_const _ a (by rw [ZMod.card]; omega) (hcard_e i₀) (hzsf_erase i₀)
      obtain ⟨g₁, hg₁⟩ :=
        zsf_card_eq_sub_one_const _ a (by rw [ZMod.card]; omega) (hcard_e i₁) (hzsf_erase i₁)
      have h20 : i₂ ≠ i₀ := by intro h; have := congrArg Fin.val h; simp [i₂, i₀] at this
      have h21 : i₂ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₂, i₁] at this
      have hge : g₀ = g₁ := by
        rw [← hg₀ i₂ (Finset.mem_erase.mpr ⟨h20, Finset.mem_univ _⟩),
            hg₁ i₂ (Finset.mem_erase.mpr ⟨h21, Finset.mem_univ _⟩)]
      apply ncard_range_le_two_of_pair a g₀ g₀
      intro k
      left
      by_cases hk0 : k = i₀
      · subst hk0
        have h01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
        rw [hge]
        exact hg₁ i₀ (Finset.mem_erase.mpr ⟨h01, Finset.mem_univ _⟩)
      · exact hg₀ k (Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ _⟩)
    -- Main regime: 2 ≤ r ≤ p - 1, so every a i ≠ 0
    have hr2 : 2 ≤ r := by omega
    have hrp : r ≤ p - 1 := by omega
    have hnonzero : ∀ i : Fin p, a i ≠ 0 := by
      intro i h0
      have hc := ha {i} (Finset.singleton_ne_empty i) (by simp [h0])
      simp at hc
      omega
    -- Any complement of a zero-sum W is zero-sum-free
    have hU_zsf : ∀ W : Finset (Fin p), W.card = r → ∑ i ∈ W, a i = 0 →
        ∀ T ⊆ Wᶜ, T.Nonempty → ∑ i ∈ T, a i ≠ 0 := by
      intro W hWc hWs T hTW hTne hTsum
      have hdisj : Disjoint W T := by
        rw [Finset.disjoint_left]
        intro j hjW hjT
        exact Finset.mem_compl.mp (hTW hjT) hjW
      have hne : W ∪ T ≠ ∅ := Finset.Nonempty.ne_empty (Finset.Nonempty.inr hTne)
      have hsum : ∑ i ∈ W ∪ T, a i = 0 := by
        rw [Finset.sum_union hdisj, hWs, hTsum, add_zero]
      have hc := ha _ hne hsum
      rw [Finset.card_union_of_disjoint hdisj, hWc] at hc
      have := Finset.one_le_card.mpr hTne
      omega
    -- Any proper subset of a zero-sum W (in particular W.erase i₀) is zero-sum-free
    have hW'_zsf : ∀ W : Finset (Fin p), W.card = r → ∀ i₀ ∈ W,
        ∀ T ⊆ W.erase i₀, T.Nonempty → ∑ i ∈ T, a i ≠ 0 := by
      intro W hWc i₀ hi₀ T hT hTne hTsum
      have hc := ha T hTne.ne_empty hTsum
      have hle : T.card ≤ (W.erase i₀).card := Finset.card_le_card hT
      rw [Finset.card_erase_of_mem hi₀, hWc] at hle
      omega
    -- Case 1: 2 * r < p (|U| = p - r > p / 2)
    by_cases hcase1 : 2 * r < p
    · have hU_card : W₀ᶜ.card = p - r := by
        rw [Finset.card_compl, Fintype.card_fin, hW₀_card]
      obtain ⟨u, hu_pos, hu_sum⟩ :=
        savchev_chen_zmod W₀ᶜ a (hU_zsf W₀ hW₀_card hW₀_sum) (by omega)
      let a' : Fin p → ZMod p := fun i => (u : ZMod p) * a i
      rw [← range_ncard_unit_mul a u]
      have ha' := graham_unit_mul u ha
      have hnz' : ∀ i, a' i ≠ 0 := fun i h => hnonzero i (by
        have h1 := congrArg (fun t => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * t) h
        simpa [a', ← mul_assoc] using h1)
      have hW₀_sum' : ∑ i ∈ W₀, a' i = 0 := by
        simp only [a', ← Finset.mul_sum, hW₀_sum, mul_zero]
      have hu_sum' : ∑ i ∈ W₀ᶜ, (a' i).val < p := hu_sum
      have hgap := nat_gapless_of_lt (s := W₀ᶜ) (b := fun i => (a' i).val)
        (Finset.card_pos.mp (by omega)) hu_pos (by omega)
      exact solve_from_U_good hr2 (by omega) ha' hnz' hW₀_card hW₀_sum' hgap
    -- Case 2: p + 2 < 2 * r (|W₀.erase i₀| = r - 1 > p / 2)
    by_cases hcase2 : p + 2 < 2 * r
    · obtain ⟨i₀, hi₀⟩ := hW₀_ne
      have hW'_card : (W₀.erase i₀).card = r - 1 := by
        rw [Finset.card_erase_of_mem hi₀, hW₀_card]
      obtain ⟨u, hu_pos, hu_sum⟩ :=
        savchev_chen_zmod (W₀.erase i₀) a (hW'_zsf W₀ hW₀_card i₀ hi₀) (by omega)
      let a' : Fin p → ZMod p := fun i => (u : ZMod p) * a i
      rw [← range_ncard_unit_mul a u]
      have ha' := graham_unit_mul u ha
      have hnz' : ∀ i, a' i ≠ 0 := fun i h => hnonzero i (by
        have h1 := congrArg (fun t => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * t) h
        simpa [a', ← mul_assoc] using h1)
      have hW₀_sum' : ∑ i ∈ W₀, a' i = 0 := by
        simp only [a', ← Finset.mul_sum, hW₀_sum, mul_zero]
      have hu_sum' : ∑ i ∈ W₀.erase i₀, (a' i).val < p := hu_sum
      have hgap := nat_gapless_of_lt (s := W₀.erase i₀) (b := fun i => (a' i).val)
        (Finset.card_pos.mp (by omega)) hu_pos (by omega)
      exact solve_from_W'_good hr2 hrp (by omega) ha' hnz' hW₀_card hW₀_sum' hi₀ (by omega) hgap
    -- Remaining three borderline cases: 2 * r ∈ {p, p + 1, p + 2}
    -- Case A: 2 * r = p + 1 (odd p = 2m + 1, r = m + 1)
    by_cases hcaseA : 2 * r = p + 1
    · by_cases hp3_eq : p = 3
      · subst hp3_eq
        apply ncard_range_le_two_of_pair a (1 : ZMod 3) (2 : ZMod 3)
        intro k
        have hlt : (a k).val < 3 := ZMod.val_lt (a k)
        have hne0 : (a k).val ≠ 0 := fun h => hnonzero k ((ZMod.val_eq_zero (a k)).mp h)
        have h12 : (a k).val = 1 ∨ (a k).val = 2 := by omega
        rcases h12 with h1 | h2
        · left; rw [← ZMod.natCast_zmod_val (a k), h1, Nat.cast_one]
        · right; rw [← ZMod.natCast_zmod_val (a k), h2]; rfl
      · have hp5 : 5 ≤ p := by omega
        have hr3 : 3 ≤ r := by omega
        have hU_card : W₀ᶜ.card = r - 1 := by
          rw [Finset.card_compl, Fintype.card_fin, hW₀_card]; omega
        by_cases hfull : subsetSums W₀ᶜ a = Finset.univ
        · -- Case A Branch 1: subsetSums W₀ᶜ a = univ → every w ∈ W₀ equals -∑ W₀ᶜ, so r • c = 0
          set c := -(∑ j ∈ W₀ᶜ, a j)
          have hW_const : ∀ i ∈ W₀, a i = c := by
            intro i hiW
            have hmem : -a i ∈ subsetSums W₀ᶜ a := by rw [hfull]; exact Finset.mem_univ _
            obtain ⟨A, hAU, hAsum⟩ := mem_subsetSums.mp hmem
            have hiA : i ∉ A := fun h => (Finset.mem_compl.mp (hAU h)) hiW
            have hsum' : ∑ j ∈ insert i A, a j = 0 := by
              rw [Finset.sum_insert hiA, hAsum, add_neg_cancel]
            have hAc := ha (insert i A) (Finset.insert_nonempty _ _).ne_empty hsum'
            rw [Finset.card_insert_of_notMem hiA] at hAc
            have hA_eq : A = W₀ᶜ := Finset.eq_of_subset_of_card_le hAU (by omega)
            rw [hA_eq] at hAsum
            exact neg_injective (hAsum.symm.trans (neg_neg _).symm)
          have hrc0 : (r : ZMod p) * c = 0 := by
            have h1 : ∑ i ∈ W₀, a i = (r : ZMod p) * c := by
              rw [Finset.sum_congr rfl hW_const, Finset.sum_const, hW₀_card, nsmul_eq_mul]
            rw [hW₀_sum] at h1
            exact h1.symm
          have h2r_one : (2 : ZMod p) * (r : ZMod p) = 1 := by
            have h1 : ((2 * r : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by rw [hcaseA]
            simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using h1
          have hc0 : c = 0 := by
            calc
              c = 1 * c := (one_mul c).symm
              _ = ((2 : ZMod p) * (r : ZMod p)) * c := by rw [h2r_one]
              _ = (2 : ZMod p) * ((r : ZMod p) * c) := mul_assoc _ _ _
              _ = 0 := by rw [hrc0, mul_zero]
          obtain ⟨i₀, hi₀⟩ := hW₀_ne
          exact absurd ((hW_const i₀ hi₀).trans hc0) (hnonzero i₀)
        · -- Case A Branch 2: ∃ x ∉ subsetSums W₀ᶜ a
          have hex_x : ∃ x : ZMod p, x ∉ subsetSums W₀ᶜ a := by
            by_contra hall
            push Not at hall
            exact hfull (Finset.eq_univ_iff_forall.mpr hall)
          obtain ⟨x, hx⟩ := hex_x
          obtain ⟨u, hu_pos, hu_sum⟩ :=
            savchev_chen_zmod_extend W₀ᶜ a (hU_zsf W₀ hW₀_card hW₀_sum) hx (by omega)
          let a' : Fin p → ZMod p := fun i => (u : ZMod p) * a i
          rw [← range_ncard_unit_mul a u]
          have ha' := graham_unit_mul u ha
          have hnz' : ∀ i, a' i ≠ 0 := fun i h => hnonzero i (by
            have h1 := congrArg (fun t => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * t) h
            simpa [a', ← mul_assoc] using h1)
          have hW₀_sum' : ∑ i ∈ W₀, a' i = 0 := by
            simp only [a', ← Finset.mul_sum, hW₀_sum, mul_zero]
          set b : Fin p → ℕ := fun i => (a' i).val
          have hb_pos : ∀ i, 1 ≤ b i := by
            intro i
            have h0 : (a' i).val ≠ 0 := fun h => hnz' i ((ZMod.val_eq_zero (a' i)).mp h)
            change 1 ≤ (a' i).val; omega
          have hb_lt : ∀ i, b i < p := fun i => ZMod.val_lt (a' i)
          have hb_sum_le : ∑ j ∈ W₀ᶜ, b j ≤ p - 2 := hu_sum
          rcases nat_gapless_or_extremal (r - 1) W₀ᶜ b hU_card (by omega)
              (fun j _ => hb_pos j) (by omega) with
            hgap | ⟨_, _, j₁, hj₁, hbj₁, hrest⟩ | ⟨_, _, j₁, hj₁, hbj₁, hrest⟩
          · exact solve_from_U_good hr2 (by omega) ha' hnz' hW₀_card hW₀_sum' hgap
          · -- Option 1: U = (1, 2, ..., 2)
            apply ncard_range_le_two_of_pair a' (1 : ZMod p) (2 : ZMod p)
            intro k
            by_cases hkW : k ∈ W₀
            · have hbk_ne_last : b k ≠ p - 1 := by
                intro hlast
                have hk_ne_j1 : k ≠ j₁ := fun h => (Finset.mem_compl.mp hj₁) (h ▸ hkW)
                have hsum2 : ∑ i ∈ ({k, j₁} : Finset (Fin p)), a' i = 0 := by
                  rw [Finset.sum_pair hk_ne_j1, ← ZMod.natCast_zmod_val (a' k),
                    ← ZMod.natCast_zmod_val (a' j₁), ← Nat.cast_add]
                  have hadd : (a' k).val + (a' j₁).val = p := by
                    change b k + b j₁ = p; omega
                  rw [hadd, ZMod.natCast_self]
                have hc2 := ha' {k, j₁} (Finset.insert_nonempty _ _).ne_empty hsum2
                rw [Finset.card_pair hk_ne_j1] at hc2
                omega
              have hbk_le2 : b k ≤ 2 := by
                by_contra hgt2
                have h3 : 3 ≤ b k := by omega
                have hmax : b k ≤ 2 * W₀ᶜ.card - 1 := by have := hb_lt k; omega
                obtain ⟨A, hAU, hAc, hAsum⟩ := opt1_sums_ge_two hj₁ hbj₁ hrest h3 hmax
                have hdisj : Disjoint (W₀.erase k) A := by
                  rw [Finset.disjoint_left]
                  intro j hjW hjA
                  exact (Finset.mem_compl.mp (hAU hjA)) (Finset.mem_of_mem_erase hjW)
                have hTne : (W₀.erase k) ∪ A ≠ ∅ :=
                  Finset.Nonempty.ne_empty (Finset.Nonempty.inr (Finset.card_pos.mp (by omega)))
                have hTsum : ∑ j ∈ (W₀.erase k) ∪ A, a' j = 0 := by
                  rw [Finset.sum_union hdisj]
                  have hA_zmod : ∑ j ∈ A, a' j = a' k := by
                    have hcast : ((∑ j ∈ A, b j : ℕ) : ZMod p) = ((b k : ℕ) : ZMod p) := by
                      rw [hAsum]
                    simpa [b, ZMod.natCast_zmod_val] using hcast
                  rw [hA_zmod, Finset.sum_erase_eq_sub hkW, hW₀_sum', zero_sub, neg_add_cancel]
                have hTc := ha' _ hTne hTsum
                rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hkW,
                  hW₀_card] at hTc
                omega
              have h12 : (a' k).val = 1 ∨ (a' k).val = 2 := by have := hb_pos k; change 1 ≤ (a' k).val at this; change (a' k).val ≤ 2 at hbk_le2; omega
              rcases h12 with h1 | h2
              · left; rw [← ZMod.natCast_zmod_val (a' k), h1, Nat.cast_one]
              · right; rw [← ZMod.natCast_zmod_val (a' k), h2, Nat.cast_ofNat]
            · have hkU : k ∈ W₀ᶜ := Finset.mem_compl.mpr hkW
              by_cases hk1 : k = j₁
              · left
                have h1 : (a' k).val = 1 := hk1 ▸ hbj₁
                rw [← ZMod.natCast_zmod_val (a' k), h1, Nat.cast_one]
              · right
                have h2 : (a' k).val = 2 := hrest k (Finset.mem_erase.mpr ⟨hk1, hkU⟩)
                rw [← ZMod.natCast_zmod_val (a' k), h2, Nat.cast_ofNat]
          · -- Option 2: U = (1, ..., 1, r - 1)
            have herase_ne : (W₀ᶜ.erase j₁).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hj₁, hU_card]; omega
            obtain ⟨j₂, hj₂⟩ := herase_ne
            have hj₂U : j₂ ∈ W₀ᶜ := Finset.mem_of_mem_erase hj₂
            have hbj₂ : b j₂ = 1 := hrest j₂ hj₂
            apply ncard_range_le_two_of_pair a' (1 : ZMod p) ((r - 1 : ℕ) : ZMod p)
            intro k
            by_cases hkW : k ∈ W₀
            · have hbk_ne_last : b k ≠ p - 1 := by
                intro hlast
                have hk_ne_j2 : k ≠ j₂ := fun h => (Finset.mem_compl.mp hj₂U) (h ▸ hkW)
                have hsum2 : ∑ i ∈ ({k, j₂} : Finset (Fin p)), a' i = 0 := by
                  rw [Finset.sum_pair hk_ne_j2, ← ZMod.natCast_zmod_val (a' k),
                    ← ZMod.natCast_zmod_val (a' j₂), ← Nat.cast_add]
                  have hadd : (a' k).val + (a' j₂).val = p := by
                    change b k + b j₂ = p; omega
                  rw [hadd, ZMod.natCast_self]
                have hc2 := ha' {k, j₂} (Finset.insert_nonempty _ _).ne_empty hsum2
                rw [Finset.card_pair hk_ne_j2] at hc2
                omega
              have hbk_in : b k = 1 ∨ b k = r - 1 := by
                by_contra hnot
                push Not at hnot
                have h2 : 2 ≤ b k := by have := hb_pos k; omega
                have hmax : b k ≤ 2 * W₀ᶜ.card - 1 := by have := hb_lt k; omega
                have hne_c : b k ≠ W₀ᶜ.card := by omega
                obtain ⟨A, hAU, hAc, hAsum⟩ :=
                  opt2_sums_ge_two hj₁ (by omega) hrest h2 hmax hne_c
                have hdisj : Disjoint (W₀.erase k) A := by
                  rw [Finset.disjoint_left]
                  intro j hjW hjA
                  exact (Finset.mem_compl.mp (hAU hjA)) (Finset.mem_of_mem_erase hjW)
                have hTne : (W₀.erase k) ∪ A ≠ ∅ :=
                  Finset.Nonempty.ne_empty (Finset.Nonempty.inr (Finset.card_pos.mp (by omega)))
                have hTsum : ∑ j ∈ (W₀.erase k) ∪ A, a' j = 0 := by
                  rw [Finset.sum_union hdisj]
                  have hA_zmod : ∑ j ∈ A, a' j = a' k := by
                    have hcast : ((∑ j ∈ A, b j : ℕ) : ZMod p) = ((b k : ℕ) : ZMod p) := by
                      rw [hAsum]
                    simpa [b, ZMod.natCast_zmod_val] using hcast
                  rw [hA_zmod, Finset.sum_erase_eq_sub hkW, hW₀_sum', zero_sub, neg_add_cancel]
                have hTc := ha' _ hTne hTsum
                rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hkW,
                  hW₀_card] at hTc
                omega
              rcases hbk_in with h1 | h2
              · left; change (a' k).val = 1 at h1; rw [← ZMod.natCast_zmod_val (a' k), h1, Nat.cast_one]
              · right; change (a' k).val = r - 1 at h2; rw [← ZMod.natCast_zmod_val (a' k), h2]
            · have hkU : k ∈ W₀ᶜ := Finset.mem_compl.mpr hkW
              by_cases hk1 : k = j₁
              · right
                have h2 : (a' k).val = r - 1 := hk1 ▸ hbj₁
                rw [← ZMod.natCast_zmod_val (a' k), h2]
              · left
                have h1 : (a' k).val = 1 := hrest k (Finset.mem_erase.mpr ⟨hk1, hkU⟩)
                rw [← ZMod.natCast_zmod_val (a' k), h1, Nat.cast_one]
    -- Case C: 2 * r = p + 2 (even p = 2m, r = m + 1, m ≥ 2)
    by_cases hcaseC : 2 * r = p + 2
    · by_cases hex : ∃ i₀ ∈ W₀, subsetSums (W₀.erase i₀) a ≠ Finset.univ
      · -- Case C Branch 2
        obtain ⟨i₀, hi₀, hne⟩ := hex
        have hW'_card : (W₀.erase i₀).card = r - 1 := by
          rw [Finset.card_erase_of_mem hi₀, hW₀_card]
        have hex_x : ∃ x : ZMod p, x ∉ subsetSums (W₀.erase i₀) a := by
          by_contra hall; push Not at hall
          exact hne (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨x, hx⟩ := hex_x
        obtain ⟨u, hu_pos, hu_sum⟩ :=
          savchev_chen_zmod_extend (W₀.erase i₀) a (hW'_zsf W₀ hW₀_card i₀ hi₀) hx (by omega)
        let a' : Fin p → ZMod p := fun i => (u : ZMod p) * a i
        rw [← range_ncard_unit_mul a u]
        have ha' := graham_unit_mul u ha
        have hnz' : ∀ i, a' i ≠ 0 := fun i h => hnonzero i (by
          have h1 := congrArg (fun t => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * t) h
          simpa [a', ← mul_assoc] using h1)
        have hW₀_sum' : ∑ i ∈ W₀, a' i = 0 := by
          simp only [a', ← Finset.mul_sum, hW₀_sum, mul_zero]
        have hu_sum' : ∑ i ∈ W₀.erase i₀, (a' i).val ≤ p - 2 := hu_sum
        have hgap := nat_gapless_of_lt (s := W₀.erase i₀) (b := fun i => (a' i).val)
          (Finset.card_pos.mp (by omega)) hu_pos (by omega)
        exact solve_from_W'_good hr2 hrp (by omega) ha' hnz' hW₀_card hW₀_sum' hi₀ (by omega) hgap
      · -- Case C Branch 1: ∀ i₀ ∈ W₀, subsetSums (W₀.erase i₀) a = univ → a is constant!
        push Not at hex
        have hU_ne : W₀ᶜ.Nonempty := by
          rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, hW₀_card]; omega
        have heq_WU : ∀ i₀ ∈ W₀, ∀ j ∈ W₀ᶜ, a i₀ = a j := by
          intro i₀ hi₀ j hjU
          have hmem : -a j ∈ subsetSums (W₀.erase i₀) a := by
            rw [hex i₀ hi₀]; exact Finset.mem_univ _
          obtain ⟨A, hAW', hAsum⟩ := mem_subsetSums.mp hmem
          have hjA : j ∉ A := fun h => (Finset.mem_compl.mp hjU) (Finset.erase_subset _ _ (hAW' h))
          have hsum' : ∑ k ∈ insert j A, a k = 0 := by
            rw [Finset.sum_insert hjA, hAsum, add_neg_cancel]
          have hAc := ha (insert j A) (Finset.insert_nonempty _ _).ne_empty hsum'
          rw [Finset.card_insert_of_notMem hjA] at hAc
          have hW'_card : (W₀.erase i₀).card = r - 1 := by
            rw [Finset.card_erase_of_mem hi₀, hW₀_card]
          have hA_eq : A = W₀.erase i₀ := Finset.eq_of_subset_of_card_le hAW' (by omega)
          rw [hA_eq] at hAsum
          have h1 : a i₀ + ∑ k ∈ W₀.erase i₀, a k = 0 := by
            rw [Finset.add_sum_erase W₀ a hi₀, hW₀_sum]
          rw [hAsum] at h1
          exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1)
        obtain ⟨j₀, hj₀⟩ := hU_ne
        obtain ⟨i₁, hi₁⟩ := hW₀_ne
        apply ncard_range_le_two_of_pair a (a j₀) (a j₀)
        intro k
        left
        by_cases hkW : k ∈ W₀
        · exact heq_WU k hkW j₀ hj₀
        · exact (heq_WU i₁ hi₁ k (Finset.mem_compl.mpr hkW)).symm.trans (heq_WU i₁ hi₁ j₀ hj₀)
    -- Case B: 2 * r = p (even p = 2m, r = m ≥ 2)
    have hcaseB : 2 * r = p := by omega
    by_cases hex : ∃ W : Finset (Fin p), W.card = r ∧ ∑ i ∈ W, a i = 0 ∧
        subsetSums Wᶜ a ≠ Finset.univ
    · -- Case B Branch 2
      obtain ⟨W, hWc, hWs, hne⟩ := hex
      have hU_card : Wᶜ.card = r := by
        rw [Finset.card_compl, Fintype.card_fin, hWc]; omega
      have hex_x : ∃ x : ZMod p, x ∉ subsetSums Wᶜ a := by
        by_contra hall; push Not at hall
        exact hne (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨x, hx⟩ := hex_x
      obtain ⟨u, hu_pos, hu_sum⟩ :=
        savchev_chen_zmod_extend Wᶜ a (hU_zsf W hWc hWs) hx (by omega)
      let a' : Fin p → ZMod p := fun i => (u : ZMod p) * a i
      rw [← range_ncard_unit_mul a u]
      have ha' := graham_unit_mul u ha
      have hnz' : ∀ i, a' i ≠ 0 := fun i h => hnonzero i (by
        have h1 := congrArg (fun t => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * t) h
        simpa [a', ← mul_assoc] using h1)
      have hWs' : ∑ i ∈ W, a' i = 0 := by
        simp only [a', ← Finset.mul_sum, hWs, mul_zero]
      have hu_sum' : ∑ i ∈ Wᶜ, (a' i).val ≤ p - 2 := hu_sum
      have hgap := nat_gapless_of_lt (s := Wᶜ) (b := fun i => (a' i).val)
        (Finset.card_pos.mp (by omega)) hu_pos (by omega)
      exact solve_from_U_good hr2 (by omega) ha' hnz' hWc hWs' hgap
    · -- Case B Branch 1: ∀ zero-sum W of card r, subsetSums Wᶜ a = univ
      push Not at hex
      set d : ZMod p := ∑ k : Fin p, a k
      have hsum_compl : ∀ W : Finset (Fin p), ∑ i ∈ W, a i = 0 → ∑ j ∈ Wᶜ, a j = d := by
        intro W hWs
        have h1 : ∑ i ∈ W, a i + ∑ j ∈ Wᶜ, a j = d := Finset.sum_add_sum_compl W a
        rw [hWs, zero_add] at h1
        exact h1
      have hd_ne : d ≠ 0 := by
        have hU_ne : W₀ᶜ.Nonempty := by
          rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, hW₀_card]; omega
        rw [← hsum_compl W₀ hW₀_sum]
        exact hU_zsf W₀ hW₀_card hW₀_sum W₀ᶜ Finset.Subset.rfl hU_ne
      -- Property B1: W.image a ⊆ Wᶜ.image a for every zero-sum W of card r
      have hB1 : ∀ W : Finset (Fin p), W.card = r → ∑ i ∈ W, a i = 0 →
          W.image a ⊆ Wᶜ.image a := by
        intro W hWc hWs x hx
        obtain ⟨i, hiW, rfl⟩ := Finset.mem_image.mp hx
        have hmem : a i ∈ subsetSums Wᶜ a := by rw [hex W hWc hWs]; exact Finset.mem_univ _
        obtain ⟨A, hAU, hAsum⟩ := mem_subsetSums.mp hmem
        have hAne : A.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, Finset.sum_empty] at hAsum
          exact hnonzero i hAsum.symm
        have hdisj : Disjoint (W.erase i) A := by
          rw [Finset.disjoint_left]
          intro j hjW hjA
          exact (Finset.mem_compl.mp (hAU hjA)) (Finset.mem_of_mem_erase hjW)
        have hTne : (W.erase i) ∪ A ≠ ∅ := Finset.Nonempty.ne_empty (Finset.Nonempty.inr hAne)
        have hTsum : ∑ j ∈ (W.erase i) ∪ A, a j = 0 := by
          rw [Finset.sum_union hdisj, hAsum, Finset.sum_erase_eq_sub hiW, hWs, zero_sub,
            neg_add_cancel]
        have hTc := ha _ hTne hTsum
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hiW, hWc] at hTc
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
        simp only [Finset.sum_singleton] at hAsum
        exact Finset.mem_image.mpr ⟨j, hAU (Finset.mem_singleton_self j), hAsum⟩
      -- Property B2: for i ∈ W, ∃ j ∈ Wᶜ with a j = a i + d and W₁ := insert i (Wᶜ.erase j) zero-sum
      have hB2 : ∀ W : Finset (Fin p), W.card = r → ∑ i ∈ W, a i = 0 → ∀ i ∈ W,
          ∃ j ∈ Wᶜ, a j = a i + d ∧
            (insert i (Wᶜ.erase j)).card = r ∧
            ∑ k ∈ insert i (Wᶜ.erase j), a k = 0 := by
        intro W hWc hWs i hiW
        have hU_card : Wᶜ.card = r := by
          rw [Finset.card_compl, Fintype.card_fin, hWc]; omega
        have hmem : -a i ∈ subsetSums Wᶜ a := by rw [hex W hWc hWs]; exact Finset.mem_univ _
        obtain ⟨A, hAU, hAsum⟩ := mem_subsetSums.mp hmem
        have hiA : i ∉ A := fun h => (Finset.mem_compl.mp (hAU h)) hiW
        have hsum' : ∑ k ∈ insert i A, a k = 0 := by
          rw [Finset.sum_insert hiA, hAsum, add_neg_cancel]
        have hAc := ha (insert i A) (Finset.insert_nonempty _ _).ne_empty hsum'
        rw [Finset.card_insert_of_notMem hiA] at hAc
        have hsdiff_card : (Wᶜ \ A).card = 1 := by
          rw [Finset.card_sdiff_of_subset hAU, hU_card]; omega
        obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hsdiff_card
        have hj_mem : j ∈ Wᶜ \ A := by rw [hj_eq]; simp
        have hjU : j ∈ Wᶜ := (Finset.mem_sdiff.mp hj_mem).1
        have hA_eq : A = Wᶜ.erase j := by
          ext k
          simp only [Finset.mem_erase]
          constructor
          · intro hkA
            refine ⟨fun hkj => (Finset.mem_sdiff.mp hj_mem).2 (hkj ▸ hkA), hAU hkA⟩
          · rintro ⟨hkj, hkU⟩
            by_contra hkA
            have : k ∈ Wᶜ \ A := Finset.mem_sdiff.mpr ⟨hkU, hkA⟩
            rw [hj_eq, Finset.mem_singleton] at this
            exact hkj this
        rw [hA_eq] at hAsum hsum' hiA hAc
        have haj : a j = a i + d := by
          have h1 : a j + ∑ k ∈ Wᶜ.erase j, a k = d := by
            rw [Finset.add_sum_erase Wᶜ a hjU, hsum_compl W hWs]
          rw [hAsum] at h1
          calc
            a j = a j + -a i + a i := by abel
            _ = d + a i := by rw [h1]
            _ = a i + d := add_comm _ _
        refine ⟨j, hjU, haj, ?_, hsum'⟩
        rw [Finset.card_insert_of_notMem hiA]; omega
      -- Split into Subcase B1a (W₀.image a ⊂ W₀ᶜ.image a) vs Subcase B1b (W₀.image a = W₀ᶜ.image a)
      by_cases hsub : ∃ z ∈ W₀ᶜ.image a, z ∉ W₀.image a
      · -- Subcase B1a: W₀ is constant (z - d), and all of S is in {z - d, z}!
        have hkey : ∀ z ∈ W₀ᶜ.image a, z ∉ W₀.image a → ∀ i ∈ W₀, a i + d = z := by
          intro z hzU hzW i hiW
          obtain ⟨j₁, hj₁U, haj₁, hW₁c, hW₁s⟩ := hB2 W₀ hW₀_card hW₀_sum i hiW
          by_contra hne_z
          obtain ⟨j_z, hj_zU, rfl⟩ := Finset.mem_image.mp hzU
          have hj_ne : j_z ≠ j₁ := fun h => hne_z (haj₁.symm.trans (congrArg a h.symm))
          set W₁ := insert i (W₀ᶜ.erase j₁)
          have hj_in_W₁ : j_z ∈ W₁ :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj_ne, hj_zU⟩)
          have hz_in_W₁c : a j_z ∈ W₁ᶜ.image a :=
            hB1 W₁ hW₁c hW₁s (Finset.mem_image_of_mem a hj_in_W₁)
          obtain ⟨k, hkW₁c, hak⟩ := Finset.mem_image.mp hz_in_W₁c
          have hk_not_W₁ : k ∉ W₁ := Finset.mem_compl.mp hkW₁c
          by_cases hkW₀ : k ∈ W₀
          · exact hzW (Finset.mem_image.mpr ⟨k, hkW₀, hak⟩)
          · have hkU₀ : k ∈ W₀ᶜ := Finset.mem_compl.mpr hkW₀
            have hkj₁ : k = j₁ := by
              by_contra hkne
              exact hk_not_W₁ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hkne, hkU₀⟩))
            rw [hkj₁, haj₁] at hak
            exact hne_z hak
        obtain ⟨z, hzU, hzW⟩ := hsub
        obtain ⟨i₀, hi₀⟩ := hW₀_ne
        apply ncard_range_le_two_of_pair a (z - d) z
        intro k
        by_cases hkW : k ∈ W₀
        · left
          have := hkey z hzU hzW k hkW
          exact eq_sub_of_add_eq this
        · by_cases hmemW : a k ∈ W₀.image a
          · left
            obtain ⟨i, hiW, hai⟩ := Finset.mem_image.mp hmemW
            rw [← hai]
            exact eq_sub_of_add_eq (hkey z hzU hzW i hiW)
          · right
            have h1 := hkey (a k) (Finset.mem_image_of_mem a (Finset.mem_compl.mpr hkW)) hmemW i₀ hi₀
            have h2 := hkey z hzU hzW i₀ hi₀
            exact h1.symm.trans h2
      · -- Subcase B1b: W₀ᶜ.image a = W₀.image a = S_img, invariant under H = zmultiples d!
        push Not at hsub
        set S_img := W₀.image a
        have hS_eq : W₀ᶜ.image a = S_img :=
          Finset.Subset.antisymm (fun z hz => hsub z hz) (hB1 W₀ hW₀_card hW₀_sum)
        have hall_in_S : ∀ k : Fin p, a k ∈ S_img := by
          intro k
          by_cases hkW : k ∈ W₀
          · exact Finset.mem_image_of_mem a hkW
          · rw [← hS_eq]; exact Finset.mem_image_of_mem a (Finset.mem_compl.mpr hkW)
        have hS_add_d : ∀ x ∈ S_img, x + d ∈ S_img := by
          intro x hx
          obtain ⟨i, hiW, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j, hjU, haj, _, _⟩ := hB2 W₀ hW₀_card hW₀_sum i hiW
          rw [← haj, ← hS_eq]
          exact Finset.mem_image_of_mem a hjU
        have hS_add_nsmul : ∀ x ∈ S_img, ∀ k : ℕ, x + k • d ∈ S_img := by
          intro x hx k
          induction k with
          | zero => simpa using hx
          | succ k ih =>
            have h1 : x + (k + 1) • d = (x + k • d) + d := by
              rw [add_nsmul, one_nsmul, add_assoc]
            rw [h1]
            exact hS_add_d _ ih
        set H : AddSubgroup (ZMod p) := AddSubgroup.zmultiples d
        have hS_sub_H : ∀ x ∈ S_img, ∀ h ∈ H, x - h ∈ S_img := by
          intro x hx h hh
          have hneg : -h ∈ H := H.neg_mem hh
          obtain ⟨k, _, hk⟩ := exists_nsmul_lt_addOrderOf hneg
          have h1 : x - h = x + k • d := by rw [hk, sub_eq_add_neg]
          rw [h1]
          exact hS_add_nsmul x hx k
        set Q := ZMod p ⧸ H
        let π : ZMod p →+ Q := QuotientAddGroup.mk' H
        have hH_card : Fintype.card H = addOrderOf d := by
          rw [← Nat.card_eq_fintype_card]
          exact Nat.card_zmultiples d
        have hQ_mul : Fintype.card Q * addOrderOf d = p := by
          have hlag := H.card_eq_card_quotient_mul_card_addSubgroup
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            ZMod.card, hH_card] at hlag
          exact hlag.symm
        have ht_pos : 0 < addOrderOf d :=
          addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite d)
        have ht_ge2 : 2 ≤ addOrderOf d := by
          by_contra hlt
          have ht1 : addOrderOf d = 1 := by omega
          have h1d : 1 • d = 0 := ht1 ▸ addOrderOf_nsmul_eq_zero d
          exact hd_ne (by simpa using h1d)
        have hq_ge2 : 2 ≤ Fintype.card Q := by
          by_contra hlt
          have hsub_Q : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          obtain ⟨i₀, hi₀⟩ := hW₀_ne
          have hi₀_H : a i₀ ∈ H := (QuotientAddGroup.eq_zero_iff _).mp (Subsingleton.elim _ _)
          have h0_mem : (0 : ZMod p) ∈ S_img := by
            have := hS_sub_H (a i₀) (Finset.mem_image_of_mem a hi₀) (a i₀) hi₀_H
            simpa using this
          obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp h0_mem
          exact hnonzero i₁ hi₁
        -- No nonempty subset J ⊆ W₀ᶜ of card < r can sum to 0 in Q = ZMod p ⧸ H
        have hno_short_H : ∀ J ⊆ W₀ᶜ, J.Nonempty → J.card < r → ∑ j ∈ J, π (a j) ≠ 0 := by
          intro J hJU hJne hJlt hJsum
          have hmap : π (∑ j ∈ J, a j) = 0 := by rwa [map_sum]
          have hhH : (∑ j ∈ J, a j) ∈ H := (QuotientAddGroup.eq_zero_iff _).mp hmap
          obtain ⟨j₀, hj₀⟩ := hJne
          have hsub_mem : a j₀ - ∑ j ∈ J, a j ∈ W₀.image a :=
            hS_sub_H (a j₀) (hall_in_S j₀) _ hhH
          obtain ⟨i_star, hi_starW, hi_star_eq⟩ := Finset.mem_image.mp hsub_mem
          have hi_not_J : i_star ∉ J.erase j₀ :=
            fun h => (Finset.mem_compl.mp (hJU (Finset.mem_of_mem_erase h))) hi_starW
          have hI_sum : ∑ k ∈ insert i_star (J.erase j₀), a k = 0 := by
            rw [Finset.sum_insert hi_not_J, hi_star_eq, Finset.sum_erase_eq_sub hj₀]
            abel
          have hI_card := ha _ (Finset.insert_nonempty _ _).ne_empty hI_sum
          rw [Finset.card_insert_of_notMem hi_not_J, Finset.card_erase_of_mem hj₀] at hI_card
          have hJ1 : 1 ≤ J.card := Finset.one_le_card.mpr ⟨j₀, hj₀⟩
          omega
        -- Deduce addOrderOf d = 2
        have ht_eq2 : addOrderOf d = 2 := by
          by_contra hne2
          have ht3 : 3 ≤ addOrderOf d := by omega
          have hq_lt_r : Fintype.card Q < r := by nlinarith
          have hU_card : W₀ᶜ.card = r := by
            rw [Finset.card_compl, Fintype.card_fin, hW₀_card]; omega
          obtain ⟨U₀, hU₀_sub, hU₀_card⟩ :=
            Finset.exists_subset_card_eq (s := W₀ᶜ) (n := Fintype.card Q) (by omega)
          obtain ⟨J, hJU₀, hJne, hJsum⟩ :=
            exists_nonempty_zero_sum U₀ (fun j => π (a j)) (by omega)
          have hJ_lt : J.card < r := by
            have := Finset.card_le_card hJU₀
            omega
          exact hno_short_H J (hJU₀.trans hU₀_sub) hJne hJ_lt hJsum
        have hq_eq_r : Fintype.card Q = r := by nlinarith
        -- Split r = 2 vs r ≥ 3
        by_cases hr_eq2 : r = 2
        · -- p = 4, d ≠ 0, d + d = 0, so 0 ∉ S_img and d ∉ S_img → S_img.card ≤ 2
          have hdd : d + d = 0 := by
            rw [← two_nsmul, ← ht_eq2, addOrderOf_nsmul_eq_zero d]
          have h0_not : (0 : ZMod p) ∉ S_img := by
            intro hmem
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
            exact hnonzero i hi
          have hd_not : d ∉ S_img := by
            intro hmem
            have := hS_add_d d hmem
            rw [hdd] at this
            exact h0_not this
          have hsub_sdiff : S_img ⊆ Finset.univ \ ({0, d} : Finset (ZMod p)) := by
            intro x hx
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact h0_not hx
            · exact hd_not hx
          have hS_card_le : S_img.card ≤ 2 := by
            have hle := Finset.card_le_card hsub_sdiff
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
              Finset.card_pair hd_ne.symm] at hle
            omega
          have hrange_sub : Set.range a ⊆ (S_img : Set (ZMod p)) := by
            rintro _ ⟨k, rfl⟩
            exact hall_in_S k
          calc
            (Set.range a).ncard ≤ (S_img : Set (ZMod p)).ncard :=
              Set.ncard_le_ncard hrange_sub (Set.toFinite _)
            _ = S_img.card := Set.ncard_coe_finset S_img
            _ ≤ 2 := hS_card_le
        · -- r ≥ 3: apply zsf_card_eq_sub_one_const in Q to W₀ᶜ.erase j₁ and W₀ᶜ.erase j₂
          have hr3 : 3 ≤ r := by omega
          have hU_card : W₀ᶜ.card = r := by
            rw [Finset.card_compl, Fintype.card_fin, hW₀_card]; omega
          obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < W₀ᶜ.card)
          obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hj₁]; omega : 0 < (W₀ᶜ.erase j₁).card)
          obtain ⟨j₃, hj₃⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hj₂, Finset.card_erase_of_mem hj₁]; omega :
            0 < ((W₀ᶜ.erase j₁).erase j₂).card)
          have hj₂U : j₂ ∈ W₀ᶜ := Finset.mem_of_mem_erase hj₂
          have hj₂_ne_j₁ : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂).1
          have hj₃_ne_j₂ : j₃ ≠ j₂ := (Finset.mem_erase.mp hj₃).1
          have hj₃_e₁ : j₃ ∈ W₀ᶜ.erase j₁ := Finset.mem_of_mem_erase hj₃
          have hj₃_ne_j₁ : j₃ ≠ j₁ := (Finset.mem_erase.mp hj₃_e₁).1
          have hj₃U : j₃ ∈ W₀ᶜ := Finset.mem_of_mem_erase hj₃_e₁
          have hzsf_Q : ∀ j ∈ W₀ᶜ, ∀ T ⊆ W₀ᶜ.erase j, T.Nonempty → ∑ k ∈ T, π (a k) ≠ 0 := by
            intro j hj T hT hTne
            have hTlt : T.card < r := by
              have hle := Finset.card_le_card hT
              rw [Finset.card_erase_of_mem hj, hU_card] at hle
              omega
            exact hno_short_H T (hT.trans (Finset.erase_subset _ _)) hTne hTlt
          have hcard_Q_e : ∀ j ∈ W₀ᶜ, (W₀ᶜ.erase j).card = Fintype.card Q - 1 := by
            intro j hj
            rw [Finset.card_erase_of_mem hj, hU_card, hq_eq_r]
          obtain ⟨q₁, hq₁⟩ := zsf_card_eq_sub_one_const (W₀ᶜ.erase j₁) (fun k => π (a k))
            (by omega) (hcard_Q_e j₁ hj₁) (hzsf_Q j₁ hj₁)
          obtain ⟨q₂, hq₂⟩ := zsf_card_eq_sub_one_const (W₀ᶜ.erase j₂) (fun k => π (a k))
            (by omega) (hcard_Q_e j₂ hj₂U) (hzsf_Q j₂ hj₂U)
          have hq12 : q₁ = q₂ := by
            rw [← hq₁ j₃ hj₃_e₁, hq₂ j₃ (Finset.mem_erase.mpr ⟨hj₃_ne_j₂, hj₃U⟩)]
          have hall_U_Q : ∀ j ∈ W₀ᶜ, π (a j) = π (a j₃) := by
            intro j hj
            by_cases hj1 : j = j₁
            · rw [hj1, hq₂ j₁ (Finset.mem_erase.mpr ⟨hj₂_ne_j₁.symm, hj₁⟩), ← hq12,
                ← hq₁ j₃ hj₃_e₁]
            · rw [hq₁ j (Finset.mem_erase.mpr ⟨hj1, hj⟩), ← hq₁ j₃ hj₃_e₁]
          apply ncard_range_le_two_of_pair a (a j₃) (a j₃ + d)
          intro k
          have hk_mem : a k ∈ W₀ᶜ.image a := by rw [hS_eq]; exact hall_in_S k
          obtain ⟨j, hjU, haj_eq⟩ := Finset.mem_image.mp hk_mem
          rw [← haj_eq]
          have hdiff_H : a j - a j₃ ∈ H := by
            have h0 : π (a j - a j₃) = 0 := by
              rw [map_sub, hall_U_Q j hjU, sub_self]
            exact (QuotientAddGroup.eq_zero_iff _).mp h0
          obtain ⟨t, ht_lt, ht_eq⟩ := exists_nsmul_lt_addOrderOf hdiff_H
          have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with rfl | rfl
          · left
            simp only [zero_nsmul] at ht_eq
            exact sub_eq_zero.mp ht_eq.symm
          · right
            simp only [one_nsmul] at ht_eq
            exact eq_add_of_sub_eq' ht_eq.symm

/-- This was proved by Erdős and Szemerédi [ErSz76] for p sufficiently large. -/
theorem erdos_541.variants.large_primes : ∀ᶠ p in atTop, p.Prime → ∀ a : Fin p → ZMod p,
    (∃ r, ∀ (S : Finset (Fin p)), S ≠ ∅ → ∑ i ∈ S, a i = 0 → S.card = r) →
      (Set.range a).ncard ≤ 2 :=
  Eventually.of_forall fun p _ a ha => erdos_541.variants.general_moduli p a ha

end Erdos541
