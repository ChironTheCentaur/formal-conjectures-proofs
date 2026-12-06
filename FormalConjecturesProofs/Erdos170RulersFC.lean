module

public import Mathlib

/-!
# Erdős Problem 170: Sparse Rulers (Restricted Difference Bases)

*Reference:* [erdosproblems.com/170](https://www.erdosproblems.com/170)

We prove `Erdos170.erdos170.existing_bounds`:
1. The limit `x = lim_{N → ∞} F(N) / √N` exists (Erdős–Gál 1948 / Rédei–Rényi 1949),
   via Singer cyclic difference sets for prime powers `2^a, 3^b` and Kronecker density
   of `4^a * 9^b`.
2. `lower_bound ≤ x` (Leech 1956), via the cosine exponential-sum inequality and
   telescoping of `∑_{d=1}^N cos(θ d / N)`.
3. `x ≤ upper_bound = √3` (Wichmann 1963), via the explicit 6-block Wichmann rulers
   of length `48 k^2 + 28 k + 3` with at most `12 k + 6` marks.

The definitions `PerfectRuler`, `PerfectRulersLengthN`, `TrivialRuler`,
`trivial_ruler_is_perfect`, `F`, `lower_bound`, `upper_bound` and the statement of
`erdos170.existing_bounds` are verbatim from `google-deepmind/formal-conjectures` @ `5df6107b`,
`FormalConjectures/ErdosProblems/170.lean`.
-/

@[expose] public section

open scoped Topology

namespace Erdos170

/-- An $N$-perfect ruler is a finite subset $A \subseteq \mathbb{N}$ (the marks), such that each
positive integer $k \leq N$ can be measured, that is, expressed as a difference $k = a_1 - a_0$
with $a_0, a_1 \in A$. The set $A$ is then also called a difference basis w.r.t. $N$. -/
@[reducible]
def PerfectRuler (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k ∈ Finset.range (N + 1), ∃ᵉ (a₀ ∈ A) (a₁ ∈ A), k = a₁ - a₀

/-- We define the set of all $N$-perfect rulers $A$ of length $N$, i.e.
subsets $A \subseteq \{0, \dots, N\}$, s.t. $A$ is $N$-perfect.
This is also called a restricted difference basis w.r.t. $N$. -/
def PerfectRulersLengthN (N : ℕ) :
    Finset (Finset ℕ) := (Finset.range (N + 1)).powerset.filter (PerfectRuler N)

/-- The trivial ruler with all marks $\{0, \dots, N\}$. -/
abbrev TrivialRuler (N : ℕ) : Finset ℕ := Finset.range (N+1)

/-- Sanity Check: the trivial ruler is actually a perfect ruler if $K \geq N$ -/
lemma trivial_ruler_is_perfect (N : ℕ) : TrivialRuler N ∈ PerfectRulersLengthN N :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
    fun k hk => ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N), k, hk, (Nat.sub_zero k).symm⟩⟩

/-- We define a function `F N` as the minimum cardinality of an `N`-perfect ruler of length `N`. -/
def F (N : ℕ) : ℕ :=
    Finset.min' (Finset.image Finset.card (PerfectRulersLengthN N))
                (Finset.image_nonempty.mpr ⟨TrivialRuler N, trivial_ruler_is_perfect N⟩)

/-- A known lower bound to the limit by Leech [Le56], which is $1.56\dots$. -/
noncomputable abbrev lower_bound := √(sSup {2 * (1 - Real.sin θ / θ) | θ ≠ 0})
/-- A known upper bound obtained by constructing Wichmann's Rulers [Wi63]. -/
noncomputable abbrev upper_bound := √3

/-! ### Section 1: Basic API for `F` and the simple tail-grid cover -/

private lemma F_le_card {N : ℕ} {A : Finset ℕ}
    (hsub : ∀ a ∈ A, a ≤ N) (hperf : PerfectRuler N A) :
    F N ≤ A.card := by
  apply Finset.min'_le
  rw [Finset.mem_image]
  refine ⟨A, ?_, rfl⟩
  simp only [PerfectRulersLengthN, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le (hsub a ha)), hperf⟩

private lemma exists_min_ruler (N : ℕ) :
    ∃ A : Finset ℕ, (∀ a ∈ A, a ≤ N) ∧ PerfectRuler N A ∧ A.card = F N := by
  have hmem : F N ∈ Finset.image Finset.card (PerfectRulersLengthN N) :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨A, hA, hcard⟩
  simp only [PerfectRulersLengthN, Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨A, fun a ha => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hA.1 ha)), hA.2, hcard⟩

/-- A grid of size `≤ 2 * Nat.sqrt (N - M) + 3` inside `[0, N]` whose differences cover `[M, N]`. -/
private lemma exists_tail_grid {M N : ℕ} (hMN : M ≤ N) :
    ∃ C : Finset ℕ, (∀ c ∈ C, c ≤ N) ∧ C.card ≤ 2 * Nat.sqrt (N - M) + 3 ∧
      ∀ d, M ≤ d → d ≤ N → ∃ a₀ ∈ C, ∃ a₁ ∈ C, d = a₁ - a₀ := by
  set t := Nat.sqrt (N - M) + 1
  set C₁ : Finset ℕ := Finset.range t
  set C₂ : Finset ℕ := (Finset.range (t + 1)).image (fun j => N - j * t)
  refine ⟨C₁ ∪ C₂, ?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_union.mp hc with hc₁ | hc₂
    · have h1 : c < t := Finset.mem_range.mp hc₁
      have h2 : Nat.sqrt (N - M) ≤ N - M := Nat.sqrt_le_self (N - M)
      omega
    · rcases Finset.mem_image.mp hc₂ with ⟨j, _, rfl⟩
      exact Nat.sub_le N (j * t)
  · calc (C₁ ∪ C₂).card
        ≤ C₁.card + C₂.card := Finset.card_union_le C₁ C₂
      _ ≤ t + (t + 1) := by
          gcongr
          · simp [C₁]
          · exact Finset.card_image_le.trans (by simp)
      _ = 2 * Nat.sqrt (N - M) + 3 := by omega
  · intro d hdM hdN
    have ht_pos : 0 < t := Nat.succ_pos _
    set e := N - d
    have he_lt : e < t * t := by
      have h1 : N - M < t * t := Nat.lt_succ_sqrt (N - M)
      omega
    set i := e % t
    set j := e / t
    have hi_lt : i < t := Nat.mod_lt e ht_pos
    have hj_lt : j < t := (Nat.div_lt_iff_lt_mul ht_pos).mpr he_lt
    have he_eq : j * t + i = e := by
      rw [mul_comm]
      exact Nat.div_add_mod e t
    refine ⟨i, Finset.mem_union_left _ (Finset.mem_range.mpr hi_lt),
            N - j * t, Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨j, Finset.mem_range.mpr (by omega), rfl⟩), ?_⟩
    omega

private lemma F_le_two_sqrt_add_three (N : ℕ) : F N ≤ 2 * Nat.sqrt N + 3 := by
  obtain ⟨C, hC_le, hC_card, hC_cov⟩ := exists_tail_grid (Nat.zero_le N)
  have hperf : PerfectRuler N C := by
    intro k hk
    exact hC_cov k (Nat.zero_le k) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  simpa using (F_le_card hC_le hperf).trans hC_card

private lemma F_div_sqrt_le_five {N : ℕ} (hN : 1 ≤ N) :
    (F N : ℝ) / √(N : ℝ) ≤ 5 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsqrt_pos : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have h1 : (1 : ℝ) ≤ √(N : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have h2 : (Nat.sqrt N : ℝ) ≤ √(N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le N
  have hF : (F N : ℝ) ≤ 2 * (Nat.sqrt N : ℝ) + 3 := by
    exact_mod_cast F_le_two_sqrt_add_three N
  rw [div_le_iff₀ hsqrt_pos]
  linarith

/-! ### Section 2: Singer's Theorem for prime powers -/

/-- Singer cyclic difference basis modulo `q = p^2 + p + 1` of size `p + 1`
for any prime power `p = P ^ e` (`P` prime, `e > 0`). -/
private theorem exists_singer_diff_basis (P : ℕ) [Fact P.Prime] (e : ℕ) (he : 0 < e) :
    let p := P ^ e
    let q := p ^ 2 + p + 1
    ∃ S : Finset ℕ, (∀ s ∈ S, s < q) ∧ S.card = p + 1 ∧
      ∀ r < q, ∃ s₁ ∈ S, ∃ s₂ ∈ S, (s₁ : ZMod q) - (s₂ : ZMod q) = (r : ZMod q) := by
  classical
  intro p q
  have hP_gt1 : 1 < P := (Fact.out : P.Prime).one_lt
  have hp_gt1 : 1 < p := one_lt_pow₀ hP_gt1 (Nat.ne_of_gt he)
  have hq_pos : 0 < q := by positivity
  -- Construct `F` of cardinality `p = P ^ e` and degree-3 extension `K` of cardinality `p ^ 3`.
  let F := GaloisField P e
  let K := FiniteField.Extension F P 3
  have : Fintype F := Fintype.ofFinite F
  have : Fintype K := Fintype.ofFinite K
  have : Fintype Kˣ := Fintype.ofFinite Kˣ
  have hF_card : Fintype.card F = p := by
    simpa [F, p] using GaloisField.card P e (Nat.ne_of_gt he)
  have hF_natCard : Nat.card F = p := by
    rw [Nat.card_eq_fintype_card, hF_card]
  have hK_finrank : Module.finrank F K = 3 := FiniteField.finrank_extension F P 3
  have hK_natCard : Nat.card K = p ^ 3 := by
    rw [FiniteField.natCard_extension F P 3, hF_natCard]
  have hK_card : Fintype.card K = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card, hK_natCard]
  have hKunits_card : Fintype.card Kˣ = (p - 1) * q := by
    have h1 : Fintype.card Kˣ = Fintype.card K - 1 := by
      have hbij : (Finset.univ : Finset Kˣ).card = ((Finset.univ : Finset K).erase 0).card := by
        refine Finset.card_bij (fun u _ => (u : K)) ?_ ?_ ?_
        · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ h; exact Units.ext h
        · intro x hx
          exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
      rw [← Finset.card_univ, hbij, Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
        Finset.card_univ]
    rw [h1, hK_card]
    have hmul : (p - 1) * (p ^ 2 + p + 1) = p ^ 3 - 1 := by
      zify [Nat.one_le_of_lt hp_gt1, show 1 ≤ p ^ 3 from one_le_pow₀ (Nat.one_le_of_lt hp_gt1)]
      ring
    exact hmul.symm
  -- Pick a generator `g` of the cyclic group `Kˣ`.
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hg_order : orderOf g = (p - 1) * q := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hKunits_card]
  -- Show `(g ^ q : K)` lies in `range (algebraMap F K)`.
  have hgq_pow_p : ((g ^ q : Kˣ) : K) ^ p = ((g ^ q : Kˣ) : K) := by
    have h1 : (g ^ q) ^ (p - 1) = 1 := by
      rw [← pow_mul, mul_comm, ← hg_order, pow_orderOf_eq_one]
    have h2 : ((g ^ q : Kˣ) : K) ^ (p - 1) = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
    calc ((g ^ q : Kˣ) : K) ^ p
        = ((g ^ q : Kˣ) : K) ^ (p - 1 + 1) := by congr 1; omega
      _ = ((g ^ q : Kˣ) : K) ^ (p - 1) * ((g ^ q : Kˣ) : K) := pow_succ _ _
      _ = ((g ^ q : Kˣ) : K) := by rw [h2, one_mul]
  have hgq_in_F : ∃ c : F, algebraMap F K c = ((g ^ q : Kˣ) : K) := by
    let poly : Polynomial K := Polynomial.X ^ p - Polynomial.X
    have hpoly_ne : poly ≠ 0 := by
      intro h0
      have hdeg : poly.natDegree = p := by
        dsimp only [poly]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow p
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
          exact hp_gt1
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hpoly_deg : poly.natDegree ≤ p := by
      calc poly.natDegree
          ≤ max (Polynomial.X ^ p : Polynomial K).natDegree (Polynomial.X : Polynomial K).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ max p 1 := by
            rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
        _ = p := max_eq_left (Nat.le_of_lt hp_gt1)
    let imgF : Finset K := Finset.univ.image (algebraMap F K)
    have himgF_sub : imgF ⊆ poly.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
      simp only [poly, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, ← map_pow]
      have ha : a ^ p = a := by
        simpa [hF_card] using FiniteField.pow_card a
      rw [ha, sub_self]
    have himgF_card : imgF.card = p := by
      rw [Finset.card_image_of_injective _ (RingHom.injective (algebraMap F K)),
        Finset.card_univ, hF_card]
    have hroots_card : poly.roots.toFinset.card ≤ p :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' poly).trans hpoly_deg)
    have heq : imgF = poly.roots.toFinset :=
      Finset.eq_of_subset_of_card_le himgF_sub (by omega)
    have hmem : ((g ^ q : Kˣ) : K) ∈ poly.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
      simp only [poly, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, hgq_pow_p, sub_self]
    rw [← heq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hgq_in_F
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact (g ^ q).ne_zero hc.symm
  -- Choose a surjective `F`-linear functional `φ : K →ₗ[F] F` using a basis of `K / F`.
  let b : Module.Basis (Fin 3) F K := Module.finBasisOfFinrankEq F K hK_finrank
  let φ : K →ₗ[F] F := b.coord 0
  have hφ_surj : Function.Surjective φ := by
    intro a
    refine ⟨a • b 0, ?_⟩
    simp [φ]
  have hker_finrank : Module.finrank F (LinearMap.ker φ) = 2 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
    rw [hrange, finrank_top, Module.finrank_self, hK_finrank] at h1
    omega
  have hker_card : Nat.card (LinearMap.ker φ) = p ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F), hF_natCard, hker_finrank]
  -- Define `S` as `{i < q | φ (g ^ i) = 0}`.
  let S : Finset ℕ := (Finset.range q).filter (fun i => φ ((g ^ i : Kˣ) : K) = 0)
  -- Helper: `φ (g ^ n) = 0 ↔ n % q ∈ S`.
  have hpow_mod : ∀ n : ℕ, φ ((g ^ n : Kˣ) : K) = 0 ↔ n % q ∈ S := by
    intro n
    have hdiv : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
    have hval : ((g ^ n : Kˣ) : K) = (c ^ (n / q)) • ((g ^ (n % q) : Kˣ) : K) := by
      conv_lhs => rw [hdiv]
      rw [pow_add, pow_mul, Units.val_mul, Units.val_pow_eq_pow_val, ← hc, ← map_pow,
        Algebra.smul_def]
    rw [hval, map_smul, smul_eq_mul, mul_eq_zero]
    have hcpow : c ^ (n / q) ≠ 0 := pow_ne_zero _ hc_ne
    simp only [hcpow, false_or, S, Finset.mem_filter, Finset.mem_range, Nat.mod_lt n hq_pos,
      true_and]
  -- Cardinality of `S`: count `{x : Kˣ | φ x = 0}` in two ways.
  have hS_card : S.card = p + 1 := by
    -- Bijection `Fin q × Fin (p - 1) ≃ Kˣ` via `(i, j) ↦ g ^ (i + q * j)`.
    let f : Fin q × Fin (p - 1) → Kˣ := fun ij => g ^ (ij.1.1 + q * ij.2.1)
    have hf_inj : Function.Injective f := by
      intro ij₁ ij₂ h
      have hlt₁ : ij₁.1.1 + q * ij₁.2.1 < orderOf g := by
        rw [hg_order]
        have := ij₁.1.2
        have := ij₁.2.2
        nlinarith
      have hlt₂ : ij₂.1.1 + q * ij₂.2.1 < orderOf g := by
        rw [hg_order]
        have := ij₂.1.2
        have := ij₂.2.2
        nlinarith
      have heq_idx : ij₁.1.1 + q * ij₁.2.1 = ij₂.1.1 + q * ij₂.2.1 := by
        have hpow_inj : ∀ a b : ℕ, a < orderOf g → b < orderOf g → g ^ a = g ^ b → a = b := by
          intro a b ha hb hab
          rcases le_total a b with hle | hle
          · have h1 : g ^ (b - a) = 1 := by
              apply mul_left_cancel (a := g ^ a)
              rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hab]
            have hdvd : orderOf g ∣ b - a := orderOf_dvd_of_pow_eq_one h1
            have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
            omega
          · have h1 : g ^ (a - b) = 1 := by
              apply mul_left_cancel (a := g ^ b)
              rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hab.symm]
            have hdvd : orderOf g ∣ a - b := orderOf_dvd_of_pow_eq_one h1
            have hzero : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
            omega
        exact hpow_inj _ _ hlt₁ hlt₂ h
      have h1 : ij₁.1.1 = ij₂.1.1 := by
        have := congrArg (· % q) heq_idx
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ij₁.1.2,
          Nat.mod_eq_of_lt ij₂.1.2] at this
        exact this
      have h2 : ij₁.2.1 = ij₂.2.1 := by
        have : q * ij₁.2.1 = q * ij₂.2.1 := by omega
        exact Nat.eq_of_mul_eq_mul_left hq_pos this
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    have hf_bij : Function.Bijective f := by
      refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, ?_⟩
      simp only [Fintype.card_prod, Fintype.card_fin, hKunits_card, mul_comm]
    -- Count `{ij | φ (f ij) = 0}` = `S.card * (p - 1)`.
    let T_prod : Finset (Fin q × Fin (p - 1)) :=
      Finset.univ.filter (fun ij => φ ((f ij : Kˣ) : K) = 0)
    let T_units : Finset Kˣ := Finset.univ.filter (fun u => φ (u : K) = 0)
    have hcard_eq : T_prod.card = T_units.card := by
      refine Finset.card_bij (fun ij _ => f ij) ?_ ?_ ?_
      · intro ij hij
        simp only [T_prod, T_units, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
        exact hij
      · intro ij₁ _ ij₂ _ h
        exact hf_inj h
      · intro u hu
        obtain ⟨ij, rfl⟩ := hf_bij.2 u
        simp only [T_prod, T_units, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact ⟨ij, hu, rfl⟩
    have hT_prod_card : T_prod.card = S.card * (p - 1) := by
      have hT_eq : T_prod =
          (Finset.univ.filter (fun i : Fin q => i.1 ∈ S)) ×ˢ (Finset.univ : Finset (Fin (p - 1))) := by
        ext ⟨i, j⟩
        simp only [T_prod, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          and_true, hpow_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
      rw [hT_eq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      congr 1
      refine Finset.card_bij (fun (i : Fin q) _ => i.1) ?_ ?_ ?_
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro s hs
        have hsq : s < q := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
        exact ⟨⟨s, hsq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
    have hT_units_card : T_units.card = p ^ 2 - 1 := by
      let K_ker : Finset K := Finset.univ.filter (fun x : K => φ x = 0)
      have : Fintype (LinearMap.ker φ) := Fintype.ofFinite _
      have hK_ker_card : K_ker.card = p ^ 2 := by
        have h1 : Fintype.card (LinearMap.ker φ) = p ^ 2 := by
          rw [← Nat.card_eq_fintype_card, hker_card]
        rw [← h1]
        simpa [K_ker, LinearMap.mem_ker] using (Fintype.card_subtype (fun x : K => φ x = 0)).symm
      have hzero : (0 : K) ∈ K_ker := by
        simp [K_ker]
      have hbij : T_units.card = (K_ker.erase 0).card := by
        refine Finset.card_bij (fun u _ => (u : K)) ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_erase]
          exact ⟨u.ne_zero, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩⟩
        · intro u₁ _ u₂ _ h
          exact Units.ext h
        · intro x hx
          rw [Finset.mem_erase] at hx
          refine ⟨Units.mk0 x hx.1, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx.2).2⟩
      rw [hbij, Finset.card_erase_of_mem hzero, hK_ker_card]
    have hmul_eq : S.card * (p - 1) = (p + 1) * (p - 1) := by
      rw [← hT_prod_card, hcard_eq, hT_units_card]
      zify [Nat.one_le_of_lt hp_gt1, show 1 ≤ p ^ 2 by nlinarith]
      ring
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) hmul_eq
  -- Difference property modulo `q`.
  refine ⟨S, fun s hs => Finset.mem_range.mp (Finset.mem_filter.mp hs).1, hS_card, ?_⟩
  intro r _
  let ψ : K →ₗ[F] F × F :=
    φ.prod (φ.comp (LinearMap.mulLeft F ((g ^ r : Kˣ) : K)))
  have hnot_inj : ¬ Function.Injective ψ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hK_finrank, Module.finrank_prod, Module.finrank_self] at hle
    omega
  have hker_nontriv : ∃ x : K, x ≠ 0 ∧ ψ x = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    exact hall x hx0 hx
  obtain ⟨x, hx0, hψx⟩ := hker_nontriv
  have hφx : φ x = 0 := congrArg Prod.fst hψx
  have hφgx : φ (((g ^ r : Kˣ) : K) * x) = 0 := congrArg Prod.snd hψx
  let u : Kˣ := Units.mk0 x hx0
  have hu_mem : u ∈ Subgroup.zpowers g := hg u
  rcases Subgroup.mem_zpowers_iff.mp hu_mem with ⟨k, hk⟩
  -- Convert integer power `g ^ k = u` to a natural power `g ^ m = u`.
  have hord_pos : 0 < orderOf g := by
    rw [hg_order]
    have : 0 < p - 1 := by omega
    positivity
  set m : ℕ := (k % (orderOf g : ℤ)).toNat
  have hm_eq : g ^ m = u := by
    have hnonneg : 0 ≤ k % (orderOf g : ℤ) :=
      Int.emod_nonneg k (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hord_pos))
    have hzm : (m : ℤ) = k % (orderOf g : ℤ) := Int.toNat_of_nonneg hnonneg
    rw [← zpow_natCast, hzm, zpow_mod_orderOf, hk]
  have hs₂ : m % q ∈ S := by
    rw [← hpow_mod, hm_eq]
    exact hφx
  have hs₁ : (m + r) % q ∈ S := by
    rw [← hpow_mod, pow_add, mul_comm (g ^ m), Units.val_mul, hm_eq]
    exact hφgx
  refine ⟨(m + r) % q, hs₁, m % q, hs₂, ?_⟩
  have h1 : (((m + r) % q : ℕ) : ZMod q) = ((m + r : ℕ) : ZMod q) := by
    rw [ZMod.natCast_mod]
  have h2 : ((m % q : ℕ) : ZMod q) = (m : ZMod q) := by
    rw [ZMod.natCast_mod]
  rw [h1, h2, Nat.cast_add, add_sub_cancel_left]

/-! ### Section 3: Ruler blowup and Double-Singer Master Inequality -/

/-- Blowing up an `M`-perfect ruler `A` by a cyclic difference basis `S` modulo `q`
yields an `(M * q)`-perfect ruler `B` of cardinality `≤ A.card * S.card`. -/
private lemma blowup_cover {M Mmax q : ℕ} (hq : 0 < q) {A S : Finset ℕ}
    (hA_le : ∀ a ∈ A, a ≤ Mmax) (hA_perf : PerfectRuler M A)
    (hS_lt : ∀ s ∈ S, s < q)
    (hS_cov : ∀ r < q, ∃ s₁ ∈ S, ∃ s₂ ∈ S, (s₁ : ZMod q) - (s₂ : ZMod q) = (r : ZMod q)) :
    ∃ B : Finset ℕ, B.card ≤ A.card * S.card ∧
      (∀ b ∈ B, b ≤ Mmax * q + (q - 1)) ∧ PerfectRuler (M * q) B := by
  let B : Finset ℕ := (A ×ˢ S).image (fun p => p.1 * q + p.2)
  have hA_nonempty : A.Nonempty := by
    obtain ⟨a₀, ha₀, _, _, _⟩ := hA_perf 0 (Finset.mem_range.mpr (Nat.succ_pos M))
    exact ⟨a₀, ha₀⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by rw [Finset.card_product])
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨⟨a, s⟩, has, rfl⟩
    rcases Finset.mem_product.mp has with ⟨ha, hs⟩
    have h1 := hA_le a ha
    have h2 := hS_lt s hs
    have h3 : a * q ≤ Mmax * q := Nat.mul_le_mul_right q h1
    dsimp only
    omega
  · intro d hd
    have hd_le : d ≤ M * q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    by_cases hd_eq : d = M * q
    · by_cases hM0 : M = 0
      · obtain ⟨a₀, ha₀⟩ := hA_nonempty
        obtain ⟨s₀, hs₀, _, _, _⟩ := hS_cov 0 hq
        refine ⟨a₀ * q + s₀, Finset.mem_image.mpr ⟨(a₀, s₀), Finset.mem_product.mpr ⟨ha₀, hs₀⟩, rfl⟩,
                a₀ * q + s₀, Finset.mem_image.mpr ⟨(a₀, s₀), Finset.mem_product.mpr ⟨ha₀, hs₀⟩, rfl⟩, ?_⟩
        rw [hd_eq, hM0, zero_mul, Nat.sub_self]
      · obtain ⟨a₀, ha₀, a₁, ha₁, ha_diff⟩ := hA_perf M (Finset.mem_range.mpr (Nat.lt_succ_self M))
        obtain ⟨s₀, hs₀, _, _, _⟩ := hS_cov 0 hq
        refine ⟨a₀ * q + s₀, Finset.mem_image.mpr ⟨(a₀, s₀), Finset.mem_product.mpr ⟨ha₀, hs₀⟩, rfl⟩,
                a₁ * q + s₀, Finset.mem_image.mpr ⟨(a₁, s₀), Finset.mem_product.mpr ⟨ha₁, hs₀⟩, rfl⟩, ?_⟩
        rw [Nat.add_sub_add_right, ← Nat.sub_mul, ← ha_diff, hd_eq]
    · have hd_lt : d < M * q := Nat.lt_of_le_of_ne hd_le hd_eq
      set u := d / q
      set r := d % q
      have hr_lt : r < q := Nat.mod_lt d hq
      have hu_lt : u < M := (Nat.div_lt_iff_lt_mul hq).mpr hd_lt
      have hd_decomp : u * q + r = d := by
        rw [mul_comm]
        exact Nat.div_add_mod d q
      obtain ⟨s₁, hs₁, s₂, hs₂, hs_mod⟩ := hS_cov r hr_lt
      have hs₁_lt : s₁ < q := hS_lt s₁ hs₁
      have hs₂_lt : s₂ < q := hS_lt s₂ hs₂
      have : NeZero q := ⟨Nat.ne_of_gt hq⟩
      by_cases hs_le : s₂ ≤ s₁
      · have hdiff_eq : s₁ - s₂ = r := by
          have hz : ((s₁ - s₂ : ℕ) : ZMod q) = (r : ZMod q) := by
            rw [Nat.cast_sub hs_le, hs_mod]
          have hval := congrArg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt hr_lt] at hval
          exact hval
        by_cases hu0 : u = 0
        · obtain ⟨a₀, ha₀⟩ := hA_nonempty
          refine ⟨a₀ * q + s₂, Finset.mem_image.mpr ⟨(a₀, s₂), Finset.mem_product.mpr ⟨ha₀, hs₂⟩, rfl⟩,
                  a₀ * q + s₁, Finset.mem_image.mpr ⟨(a₀, s₁), Finset.mem_product.mpr ⟨ha₀, hs₁⟩, rfl⟩, ?_⟩
          rw [Nat.add_sub_add_left, hdiff_eq, ← hd_decomp, hu0, zero_mul, zero_add]
        · obtain ⟨a₀, ha₀, a₁, ha₁, ha_diff⟩ :=
            hA_perf u (Finset.mem_range.mpr (by omega))
          have ha_le : a₀ ≤ a₁ :=
            le_of_lt (Nat.sub_pos_iff_lt.mp (by rw [← ha_diff]; omega))
          have hsub_eq : (a₁ * q + s₁) - (a₀ * q + s₂) = (a₁ - a₀) * q + (s₁ - s₂) := by
            have hle_tot : a₀ * q + s₂ ≤ a₁ * q + s₁ :=
              Nat.add_le_add (Nat.mul_le_mul_right q ha_le) hs_le
            zify [hle_tot, ha_le, hs_le]; ring
          refine ⟨a₀ * q + s₂, Finset.mem_image.mpr ⟨(a₀, s₂), Finset.mem_product.mpr ⟨ha₀, hs₂⟩, rfl⟩,
                  a₁ * q + s₁, Finset.mem_image.mpr ⟨(a₁, s₁), Finset.mem_product.mpr ⟨ha₁, hs₁⟩, rfl⟩, ?_⟩
          rw [hsub_eq, ← ha_diff, hdiff_eq, hd_decomp]
      · push Not at hs_le
        have hdiff_eq : q + s₁ - s₂ = r := by
          have hz : ((q + s₁ - s₂ : ℕ) : ZMod q) = (r : ZMod q) := by
            rw [Nat.cast_sub (by omega : s₂ ≤ q + s₁), Nat.cast_add, ZMod.natCast_self, zero_add,
              hs_mod]
          have hval := congrArg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt hr_lt] at hval
          exact hval
        obtain ⟨a₀, ha₀, a₁, ha₁, ha_diff⟩ :=
          hA_perf (u + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ hu_lt))
        have ha_lt : a₀ < a₁ :=
          Nat.sub_pos_iff_lt.mp (by rw [← ha_diff]; exact Nat.succ_pos u)
        have hle_mul : a₀ * q + q ≤ a₁ * q := by
          calc a₀ * q + q = (a₀ + 1) * q := by ring
            _ ≤ a₁ * q := Nat.mul_le_mul_right q ha_lt
        have hsub_eq : (a₁ * q + s₁) - (a₀ * q + s₂) = (a₁ - a₀ - 1) * q + (q + s₁ - s₂) := by
          have hle_tot : a₀ * q + s₂ ≤ a₁ * q + s₁ := by omega
          have h1 : 1 ≤ a₁ - a₀ := by omega
          zify [hle_tot, h1, le_of_lt ha_lt, show s₂ ≤ q + s₁ by omega]; ring
        refine ⟨a₀ * q + s₂, Finset.mem_image.mpr ⟨(a₀, s₂), Finset.mem_product.mpr ⟨ha₀, hs₂⟩, rfl⟩,
                a₁ * q + s₁, Finset.mem_image.mpr ⟨(a₁, s₁), Finset.mem_product.mpr ⟨ha₁, hs₁⟩, rfl⟩, ?_⟩
        rw [hsub_eq, ← ha_diff, Nat.add_sub_cancel, hdiff_eq, hd_decomp]

/-- Double-Singer Master Inequality: combining a minimal `M`-ruler with Singer sets for
`p₁ = 2 ^ a` and `p₂ = 3 ^ b` plus a tail grid yields an upper bound on `F N` for all
`N ≥ (M + 1) * q₁ * q₂`. -/
private theorem F_le_double_singer {M a b N : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hN : (M + 1) * ((2 ^ a) ^ 2 + 2 ^ a + 1) * ((3 ^ b) ^ 2 + 3 ^ b + 1) ≤ N) :
    let p₁ := 2 ^ a
    let p₂ := 3 ^ b
    let q₁ := p₁ ^ 2 + p₁ + 1
    let q₂ := p₂ ^ 2 + p₂ + 1
    F N ≤ F M * (p₁ + 1) * (p₂ + 1) + 2 * Nat.sqrt (N - M * q₁ * q₂) + 3 := by
  intro p₁ p₂ q₁ q₂
  have hq₁_pos : 0 < q₁ := by positivity
  have hq₂_pos : 0 < q₂ := by positivity
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨A, hA_le, hA_perf, hA_card⟩ := exists_min_ruler M
  obtain ⟨S₁, hS₁_lt, hS₁_card, hS₁_cov⟩ := exists_singer_diff_basis 2 a ha
  obtain ⟨S₂, hS₂_lt, hS₂_card, hS₂_cov⟩ := exists_singer_diff_basis 3 b hb
  obtain ⟨B₁, hB₁_card, hB₁_le, hB₁_perf⟩ := blowup_cover hq₁_pos hA_le hA_perf hS₁_lt hS₁_cov
  obtain ⟨B₂, hB₂_card, hB₂_le, hB₂_perf⟩ := blowup_cover hq₂_pos hB₁_le hB₁_perf hS₂_lt hS₂_cov
  have hMq_le_N : M * q₁ * q₂ ≤ N := by
    calc M * q₁ * q₂ ≤ (M + 1) * q₁ * q₂ := by nlinarith
      _ ≤ N := hN
  obtain ⟨C, hC_le, hC_card, hC_cov⟩ := exists_tail_grid hMq_le_N
  have hB₂_le_N : ∀ x ∈ B₂, x ≤ N := by
    intro x hx
    have h1 := hB₂_le x hx
    have h2 : (M * q₁ + (q₁ - 1)) * q₂ + (q₂ - 1) < (M + 1) * q₁ * q₂ := by
      zify [hq₁_pos, hq₂_pos]
      nlinarith
    exact le_trans h1 (le_trans (le_of_lt h2) hN)
  have hperf : PerfectRuler N (B₂ ∪ C) := by
    intro d hd
    have hd_le : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    by_cases hle : d ≤ M * q₁ * q₂
    · obtain ⟨a₀, ha₀, a₁, ha₁, hdiff⟩ := hB₂_perf d (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      exact ⟨a₀, Finset.mem_union_left _ ha₀, a₁, Finset.mem_union_left _ ha₁, hdiff⟩
    · obtain ⟨a₀, ha₀, a₁, ha₁, hdiff⟩ := hC_cov d (by omega) hd_le
      exact ⟨a₀, Finset.mem_union_right _ ha₀, a₁, Finset.mem_union_right _ ha₁, hdiff⟩
  have hsub : ∀ x ∈ B₂ ∪ C, x ≤ N := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hB₂_le_N x hx
    · exact hC_le x hx
  calc F N ≤ (B₂ ∪ C).card := F_le_card hsub hperf
    _ ≤ B₂.card + C.card := Finset.card_union_le B₂ C
    _ ≤ B₁.card * S₂.card + (2 * Nat.sqrt (N - M * q₁ * q₂) + 3) :=
        Nat.add_le_add hB₂_card hC_card
    _ ≤ (A.card * S₁.card) * S₂.card + (2 * Nat.sqrt (N - M * q₁ * q₂) + 3) := by
        gcongr
    _ = F M * (p₁ + 1) * (p₂ + 1) + 2 * Nat.sqrt (N - M * q₁ * q₂) + 3 := by
        rw [hA_card, hS₁_card, hS₂_card, add_assoc]

/-! ### Section 4: Kronecker density of `4^a * 9^b` and existence of `lim F(N) / √N` -/

private lemma log4_div_log9_mul_nat_ne_int {d : ℕ} (hd : 0 < d) (c : ℤ) :
    (d : ℝ) * (Real.log 4 / Real.log 9) ≠ (c : ℝ) := by
  intro h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hratio : Real.log 4 / Real.log 9 = Real.log 2 / Real.log 3 := by
    rw [hlog4, hlog9]; field_simp
  rw [hratio] at h
  have hc_pos : (0 : ℝ) < (c : ℝ) := by
    rw [← h]
    positivity
  have hc_int_pos : (0 : ℤ) < c := Int.cast_pos.mp hc_pos
  set u : ℕ := c.toNat
  have hcu : (u : ℤ) = c := Int.toNat_of_nonneg (le_of_lt hc_int_pos)
  have hcuR : (u : ℝ) = (c : ℝ) := by exact_mod_cast hcu
  have heq_log : (d : ℝ) * Real.log 2 = (u : ℝ) * Real.log 3 := by
    rw [hcuR, ← h]
    field_simp
  have hpow_log : Real.log ((2 ^ d : ℕ) : ℝ) = Real.log ((3 ^ u : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, heq_log]
  have hpow_eqR : ((2 ^ d : ℕ) : ℝ) = ((3 ^ u : ℕ) : ℝ) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hpow_log
  have hpow_eq : 2 ^ d = 3 ^ u := Nat.cast_injective hpow_eqR
  have hmod := congrArg (· % 2) hpow_eq
  have h2mod : 2 ^ d % 2 = 0 := by
    simp [Nat.pow_mod, Nat.ne_of_gt hd]
  have h3mod : 3 ^ u % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  omega

/-- Kronecker-style one-sided density of `{-j * (log 4 / log 9) mod 1}` with uniform bound `K`. -/
private lemma exists_fract_sub_mul_lt {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ y : ℝ, ∃ j ≤ K, Int.fract (y - (j : ℝ) * (Real.log 4 / Real.log 9)) < η := by
  set α := Real.log 4 / Real.log 9
  set ε := min η 1
  have hε_pos : 0 < ε := lt_min hη one_pos
  have hε_le_η : ε ≤ η := min_le_left _ _
  have hε_le_one : ε ≤ 1 := min_le_right _ _
  set m : ℕ := Nat.ceil (1 / ε) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real : (0 : ℝ) < (m : ℝ) := by positivity
  have hinv_m : 1 / (m : ℝ) < ε := by
    have h1 : 1 / ε < (m : ℝ) := by
      have := Nat.le_ceil (1 / ε)
      push_cast [m]
      linarith
    rw [div_lt_iff₀ hm_real]
    have := (div_lt_iff₀ hε_pos).mp h1
    linarith
  -- Pigeonhole on `Fin (m + 1) → Fin m` via `k ↦ ⌊m * fract (k * α)⌋`.
  let bin : Fin (m + 1) → Fin m := fun k =>
    ⟨Nat.floor ((m : ℝ) * Int.fract ((k.1 : ℝ) * α)), by
      rw [Nat.floor_lt (by positivity : 0 ≤ (m : ℝ) * Int.fract ((k.1 : ℝ) * α))]
      have hlt1 : Int.fract ((k.1 : ℝ) * α) < 1 := Int.fract_lt_one _
      nlinarith⟩
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hbin_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  have hlt_or : k₁.1 < k₂.1 ∨ k₂.1 < k₁.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  have hex : ∃ a b : ℕ, a < b ∧
      |Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α)| < 1 / (m : ℝ) := by
    have hclose : ∀ x y : Fin (m + 1), bin x = bin y →
        |Int.fract ((x.1 : ℝ) * α) - Int.fract ((y.1 : ℝ) * α)| < 1 / (m : ℝ) := by
      intro x y hxy
      have hfl : Nat.floor ((m : ℝ) * Int.fract ((x.1 : ℝ) * α)) =
          Nat.floor ((m : ℝ) * Int.fract ((y.1 : ℝ) * α)) := congrArg Fin.val hxy
      set n := Nat.floor ((m : ℝ) * Int.fract ((x.1 : ℝ) * α))
      have hx1 : (n : ℝ) ≤ (m : ℝ) * Int.fract ((x.1 : ℝ) * α) :=
        Nat.floor_le (by positivity)
      have hx2 : (m : ℝ) * Int.fract ((x.1 : ℝ) * α) < (n : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hy1 : (n : ℝ) ≤ (m : ℝ) * Int.fract ((y.1 : ℝ) * α) := by
        rw [hfl]; exact Nat.floor_le (by positivity)
      have hy2 : (m : ℝ) * Int.fract ((y.1 : ℝ) * α) < (n : ℝ) + 1 := by
        rw [hfl]; exact Nat.lt_floor_add_one _
      rw [abs_lt]
      constructor
      · rw [← neg_div, div_lt_iff₀ hm_real]; nlinarith
      · rw [lt_div_iff₀ hm_real]; nlinarith
    rcases hlt_or with hlt | hlt
    · exact ⟨k₁.1, k₂.1, hlt, hclose k₂ k₁ hbin_eq.symm⟩
    · exact ⟨k₂.1, k₁.1, hlt, hclose k₁ k₂ hbin_eq⟩
  obtain ⟨a, b, hab, hdiff_small⟩ := hex
  set d : ℕ := b - a
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hab
  set β : ℝ := Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α)
  set c : ℤ := ⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋
  have hβ_eq : β = (d : ℝ) * α - (c : ℝ) := by
    have hd_cast : (d : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hab)
    simp only [β, c, Int.fract, Int.cast_sub, hd_cast]
    ring
  have hβ_ne : β ≠ 0 := by
    intro h0
    have : (d : ℝ) * α = (c : ℝ) := by linarith
    exact log4_div_log9_mul_nat_ne_int hd_pos c this
  have hβ_abs : |β| < ε := hdiff_small.trans hinv_m
  rcases lt_or_gt_of_ne hβ_ne with hβ_neg | hβ_pos
  · -- Case `β < 0`: let `γ = -β ∈ (0, ε)`.
    set γ := -β
    have hγ_pos : 0 < γ := neg_pos.mpr hβ_neg
    have hγ_lt : γ < ε := by simpa [γ, abs_of_neg hβ_neg] using hβ_abs
    refine ⟨(Nat.floor (1 / γ) + 1) * d, fun y => ?_⟩
    set z := Int.fract y
    have hz0 : 0 ≤ z := Int.fract_nonneg y
    have hz1 : z < 1 := Int.fract_lt_one y
    by_cases hz_small : z < η
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simpa [z] using hz_small
    · set r : ℕ := Nat.floor ((1 - z) / γ) + 1
      have hr_le : r ≤ Nat.floor (1 / γ) + 1 :=
        Nat.add_le_add_right
          (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) (le_of_lt hγ_pos))) 1
      refine ⟨r * d, Nat.mul_le_mul_right d hr_le, ?_⟩
      have h1 : 1 - z < (r : ℝ) * γ := by
        have hlt := Nat.lt_floor_add_one ((1 - z) / γ)
        have : (1 - z) / γ < (r : ℝ) := by simpa [r] using hlt
        exact (div_lt_iff₀ hγ_pos).mp this
      have h2 : ((Nat.floor ((1 - z) / γ) : ℕ) : ℝ) * γ ≤ 1 - z := by
        have hle := Nat.floor_le (a := (1 - z) / γ) (div_nonneg (by linarith) (le_of_lt hγ_pos))
        exact (le_div_iff₀ hγ_pos).mp hle
      have hr_cast : (r : ℝ) = (Nat.floor ((1 - z) / γ) : ℝ) + 1 := by push_cast [r]; rfl
      have hrem_nonneg : 0 ≤ z + (r : ℝ) * γ - 1 := by linarith
      have hrem_le : z + (r : ℝ) * γ - 1 ≤ γ := by rw [hr_cast]; linarith
      have hrem_lt_one : z + (r : ℝ) * γ - 1 < 1 := lt_of_le_of_lt hrem_le (lt_of_lt_of_le hγ_lt hε_le_one)
      have hshift : y - ((r * d : ℕ) : ℝ) * α =
          (z + (r : ℝ) * γ - 1) + ((⌊y⌋ - (r : ℤ) * c + 1 : ℤ) : ℝ) := by
        have hda : (d : ℝ) * α = (c : ℝ) - γ := by linarith [hβ_eq]
        have hy : y = z + (⌊y⌋ : ℝ) := (Int.fract_add_floor y).symm
        push_cast
        nlinarith [hda, hy]
      rw [hshift, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hrem_nonneg, hrem_lt_one⟩]
      exact lt_of_le_of_lt hrem_le (lt_of_lt_of_le hγ_lt hε_le_η)
  · -- Case `0 < β < ε`.
    have hβ_lt : β < ε := by simpa [abs_of_pos hβ_pos] using hβ_abs
    refine ⟨Nat.floor (1 / β) * d, fun y => ?_⟩
    set z := Int.fract y
    have hz0 : 0 ≤ z := Int.fract_nonneg y
    have hz1 : z < 1 := Int.fract_lt_one y
    set r : ℕ := Nat.floor (z / β)
    have hr_le : r ≤ Nat.floor (1 / β) :=
      Nat.floor_mono (div_le_div_of_nonneg_right (le_of_lt hz1) (le_of_lt hβ_pos))
    refine ⟨r * d, Nat.mul_le_mul_right d hr_le, ?_⟩
    have h1 : (r : ℝ) * β ≤ z := (le_div_iff₀ hβ_pos).mp (Nat.floor_le (div_nonneg hz0 (le_of_lt hβ_pos)))
    have h2 : z < ((r : ℝ) + 1) * β := (div_lt_iff₀ hβ_pos).mp (Nat.lt_floor_add_one (z / β))
    have hrem_nonneg : 0 ≤ z - (r : ℝ) * β := by linarith
    have hrem_lt : z - (r : ℝ) * β < β := by linarith
    have hrem_lt_one : z - (r : ℝ) * β < 1 := lt_trans hrem_lt (lt_of_lt_of_le hβ_lt hε_le_one)
    have hshift : y - ((r * d : ℕ) : ℝ) * α =
        (z - (r : ℝ) * β) + ((⌊y⌋ - (r : ℤ) * c : ℤ) : ℝ) := by
      have hda : (d : ℝ) * α = β + (c : ℝ) := by linarith [hβ_eq]
      have hy : y = z + (⌊y⌋ : ℝ) := (Int.fract_add_floor y).symm
      push_cast
      nlinarith [hda, hy]
    rw [hshift, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hrem_nonneg, hrem_lt_one⟩]
    exact lt_trans hrem_lt (lt_of_lt_of_le hβ_lt hε_le_η)

/-- For any fixed `M`, `A₀`, `B₀`, and `δ ∈ (0, 1)`, every sufficiently large `N` has
`a ≥ A₀, b ≥ B₀` with `(1 - δ) N ≤ (M + 1) q₁ q₂ ≤ N`. -/
private lemma exists_double_singer_approx {M A₀ B₀ : ℕ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ a ≥ A₀, ∃ b ≥ B₀,
      let q₁ : ℕ := (2 ^ a) ^ 2 + 2 ^ a + 1
      let q₂ : ℕ := (3 ^ b) ^ 2 + 3 ^ b + 1
      (1 - δ) * (N : ℝ) ≤ (((M + 1) * q₁ * q₂ : ℕ) : ℝ) ∧ (M + 1) * q₁ * q₂ ≤ N := by
  set A₁ : ℕ := max A₀ (Nat.ceil (16 / δ) + 1)
  set B₁ : ℕ := max B₀ (Nat.ceil (16 / δ) + 1)
  have hA₁_ge : A₀ ≤ A₁ := le_max_left _ _
  have hB₁_ge : B₀ ≤ B₁ := le_max_left _ _
  have h2_bound : ∀ a ≥ A₁, ((2 ^ a) ^ 2 + 2 ^ a + 1 : ℝ) ≤ (1 + δ / 8) * (4 : ℝ) ^ a := by
    intro a ha
    have ha_ge : 16 / δ < (a : ℝ) := by
      have h1 : Nat.ceil (16 / δ) + 1 ≤ a := (le_max_right _ _).trans ha
      have h2 : 16 / δ ≤ (Nat.ceil (16 / δ) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (16 / δ) : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h1
      linarith
    have hpow_ge : (a : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := a))
    have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    have h2a_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
    have h4a : (4 : ℝ) ^ a = ((2 : ℝ) ^ a) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, pow_right_comm]
    rw [h4a]
    have hδ_mul : 2 ≤ (δ / 8) * (2 : ℝ) ^ a := by
      have : 16 / δ < (2 : ℝ) ^ a := lt_of_lt_of_le ha_ge hpow_ge
      have := (div_lt_iff₀ hδ0).mp this
      linarith
    nlinarith
  have h3_bound : ∀ b ≥ B₁, ((3 ^ b) ^ 2 + 3 ^ b + 1 : ℝ) ≤ (1 + δ / 8) * (9 : ℝ) ^ b := by
    intro b hb
    have hb_ge : 16 / δ < (b : ℝ) := by
      have h1 : Nat.ceil (16 / δ) + 1 ≤ b := (le_max_right _ _).trans hb
      have h2 : 16 / δ ≤ (Nat.ceil (16 / δ) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (16 / δ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h1
      linarith
    have hpow_ge : (b : ℝ) ≤ (3 : ℝ) ^ b := by
      have h2b : b ≤ 2 ^ b := Nat.le_of_lt Nat.lt_two_pow_self
      have h23 : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by norm_num) b
      exact_mod_cast h2b.trans h23
    have h3b_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    have h9b : (9 : ℝ) ^ b = ((3 : ℝ) ^ b) ^ 2 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, pow_right_comm]
    rw [h9b]
    have hδ_mul : 2 ≤ (δ / 8) * (3 : ℝ) ^ b := by
      have : 16 / δ < (3 : ℝ) ^ b := lt_of_lt_of_le hb_ge hpow_ge
      have := (div_lt_iff₀ hδ0).mp this
      linarith
    nlinarith
  have hprod_factor : (1 + δ / 8) * (1 + δ / 8) ≤ 1 + δ / 2 := by nlinarith
  have hratio_pos : 0 < (1 - δ) * (1 + δ / 2) := by nlinarith
  have hratio_lt1 : (1 - δ) * (1 + δ / 2) < 1 := by nlinarith
  set η : ℝ := -Real.log ((1 - δ) * (1 + δ / 2))
  have hη_pos : 0 < η := neg_pos.mpr (Real.log_neg hratio_pos hratio_lt1)
  have hlog9_pos : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ := exists_fract_sub_mul_lt (div_pos hη_pos hlog9_pos)
  set T₀ : ℝ := ((A₁ + K : ℕ) : ℝ) * Real.log 4 + (B₁ : ℝ) * Real.log 9
  set N₀ : ℕ := Nat.ceil (Real.exp T₀ * ((M + 1 : ℝ) * (1 + δ / 2))) + 1
  refine ⟨N₀, fun N hN => ?_⟩
  have hM1_pos : (0 : ℝ) < (M + 1 : ℝ) * (1 + δ / 2) := by positivity
  have hN_gt : Real.exp T₀ * ((M + 1 : ℝ) * (1 + δ / 2)) < (N : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp T₀ * ((M + 1 : ℝ) * (1 + δ / 2)))
    have h2 : (Nat.ceil (Real.exp T₀ * ((M + 1 : ℝ) * (1 + δ / 2))) : ℝ) + 1 ≤ (N : ℝ) := by
      dsimp only [N₀] at hN
      exact_mod_cast hN
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
  set T : ℝ := Real.log ((N : ℝ) / ((M + 1 : ℝ) * (1 + δ / 2)))
  have hT_ge : T₀ ≤ T := by
    rw [← Real.exp_le_exp, Real.exp_log (div_pos hN_pos hM1_pos), le_div_iff₀ hM1_pos]
    exact le_of_lt hN_gt
  set y : ℝ := (T - (A₁ : ℝ) * Real.log 4) / Real.log 9
  obtain ⟨j, hjK, hj_fract⟩ := hK y
  set a : ℕ := A₁ + j
  have ha_ge : A₁ ≤ a := Nat.le_add_right _ _
  have hy_sub : y - (j : ℝ) * (Real.log 4 / Real.log 9) =
      (T - (a : ℝ) * Real.log 4) / Real.log 9 := by
    simp only [y, a, Nat.cast_add]
    field_simp
    ring
  rw [hy_sub] at hj_fract
  set z : ℝ := (T - (a : ℝ) * Real.log 4) / Real.log 9
  have hz_ge : (B₁ : ℝ) ≤ z := by
    rw [le_div_iff₀ hlog9_pos]
    have haj : (a : ℝ) ≤ ((A₁ + K : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_left hjK A₁
    have : (a : ℝ) * Real.log 4 ≤ ((A₁ + K : ℕ) : ℝ) * Real.log 4 :=
      mul_le_mul_of_nonneg_right haj (le_of_lt hlog4_pos)
    linarith [hT_ge]
  have hfl_ge : (B₁ : ℤ) ≤ ⌊z⌋ := Int.le_floor.mpr (by exact_mod_cast hz_ge)
  set b : ℕ := ⌊z⌋.toNat
  have hb_int : (b : ℤ) = ⌊z⌋ := Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg B₁) hfl_ge)
  have hb_ge : B₁ ≤ b := by
    have : (B₁ : ℤ) ≤ (b : ℤ) := hb_int ▸ hfl_ge
    exact_mod_cast this
  have hb_real : (b : ℝ) = (⌊z⌋ : ℝ) := by exact_mod_cast hb_int
  have hz_diff_nonneg : 0 ≤ z - (b : ℝ) := by
    rw [hb_real]; exact Int.fract_nonneg z
  have hz_diff_lt : z - (b : ℝ) < η / Real.log 9 := by
    rw [hb_real]; exact hj_fract
  have hlog_le : (a : ℝ) * Real.log 4 + (b : ℝ) * Real.log 9 ≤ T := by
    have h1 : 0 ≤ (z - (b : ℝ)) * Real.log 9 := mul_nonneg hz_diff_nonneg (le_of_lt hlog9_pos)
    have h2 : z * Real.log 9 = T - (a : ℝ) * Real.log 4 := div_mul_cancel₀ _ (ne_of_gt hlog9_pos)
    linarith
  have hlog_ge : T - η ≤ (a : ℝ) * Real.log 4 + (b : ℝ) * Real.log 9 := by
    have h1 : (z - (b : ℝ)) * Real.log 9 < η := (lt_div_iff₀ hlog9_pos).mp hz_diff_lt
    have h2 : z * Real.log 9 = T - (a : ℝ) * Real.log 4 := div_mul_cancel₀ _ (ne_of_gt hlog9_pos)
    linarith
  have hexp_ab : Real.exp ((a : ℝ) * Real.log 4 + (b : ℝ) * Real.log 9) = (4 : ℝ) ^ a * (9 : ℝ) ^ b := by
    rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
      Real.exp_log (by positivity)]
  have hexp_T : Real.exp T = (N : ℝ) / ((M + 1 : ℝ) * (1 + δ / 2)) :=
    Real.exp_log (div_pos hN_pos hM1_pos)
  have h49_le : (4 : ℝ) ^ a * (9 : ℝ) ^ b ≤ (N : ℝ) / ((M + 1 : ℝ) * (1 + δ / 2)) := by
    rw [← hexp_ab, ← hexp_T]
    exact Real.exp_le_exp.mpr hlog_le
  have h49_ge : (1 - δ) * (N : ℝ) / (M + 1 : ℝ) ≤ (4 : ℝ) ^ a * (9 : ℝ) ^ b := by
    have h1 : Real.exp (T - η) ≤ Real.exp ((a : ℝ) * Real.log 4 + (b : ℝ) * Real.log 9) :=
      Real.exp_le_exp.mpr hlog_ge
    rw [hexp_ab, Real.exp_sub, hexp_T, Real.exp_neg, Real.exp_log hratio_pos] at h1
    have hsimp : (N : ℝ) / ((M + 1 : ℝ) * (1 + δ / 2)) / ((1 - δ) * (1 + δ / 2))⁻¹ =
        (1 - δ) * (N : ℝ) / (M + 1 : ℝ) := by
      have h1d : (1 + δ / 2 : ℝ) ≠ 0 := by linarith
      have hM1 : (M + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  refine ⟨a, hA₁_ge.trans ha_ge, b, hB₁_ge.trans hb_ge, ?_, ?_⟩
  · have hq₁_ge : (4 : ℝ) ^ a ≤ ((2 : ℝ) ^ a) ^ 2 + (2 : ℝ) ^ a + 1 := by
      have h4a : (4 : ℝ) ^ a = ((2 : ℝ) ^ a) ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, pow_right_comm]
      rw [h4a, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    have hq₂_ge : (9 : ℝ) ^ b ≤ ((3 : ℝ) ^ b) ^ 2 + (3 : ℝ) ^ b + 1 := by
      have h9b : (9 : ℝ) ^ b = ((3 : ℝ) ^ b) ^ 2 := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, pow_right_comm]
      rw [h9b, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    have hprod_ge : (4 : ℝ) ^ a * (9 : ℝ) ^ b ≤
        (((2 : ℝ) ^ a) ^ 2 + (2 : ℝ) ^ a + 1) * (((3 : ℝ) ^ b) ^ 2 + (3 : ℝ) ^ b + 1) :=
      mul_le_mul hq₁_ge hq₂_ge (by positivity) (by positivity)
    have hM1_pos' : (0 : ℝ) < (M + 1 : ℝ) := by positivity
    have hstep := (div_le_iff₀ hM1_pos').mp h49_ge
    push_cast
    calc (1 - δ) * (N : ℝ)
        ≤ ((M : ℝ) + 1) * ((4 : ℝ) ^ a * (9 : ℝ) ^ b) := by linarith
      _ ≤ ((M : ℝ) + 1) *
            ((((2 : ℝ) ^ a) ^ 2 + (2 : ℝ) ^ a + 1) * (((3 : ℝ) ^ b) ^ 2 + (3 : ℝ) ^ b + 1)) :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      _ = ((M : ℝ) + 1) * (((2 : ℝ) ^ a) ^ 2 + (2 : ℝ) ^ a + 1) *
            (((3 : ℝ) ^ b) ^ 2 + (3 : ℝ) ^ b + 1) := by ring
  · have hreal : (((M + 1) * ((2 ^ a) ^ 2 + 2 ^ a + 1) * ((3 ^ b) ^ 2 + 3 ^ b + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      have hq₁ := h2_bound a ha_ge
      have hq₂ := h3_bound b hb_ge
      have hmul : (((2 : ℝ) ^ a) ^ 2 + (2 : ℝ) ^ a + 1) * (((3 : ℝ) ^ b) ^ 2 + (3 : ℝ) ^ b + 1) ≤
          ((1 + δ / 8) * (4 : ℝ) ^ a) * ((1 + δ / 8) * (9 : ℝ) ^ b) :=
        mul_le_mul hq₁ hq₂ (by positivity) (by positivity)
      have hmul2 : ((1 + δ / 8) * (4 : ℝ) ^ a) * ((1 + δ / 8) * (9 : ℝ) ^ b) ≤
          (1 + δ / 2) * ((4 : ℝ) ^ a * (9 : ℝ) ^ b) := by
        calc ((1 + δ / 8) * (4 : ℝ) ^ a) * ((1 + δ / 8) * (9 : ℝ) ^ b)
            = ((1 + δ / 8) * (1 + δ / 8)) * ((4 : ℝ) ^ a * (9 : ℝ) ^ b) := by ring
          _ ≤ (1 + δ / 2) * ((4 : ℝ) ^ a * (9 : ℝ) ^ b) :=
              mul_le_mul_of_nonneg_right hprod_factor (by positivity)
      have h49_N : ((M : ℝ) + 1) * (1 + δ / 2) * ((4 : ℝ) ^ a * (9 : ℝ) ^ b) ≤ (N : ℝ) := by
        have := (le_div_iff₀ hM1_pos).mp h49_le
        linarith
      calc ((M : ℝ) + 1) * (((2 : ℝ) ^ a) ^ 2 + (2 : ℝ) ^ a + 1) *
              (((3 : ℝ) ^ b) ^ 2 + (3 : ℝ) ^ b + 1)
          = ((M : ℝ) + 1) *
              ((((2 : ℝ) ^ a) ^ 2 + (2 : ℝ) ^ a + 1) * (((3 : ℝ) ^ b) ^ 2 + (3 : ℝ) ^ b + 1)) := by
            ring
        _ ≤ ((M : ℝ) + 1) * ((1 + δ / 2) * ((4 : ℝ) ^ a * (9 : ℝ) ^ b)) :=
            mul_le_mul_of_nonneg_left (hmul.trans hmul2) (by positivity)
        _ = ((M : ℝ) + 1) * (1 + δ / 2) * ((4 : ℝ) ^ a * (9 : ℝ) ^ b) := by ring
        _ ≤ (N : ℝ) := h49_N
    exact_mod_cast hreal

/-- Erdős–Gál (1948) / Rédei–Rényi (1949): the limit `lim_{N → ∞} F(N) / √N` exists. -/
private theorem exists_limit_F_div_sqrt :
    ∃ x : ℝ, Filter.Tendsto (fun N : ℕ => (F N : ℝ) / √(N : ℝ)) Filter.atTop (𝓝 x) := by
  let u : ℕ → ℝ := fun N => (F N : ℝ) / √(N : ℝ)
  have hbdd_above : Filter.atTop.IsBoundedUnder (· ≤ ·) u := by
    refine ⟨5, Filter.eventually_atTop.mpr ⟨1, fun N hN => F_div_sqrt_le_five hN⟩⟩
  have hbdd_below : Filter.atTop.IsBoundedUnder (· ≥ ·) u := by
    refine ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N =>
      div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))⟩
  refine tendsto_of_no_upcrossings dense_univ (fun a _ b _ hab ⟨hfreq_lt, hfreq_gt⟩ => ?_)
    hbdd_above hbdd_below
  -- Since `u N ≥ 0` everywhere and `∃ᶠ M, u M < a`, we have `0 < a < b`.
  have ha_pos : 0 < a := by
    rcases (Filter.frequently_atTop.mp hfreq_lt) 1 with ⟨M, _, hM⟩
    have hnn : 0 ≤ u M := div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    linarith
  set gap : ℝ := b - a
  have hgap_pos : 0 < gap := sub_pos.mpr hab
  -- Choose `ε > 0` and `δ ∈ (0, 1)` small enough so the master bound is `< b`.
  set ε : ℝ := min (gap / (12 * a + 12)) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_le1 : ε ≤ 1 / 2 := min_le_right _ _
  have hε_a : a * ((1 + ε) * (1 + ε) - 1) ≤ gap / 3 := by
    have h1 : ε ≤ gap / (12 * a + 12) := min_le_left _ _
    have h2 : (1 + ε) * (1 + ε) - 1 = ε * (2 + ε) := by ring
    have h3 : 2 + ε ≤ 3 := by linarith
    have h4 : ε * (12 * a + 12) ≤ gap := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hε_gap : ε ≤ gap / 3 := by
    have h1 : ε ≤ gap / (12 * a + 12) := min_le_left _ _
    have h2 : ε * (12 * a + 12) ≤ gap := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  set δ : ℝ := min ((gap / 12) ^ 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h2sqrt_δ : 2 * √(2 * δ) ≤ gap / 3 := by
    have h1 : δ ≤ (gap / 12) ^ 2 := min_le_left _ _
    have h2 : √(2 * δ) ≤ gap / 6 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    linarith
  -- Choose `M₀ ≥ 1` with `1 / (M₀ + 1) ≤ δ`.
  set M₀ : ℕ := max 1 (Nat.ceil (1 / δ))
  -- Choose `A₀, B₀ ≥ 1` so `(p + 1) / √(p^2 + p + 1) ≤ 1 + ε` for `p = 2^a` (`a ≥ A₀`) and `p = 3^b` (`b ≥ B₀`).
  set A₀ : ℕ := max 1 (Nat.ceil (1 / ε) + 1)
  set B₀ : ℕ := max 1 (Nat.ceil (1 / ε) + 1)
  have hratio_le : ∀ p : ℕ, 1 / ε ≤ (p : ℝ) →
      ((p + 1 : ℕ) : ℝ) / √(((p ^ 2 + p + 1 : ℕ) : ℝ)) ≤ 1 + ε := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp
    have hq_ge : (p : ℝ) ≤ √(((p ^ 2 + p + 1 : ℕ) : ℝ)) := by
      rw [Real.le_sqrt (le_of_lt hp_pos) (by positivity)]
      push_cast; nlinarith
    have hq_pos : 0 < √(((p ^ 2 + p + 1 : ℕ) : ℝ)) := lt_of_lt_of_le hp_pos hq_ge
    rw [div_le_iff₀ hq_pos]
    have h1 : 1 ≤ (p : ℝ) * ε := (div_le_iff₀ hε_pos).mp hp
    push_cast at hq_ge ⊢
    nlinarith
  -- Pick `M ≥ M₀` with `u M < a`.
  obtain ⟨M, hM_ge, hM_lt⟩ := (Filter.frequently_atTop.mp hfreq_lt) M₀
  have hM_pos : 1 ≤ M := (le_max_left 1 _).trans hM_ge
  have hM_inv : 1 / ((M + 1 : ℕ) : ℝ) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 / δ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hM_ge)
    have h2 : 1 ≤ (M : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h1
    push_cast
    nlinarith
  -- Get `N₀` from `exists_double_singer_approx`.
  obtain ⟨N₀, hN₀⟩ := exists_double_singer_approx (M := M) (A₀ := A₀) (B₀ := B₀) hδ_pos hδ_lt1
  set N₁ : ℕ := max N₀ (max 1 (Nat.ceil ((3 / ε) ^ 2) + 1))
  -- Show `∀ N ≥ N₁, u N ≤ b`.
  have hev_le : ∀ᶠ N in Filter.atTop, u N ≤ b := by
    refine Filter.eventually_atTop.mpr ⟨N₁, fun N hN => ?_⟩
    have hN_ge_N₀ : N₀ ≤ N := (le_max_left _ _).trans hN
    have hN_ge1 : 1 ≤ N := (le_max_left 1 _).trans ((le_max_right _ _).trans hN)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsqrtN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have h3_div_sqrtN : 3 / √(N : ℝ) ≤ ε := by
      have h1 : (3 / ε) ^ 2 ≤ (N : ℝ) := by
        have hc := Nat.le_ceil ((3 / ε) ^ 2)
        have h2 : Nat.ceil ((3 / ε) ^ 2) ≤ N :=
          (Nat.le_succ _).trans ((le_max_right 1 _).trans ((le_max_right _ _).trans hN))
        exact hc.trans (by exact_mod_cast h2)
      have h2 : 3 / ε ≤ √(N : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        exact h1
      rw [div_le_iff₀ hsqrtN_pos]
      have := (div_le_iff₀ hε_pos).mp h2
      linarith
    obtain ⟨a₁, ha₁, b₁, hb₁, hlow, hhigh⟩ := hN₀ N hN_ge_N₀
    have ha₁_pos : 0 < a₁ := lt_of_lt_of_le (Nat.zero_lt_one) ((le_max_left 1 _).trans ha₁)
    have hb₁_pos : 0 < b₁ := lt_of_lt_of_le (Nat.zero_lt_one) ((le_max_left 1 _).trans hb₁)
    set p₁ := 2 ^ a₁
    set p₂ := 3 ^ b₁
    set q₁ := p₁ ^ 2 + p₁ + 1
    set q₂ := p₂ ^ 2 + p₂ + 1
    have hF_master : F N ≤ F M * (p₁ + 1) * (p₂ + 1) + 2 * Nat.sqrt (N - M * q₁ * q₂) + 3 :=
      F_le_double_singer ha₁_pos hb₁_pos hhigh
    have hMq_le : M * q₁ * q₂ ≤ N := le_trans (by nlinarith) hhigh
    have hF_real : (F N : ℝ) ≤ (F M : ℝ) * (p₁ + 1 : ℕ) * (p₂ + 1 : ℕ) +
        2 * √((N : ℝ) - (M : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) + 3 := by
      have h1 : (F N : ℝ) ≤ (F M : ℝ) * (p₁ + 1 : ℕ) * (p₂ + 1 : ℕ) +
          2 * (Nat.sqrt (N - M * q₁ * q₂) : ℝ) + 3 := by exact_mod_cast hF_master
      have h2 : (Nat.sqrt (N - M * q₁ * q₂) : ℝ) ≤ √((N : ℝ) - (M : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) := by
        have hsub : ((N - M * q₁ * q₂ : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by
          rw [Nat.cast_sub hMq_le]; push_cast; ring
        rw [← hsub, Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le (N - M * q₁ * q₂)
      linarith
    -- Term 1: `(F M * (p₁ + 1) * (p₂ + 1)) / √N ≤ a * (1 + ε) * (1 + ε)`.
    have hterm1 : (F M : ℝ) * (p₁ + 1 : ℕ) * (p₂ + 1 : ℕ) / √(N : ℝ) ≤ a * ((1 + ε) * (1 + ε)) := by
      have hsqrtM_pos : 0 < √(M : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsqrtq₁_pos : 0 < √(q₁ : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsqrtq₂_pos : 0 < √(q₂ : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hprod_sqrt : √(M : ℝ) * √(q₁ : ℝ) * √(q₂ : ℝ) ≤ √(N : ℝ) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hMq_le)
      have hp₁_big : 1 / ε ≤ (p₁ : ℝ) := by
        have h1 : 1 / ε ≤ (a₁ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right 1 _).trans ha₁))
        exact h1.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := a₁)))
      have hp₂_big : 1 / ε ≤ (p₂ : ℝ) := by
        have h1 : 1 / ε ≤ (b₁ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right 1 _).trans hb₁))
        have h23 : b₁ ≤ 3 ^ b₁ := (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by norm_num) b₁)
        exact h1.trans (by exact_mod_cast h23)
      have hr₁ : ((p₁ + 1 : ℕ) : ℝ) / √(q₁ : ℝ) ≤ 1 + ε := hratio_le p₁ hp₁_big
      have hr₂ : ((p₂ + 1 : ℕ) : ℝ) / √(q₂ : ℝ) ≤ 1 + ε := hratio_le p₂ hp₂_big
      have hsplit : (F M : ℝ) * (p₁ + 1 : ℕ) * (p₂ + 1 : ℕ) / (√(M : ℝ) * √(q₁ : ℝ) * √(q₂ : ℝ)) =
          ((F M : ℝ) / √(M : ℝ)) * (((p₁ + 1 : ℕ) : ℝ) / √(q₁ : ℝ)) * (((p₂ + 1 : ℕ) : ℝ) / √(q₂ : ℝ)) := by
        ring
      have hstep1 : (F M : ℝ) * (p₁ + 1 : ℕ) * (p₂ + 1 : ℕ) / √(N : ℝ) ≤
          (F M : ℝ) * (p₁ + 1 : ℕ) * (p₂ + 1 : ℕ) / (√(M : ℝ) * √(q₁ : ℝ) * √(q₂ : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_sqrt
      rw [hsplit] at hstep1
      have hstep2 : ((F M : ℝ) / √(M : ℝ)) * (((p₁ + 1 : ℕ) : ℝ) / √(q₁ : ℝ)) * (((p₂ + 1 : ℕ) : ℝ) / √(q₂ : ℝ)) ≤
          a * (1 + ε) * (1 + ε) := by
        have hFM_nn : 0 ≤ (F M : ℝ) / √(M : ℝ) := by positivity
        have h12 : ((F M : ℝ) / √(M : ℝ)) * (((p₁ + 1 : ℕ) : ℝ) / √(q₁ : ℝ)) ≤ a * (1 + ε) :=
          mul_le_mul (le_of_lt hM_lt) hr₁ (by positivity) (le_of_lt ha_pos)
        exact mul_le_mul h12 hr₂ (by positivity) (by positivity)
      linarith
    -- Term 2: `2 * √(N - M * q₁ * q₂) / √N ≤ 2 * √(2 * δ)`.
    have hterm2 : 2 * √((N : ℝ) - (M : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) / √(N : ℝ) ≤ 2 * √(2 * δ) := by
      have hsub_le : (N : ℝ) - (M : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) ≤ 2 * δ * (N : ℝ) := by
        -- From `hlow`: `(1 - δ) * N ≤ (M + 1) * q₁ * q₂`, and `M / (M + 1) = 1 - 1 / (M + 1) ≥ 1 - δ`.
        have hM1_pos' : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hlow' : (1 - δ) * (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by
          push_cast at hlow ⊢; linarith
        have hfrac : (1 - δ) * ((M + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
          have h1 : 1 ≤ δ * ((M + 1 : ℕ) : ℝ) := (div_le_iff₀ hM1_pos').mp hM_inv
          push_cast at h1 ⊢
          linarith
        have hprod_low : (1 - δ) * ((1 - δ) * (N : ℝ)) ≤ (M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by
          calc (1 - δ) * ((1 - δ) * (N : ℝ))
              ≤ (1 - δ) * (((M + 1 : ℕ) : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ))) :=
                mul_le_mul_of_nonneg_left hlow' (by linarith)
            _ = ((1 - δ) * ((M + 1 : ℕ) : ℝ)) * ((q₁ : ℝ) * (q₂ : ℝ)) := by ring
            _ ≤ (M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) :=
                mul_le_mul_of_nonneg_right hfrac (by positivity)
        have h1 : (1 - 2 * δ) * (N : ℝ) ≤ (1 - δ) * ((1 - δ) * (N : ℝ)) := by
          have : 0 ≤ δ ^ 2 * (N : ℝ) := by positivity
          linarith
        have h2 : (M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) = (M : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by ring
        linarith
      have hsqrt_le : √((N : ℝ) - (M : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ≤ √(2 * δ) * √(N : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hsub_le
      rw [div_le_iff₀ hsqrtN_pos]
      linarith
    -- Combine all three terms.
    have hdiv : u N ≤ (F M : ℝ) * (p₁ + 1 : ℕ) * (p₂ + 1 : ℕ) / √(N : ℝ) +
        2 * √((N : ℝ) - (M : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) / √(N : ℝ) + 3 / √(N : ℝ) := by
      dsimp only [u]
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hF_real (le_of_lt hsqrtN_pos)
    linarith
  -- Contradicts `∃ᶠ N, b < u N`.
  rcases (hfreq_gt.and_eventually hev_le).exists with ⟨N, hgt, hle⟩
  linarith

/-! ### Section 5: Leech (1956) cosine lower bound -/

/-- Trigonometric telescoping identity: `2 sin(t/2) ∑_{d=1}^N cos(t d) = sin(t(N+1/2)) - sin(t/2)`. -/
private lemma two_sin_mul_sum_cos (t : ℝ) (N : ℕ) :
    2 * Real.sin (t / 2) * ∑ d ∈ Finset.Icc 1 N, Real.cos (t * (d : ℝ)) =
      Real.sin (t * ((N : ℝ) + 1 / 2)) - Real.sin (t / 2) := by
  induction N with
  | zero => simp [div_eq_mul_inv]
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih]
    have htrig : 2 * Real.sin (t / 2) * Real.cos (t * ((N + 1 : ℕ) : ℝ)) =
        Real.sin (t * (((N + 1 : ℕ) : ℝ) + 1 / 2)) - Real.sin (t * ((N : ℝ) + 1 / 2)) := by
      have h1 : t * (((N + 1 : ℕ) : ℝ) + 1 / 2) = t * ((N + 1 : ℕ) : ℝ) + t / 2 := by ring
      have h2 : t * ((N : ℝ) + 1 / 2) = t * ((N + 1 : ℕ) : ℝ) - t / 2 := by push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    linarith

/-- For any `θ ≠ 0`, `(1 / N) ∑_{d=1}^N cos(θ d / N) → sin θ / θ` as `N → ∞`. -/
private lemma tendsto_avg_cos {θ : ℝ} (hθ : θ ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) * ∑ d ∈ Finset.Icc 1 N, Real.cos (θ * (d : ℝ) / (N : ℝ)))
      Filter.atTop (𝓝 (Real.sin θ / θ)) := by
  -- Step 1: `sin(θ / (2N)) / (θ / (2N)) → 1`.
  have hderiv : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hslope : Filter.Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    refine h1.congr fun u => ?_
    simp [div_eq_inv_mul]
  have hu_tendsto : Filter.Tendsto (fun N : ℕ => θ / (2 * (N : ℝ))) Filter.atTop (𝓝 0) := by
    have hinv : Filter.Tendsto (fun N : ℕ => (N : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul := hinv.const_mul (θ / 2)
    simp only [mul_zero] at hmul
    refine hmul.congr fun N => ?_
    ring
  have hu_ne : ∀ᶠ N : ℕ in Filter.atTop, θ / (2 * (N : ℝ)) ≠ 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero hθ (mul_ne_zero two_ne_zero hN0)
  have hu_within : Filter.Tendsto (fun N : ℕ => θ / (2 * (N : ℝ))) Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto hu_ne
  have hsinc : Filter.Tendsto
      (fun N : ℕ => Real.sin (θ / (2 * (N : ℝ))) / (θ / (2 * (N : ℝ)))) Filter.atTop (𝓝 1) :=
    hslope.comp hu_within
  have hsinc_inv : Filter.Tendsto
      (fun N : ℕ => (θ / (2 * (N : ℝ))) / Real.sin (θ / (2 * (N : ℝ)))) Filter.atTop (𝓝 1) := by
    have := hsinc.inv₀ one_ne_zero
    simp only [inv_one, inv_div] at this
    exact this
  -- Step 2: `(sin(θ + θ/(2N)) - sin(θ/(2N))) / θ → sin θ / θ`.
  have hnum : Filter.Tendsto
      (fun N : ℕ => (Real.sin (θ + θ / (2 * (N : ℝ))) - Real.sin (θ / (2 * (N : ℝ)))) / θ)
      Filter.atTop (𝓝 (Real.sin θ / θ)) := by
    have h1 : Filter.Tendsto (fun N : ℕ => Real.sin (θ + θ / (2 * (N : ℝ)))) Filter.atTop (𝓝 (Real.sin θ)) := by
      have harg : Filter.Tendsto (fun N : ℕ => θ + θ / (2 * (N : ℝ))) Filter.atTop (𝓝 θ) := by
        simpa [add_zero] using hu_tendsto.const_add θ
      exact (Real.continuous_sin.tendsto θ).comp harg
    have h2 : Filter.Tendsto (fun N : ℕ => Real.sin (θ / (2 * (N : ℝ)))) Filter.atTop (𝓝 0) := by
      have h2' : Filter.Tendsto (fun N : ℕ => Real.sin (θ / (2 * (N : ℝ)))) Filter.atTop (𝓝 (Real.sin 0)) :=
        (Real.continuous_sin.tendsto 0).comp hu_tendsto
      rwa [Real.sin_zero] at h2'
    have h3 := (h1.sub h2).div_const θ
    simpa [sub_zero] using h3
  have hprod : Filter.Tendsto
      (fun N : ℕ =>
        ((Real.sin (θ + θ / (2 * (N : ℝ))) - Real.sin (θ / (2 * (N : ℝ)))) / θ) *
          ((θ / (2 * (N : ℝ))) / Real.sin (θ / (2 * (N : ℝ)))))
      Filter.atTop (𝓝 (Real.sin θ / θ)) := by
    simpa [mul_one] using hnum.mul hsinc_inv
  -- Step 3: Eventually the two expressions agree via `two_sin_mul_sum_cos`.
  have hsin_ne : ∀ᶠ N : ℕ in Filter.atTop, Real.sin (θ / (2 * (N : ℝ))) ≠ 0 := by
    filter_upwards [hsinc.eventually (lt_mem_nhds zero_lt_one)] with N hpos h0
    simp [h0] at hpos
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hsin_ne] with N hN hsin0
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel := two_sin_mul_sum_cos (θ / (N : ℝ)) N
  have harg1 : θ / (N : ℝ) / 2 = θ / (2 * (N : ℝ)) := by ring
  have harg2 : θ / (N : ℝ) * ((N : ℝ) + 1 / 2) = θ + θ / (2 * (N : ℝ)) := by field_simp
  have hsum_eq : ∑ d ∈ Finset.Icc 1 N, Real.cos (θ / (N : ℝ) * (d : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, Real.cos (θ * (d : ℝ) / (N : ℝ)) := by
    refine Finset.sum_congr rfl fun d _ => by ring_nf
  rw [harg1, harg2, hsum_eq] at htel
  have hsum_solve : ∑ d ∈ Finset.Icc 1 N, Real.cos (θ * (d : ℝ) / (N : ℝ)) =
      (Real.sin (θ + θ / (2 * (N : ℝ))) - Real.sin (θ / (2 * (N : ℝ)))) /
        (2 * Real.sin (θ / (2 * (N : ℝ)))) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hsin0)]
    linarith
  rw [hsum_solve]
  field_simp [hθ, hN0, hsin0]

/-- Key finite Leech inequality: for any `N ≥ 1` and `θ : ℝ`,
`F(N)^2 / N ≥ 2 - (2 / N) ∑_{d=1}^N cos(θ d / N)`. -/
private lemma leech_finite_lower_bound {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    2 - (2 / (N : ℝ)) * ∑ d ∈ Finset.Icc 1 N, Real.cos (θ * (d : ℝ) / (N : ℝ)) ≤
      ((F N : ℝ) ^ 2) / (N : ℝ) := by
  classical
  obtain ⟨A, _, hA_perf, hA_card⟩ := exists_min_ruler N
  set t : ℝ := θ / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Expand `0 ≤ (∑ cos)^2 + (∑ sin)^2 = ∑_{(a,b) ∈ A×A} cos(t(a - b))`.
  have hnonneg : 0 ≤ ∑ p ∈ A ×ˢ A, Real.cos (t * ((p.1 : ℝ) - (p.2 : ℝ))) := by
    have hsq : 0 ≤ (∑ a ∈ A, Real.cos (t * (a : ℝ))) ^ 2 + (∑ a ∈ A, Real.sin (t * (a : ℝ))) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hexp : (∑ a ∈ A, Real.cos (t * (a : ℝ))) ^ 2 + (∑ a ∈ A, Real.sin (t * (a : ℝ))) ^ 2 =
        ∑ p ∈ A ×ˢ A, Real.cos (t * ((p.1 : ℝ) - (p.2 : ℝ))) := by
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product',
        ← Finset.sum_product', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_sub, Real.cos_sub]
    linarith
  -- Choose canonical witnesses `(f d, g d) ∈ A × A` with `g d - f d = d` for each `d ∈ [1, N]`.
  have hwit : ∀ d ∈ Finset.Icc 1 N, ∃ p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 - p.1 = d ∧ p.1 < p.2 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
    obtain ⟨a₀, ha₀, a₁, ha₁, hdiff⟩ := hA_perf d (Finset.mem_range.mpr (Nat.lt_succ_of_le hdN))
    exact ⟨(a₀, a₁), ha₀, ha₁, hdiff.symm, by omega⟩
  choose wit hwit_spec using hwit
  let P₁ : Finset (ℕ × ℕ) := (Finset.Icc 1 N).attach.image (fun d => ((wit d.1 d.2).2, (wit d.1 d.2).1))
  let P₂ : Finset (ℕ × ℕ) := (Finset.Icc 1 N).attach.image (fun d => ((wit d.1 d.2).1, (wit d.1 d.2).2))
  have hP₁_sub : P₁ ⊆ A ×ˢ A := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨d, _, rfl⟩
    have hs := hwit_spec d.1 d.2
    exact Finset.mem_product.mpr ⟨hs.2.1, hs.1⟩
  have hP₂_sub : P₂ ⊆ A ×ˢ A := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨d, _, rfl⟩
    have hs := hwit_spec d.1 d.2
    exact Finset.mem_product.mpr ⟨hs.1, hs.2.1⟩
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨d₂, _, hEq⟩
    have hs₁ := hwit_spec d₁.1 d₁.2
    have hs₂ := hwit_spec d₂.1 d₂.2
    have h1 : (wit d₂.1 d₂.2).1 = (wit d₁.1 d₁.2).2 := congrArg Prod.fst hEq
    have h2 : (wit d₂.1 d₂.2).2 = (wit d₁.1 d₁.2).1 := congrArg Prod.snd hEq
    omega
  have hinj₁ : ∀ d₁ d₂ : {x // x ∈ Finset.Icc 1 N},
      ((wit d₁.1 d₁.2).2, (wit d₁.1 d₁.2).1) = ((wit d₂.1 d₂.2).2, (wit d₂.1 d₂.2).1) → d₁ = d₂ := by
    intro d₁ d₂ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    have hs₁ := hwit_spec d₁.1 d₁.2
    have hs₂ := hwit_spec d₂.1 d₂.2
    exact Subtype.ext (by omega)
  have hinj₂ : ∀ d₁ d₂ : {x // x ∈ Finset.Icc 1 N},
      ((wit d₁.1 d₁.2).1, (wit d₁.1 d₁.2).2) = ((wit d₂.1 d₂.2).1, (wit d₂.1 d₂.2).2) → d₁ = d₂ := by
    intro d₁ d₂ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    have hs₁ := hwit_spec d₁.1 d₁.2
    have hs₂ := hwit_spec d₂.1 d₂.2
    exact Subtype.ext (by omega)
  have hP₁_card : P₁.card = N := by
    rw [Finset.card_image_of_injective _ hinj₁, Finset.card_attach, Nat.card_Icc]; omega
  have hP₂_card : P₂.card = N := by
    rw [Finset.card_image_of_injective _ hinj₂, Finset.card_attach, Nat.card_Icc]; omega
  have hP_sub : P₁ ∪ P₂ ⊆ A ×ˢ A := Finset.union_subset hP₁_sub hP₂_sub
  have hP_card : (P₁ ∪ P₂).card = 2 * N := by
    rw [Finset.card_union_of_disjoint hdisj, hP₁_card, hP₂_card]; omega
  have h2N_le : 2 * N ≤ A.card ^ 2 := by
    calc 2 * N = (P₁ ∪ P₂).card := hP_card.symm
      _ ≤ (A ×ˢ A).card := Finset.card_le_card hP_sub
      _ = A.card ^ 2 := by rw [Finset.card_product, sq]
  -- Evaluate the cosine sum on `P₁` and `P₂`.
  have hsum_P₁ : ∑ p ∈ P₁, Real.cos (t * ((p.1 : ℝ) - (p.2 : ℝ))) =
      ∑ d ∈ Finset.Icc 1 N, Real.cos (θ * (d : ℝ) / (N : ℝ)) := by
    rw [Finset.sum_image (fun d₁ _ d₂ _ h => hinj₁ d₁ d₂ h)]
    rw [← Finset.sum_attach (Finset.Icc 1 N)]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hs := hwit_spec d.1 d.2
    have hsubR : ((wit d.1 d.2).2 : ℝ) - ((wit d.1 d.2).1 : ℝ) = (d.1 : ℝ) := by
      have : ((wit d.1 d.2).2 - (wit d.1 d.2).1 : ℕ) = d.1 := hs.2.2.1
      rw [← Nat.cast_sub (le_of_lt hs.2.2.2), this]
    rw [hsubR]
    congr 1; simp only [t]; ring
  have hsum_P₂ : ∑ p ∈ P₂, Real.cos (t * ((p.1 : ℝ) - (p.2 : ℝ))) =
      ∑ d ∈ Finset.Icc 1 N, Real.cos (θ * (d : ℝ) / (N : ℝ)) := by
    rw [Finset.sum_image (fun d₁ _ d₂ _ h => hinj₂ d₁ d₂ h)]
    rw [← Finset.sum_attach (Finset.Icc 1 N)]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hs := hwit_spec d.1 d.2
    have hsubR : ((wit d.1 d.2).1 : ℝ) - ((wit d.1 d.2).2 : ℝ) = -(d.1 : ℝ) := by
      have : ((wit d.1 d.2).2 - (wit d.1 d.2).1 : ℕ) = d.1 := hs.2.2.1
      have h1 : ((wit d.1 d.2).2 : ℝ) - ((wit d.1 d.2).1 : ℝ) = (d.1 : ℝ) := by
        rw [← Nat.cast_sub (le_of_lt hs.2.2.2), this]
      linarith
    rw [hsubR, mul_neg, Real.cos_neg]
    congr 1; simp only [t]; ring
  -- Bound the complement sum by `((A ×ˢ A) \ (P₁ ∪ P₂)).card = A.card^2 - 2N`.
  have hsplit : ∑ p ∈ A ×ˢ A, Real.cos (t * ((p.1 : ℝ) - (p.2 : ℝ))) =
      ∑ p ∈ P₁ ∪ P₂, Real.cos (t * ((p.1 : ℝ) - (p.2 : ℝ))) +
      ∑ p ∈ (A ×ˢ A) \ (P₁ ∪ P₂), Real.cos (t * ((p.1 : ℝ) - (p.2 : ℝ))) :=
    (Finset.sum_sdiff hP_sub).symm.trans (add_comm _ _)
  have hsdiff_le : ∑ p ∈ (A ×ˢ A) \ (P₁ ∪ P₂), Real.cos (t * ((p.1 : ℝ) - (p.2 : ℝ))) ≤
      (A.card : ℝ) ^ 2 - 2 * (N : ℝ) := by
    calc ∑ p ∈ (A ×ˢ A) \ (P₁ ∪ P₂), Real.cos (t * ((p.1 : ℝ) - (p.2 : ℝ)))
        ≤ ∑ _p ∈ (A ×ˢ A) \ (P₁ ∪ P₂), (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => Real.cos_le_one _
      _ = (((A ×ˢ A) \ (P₁ ∪ P₂)).card : ℝ) := by simp
      _ = (A.card : ℝ) ^ 2 - 2 * (N : ℝ) := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hP_sub, Finset.card_product, ← sq, hP_card,
            Nat.cast_sub h2N_le]
          push_cast; ring
  have hsum_P : ∑ p ∈ P₁ ∪ P₂, Real.cos (t * ((p.1 : ℝ) - (p.2 : ℝ))) =
      2 * ∑ d ∈ Finset.Icc 1 N, Real.cos (θ * (d : ℝ) / (N : ℝ)) := by
    rw [Finset.sum_union hdisj, hsum_P₁, hsum_P₂]; ring
  have hineq : 0 ≤ 2 * ∑ d ∈ Finset.Icc 1 N, Real.cos (θ * (d : ℝ) / (N : ℝ)) +
      ((F N : ℝ) ^ 2 - 2 * (N : ℝ)) := by
    rw [← hA_card]
    linarith [hnonneg, hsplit, hsum_P, hsdiff_le]
  rw [le_div_iff₀ hN_pos]
  have hmul_div : (2 / (N : ℝ)) * (∑ d ∈ Finset.Icc 1 N, Real.cos (θ * (d : ℝ) / (N : ℝ))) * (N : ℝ) =
      2 * ∑ d ∈ Finset.Icc 1 N, Real.cos (θ * (d : ℝ) / (N : ℝ)) := by
    field_simp [ne_of_gt hN_pos]
  nlinarith [hineq, hmul_div]

/-- Leech (1956): if `F(N) / √N → x`, then `lower_bound ≤ x`. -/
private theorem lower_bound_le_limit {x : ℝ}
    (hx : Filter.Tendsto (fun N : ℕ => (F N : ℝ) / √(N : ℝ)) Filter.atTop (𝓝 x)) :
    lower_bound ≤ x := by
  have hx_nonneg : 0 ≤ x :=
    ge_of_tendsto' hx fun N => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hx_sq : Filter.Tendsto (fun N : ℕ => ((F N : ℝ) ^ 2) / (N : ℝ)) Filter.atTop (𝓝 (x ^ 2)) := by
    have hsq := hx.pow 2
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hbound : ∀ θ : ℝ, θ ≠ 0 → 2 * (1 - Real.sin θ / θ) ≤ x ^ 2 := by
    intro θ hθ
    have hlhs : Filter.Tendsto
        (fun N : ℕ => 2 - (2 / (N : ℝ)) * ∑ d ∈ Finset.Icc 1 N, Real.cos (θ * (d : ℝ) / (N : ℝ)))
        Filter.atTop (𝓝 (2 * (1 - Real.sin θ / θ))) := by
      have h1 := (tendsto_avg_cos hθ).const_mul 2
      have h2 := h1.const_sub 2
      have hlim : 2 - 2 * (Real.sin θ / θ) = 2 * (1 - Real.sin θ / θ) := by ring
      rw [hlim] at h2
      refine h2.congr fun N => by ring
    exact le_of_tendsto_of_tendsto hlhs hx_sq
      (Filter.eventually_atTop.mpr ⟨1, fun N hN => leech_finite_lower_bound hN θ⟩)
  have hS_nonempty : {y : ℝ | ∃ θ : ℝ, θ ≠ 0 ∧ 2 * (1 - Real.sin θ / θ) = y}.Nonempty :=
    ⟨2 * (1 - Real.sin 1 / 1), 1, one_ne_zero, rfl⟩
  have hsSup_le : sSup {2 * (1 - Real.sin θ / θ) | θ ≠ 0} ≤ x ^ 2 := by
    refine csSup_le hS_nonempty ?_
    rintro y ⟨θ, hθ, rfl⟩
    exact hbound θ hθ
  calc lower_bound = √(sSup {2 * (1 - Real.sin θ / θ) | θ ≠ 0}) := rfl
    _ ≤ √(x ^ 2) := Real.sqrt_le_sqrt hsSup_le
    _ = x := Real.sqrt_sq hx_nonneg

/-! ### Section 6: Wichmann (1963) explicit rulers (`x ≤ √3`) -/

private def wichmannLen (k : ℕ) : ℕ := 48 * k ^ 2 + 28 * k + 3

private def wichmannA (k : ℕ) : Finset ℕ :=
  (Finset.range (2 * k + 1)).image (fun i => i)

private def wichmannB (k : ℕ) : Finset ℕ :=
  (Finset.range (2 * k + 1)).image (fun j => (j + 1) * (4 * k + 1))

private def wichmannC (k : ℕ) : Finset ℕ :=
  (Finset.range (4 * k + 1)).image (fun m => (2 * k + 1) * (4 * k + 1) + m * (8 * k + 3))

private def wichmannD (k : ℕ) : Finset ℕ :=
  (Finset.range (2 * k + 2)).image
    (fun u => (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) + u * (4 * k + 2))

private def wichmannE (k : ℕ) : Finset ℕ :=
  (Finset.range (2 * k + 1)).image
    (fun t => (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) + (2 * k + 1) * (4 * k + 2) + t)

private def wichmannRuler (k : ℕ) : Finset ℕ :=
  wichmannA k ∪ wichmannB k ∪ wichmannC k ∪ wichmannD k ∪ wichmannE k

private lemma wichmann_card_le (k : ℕ) : (wichmannRuler k).card ≤ 12 * k + 6 := by
  have hA : (wichmannA k).card ≤ 2 * k + 1 := Finset.card_image_le.trans (by simp)
  have hB : (wichmannB k).card ≤ 2 * k + 1 := Finset.card_image_le.trans (by simp)
  have hC : (wichmannC k).card ≤ 4 * k + 1 := Finset.card_image_le.trans (by simp)
  have hD : (wichmannD k).card ≤ 2 * k + 2 := Finset.card_image_le.trans (by simp)
  have hE : (wichmannE k).card ≤ 2 * k + 1 := Finset.card_image_le.trans (by simp)
  have h1 := Finset.card_union_le (wichmannA k ∪ wichmannB k ∪ wichmannC k ∪ wichmannD k) (wichmannE k)
  have h2 := Finset.card_union_le (wichmannA k ∪ wichmannB k ∪ wichmannC k) (wichmannD k)
  have h3 := Finset.card_union_le (wichmannA k ∪ wichmannB k) (wichmannC k)
  have h4 := Finset.card_union_le (wichmannA k) (wichmannB k)
  dsimp only [wichmannRuler]
  omega

private lemma mem_wichmannA {k i : ℕ} (hi : i ≤ 2 * k) : i ∈ wichmannRuler k := by
  have h : i ∈ wichmannA k := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  simp only [wichmannRuler, Finset.mem_union]; tauto

private lemma mem_wichmannB {k j : ℕ} (hj : j ≤ 2 * k) :
    (j + 1) * (4 * k + 1) ∈ wichmannRuler k := by
  have h : (j + 1) * (4 * k + 1) ∈ wichmannB k :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
  simp only [wichmannRuler, Finset.mem_union]; tauto

private lemma mem_wichmannC {k m : ℕ} (hm : m ≤ 4 * k) :
    (2 * k + 1) * (4 * k + 1) + m * (8 * k + 3) ∈ wichmannRuler k := by
  have h : (2 * k + 1) * (4 * k + 1) + m * (8 * k + 3) ∈ wichmannC k :=
    Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
  simp only [wichmannRuler, Finset.mem_union]; tauto

private lemma mem_wichmannD {k u : ℕ} (hu : u ≤ 2 * k + 1) :
    (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) + u * (4 * k + 2) ∈ wichmannRuler k := by
  have h : (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) + u * (4 * k + 2) ∈ wichmannD k :=
    Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr (by omega), rfl⟩
  simp only [wichmannRuler, Finset.mem_union]; tauto

private lemma mem_wichmannE {k t : ℕ} (ht : t ≤ 2 * k) :
    (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) + (2 * k + 1) * (4 * k + 2) + t ∈
      wichmannRuler k := by
  have h : (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) + (2 * k + 1) * (4 * k + 2) + t ∈
      wichmannE k :=
    Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
  simp only [wichmannRuler, Finset.mem_union]; tauto

private lemma wichmann_le_len {k : ℕ} : ∀ x ∈ wichmannRuler k, x ≤ wichmannLen k := by
  intro x hx
  simp only [wichmannRuler, Finset.mem_union, wichmannA, wichmannB, wichmannC, wichmannD,
    wichmannE, Finset.mem_image, Finset.mem_range] at hx
  dsimp only [wichmannLen]
  rcases hx with ((((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨m, hm, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨t, ht, rfl⟩) <;>
    nlinarith

private lemma wichmann_ED {k u t : ℕ} (hu : u ≤ 2 * k + 1) (ht : t ≤ 2 * k) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k, u * (4 * k + 2) + t = a₁ - a₀ := by
  refine ⟨_, mem_wichmannD (by omega : 2 * k + 1 - u ≤ 2 * k + 1), _, mem_wichmannE ht, ?_⟩
  have h1 : (2 * k + 1 - u) * (4 * k + 2) ≤ (2 * k + 1) * (4 * k + 2) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hsub : (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) + (2 * k + 1 - u) * (4 * k + 2) ≤
      (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) + (2 * k + 1) * (4 * k + 2) + t := by omega
  zify [hsub, hu]; ring

private lemma wichmann_BA {k j i : ℕ} (hj : j ≤ 2 * k) (hi : i ≤ 2 * k) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k, (j + 1) * (4 * k + 1) - i = a₁ - a₀ :=
  ⟨i, mem_wichmannA hi, (j + 1) * (4 * k + 1), mem_wichmannB hj, rfl⟩

private lemma wichmann_DC {k m u : ℕ} (hm : m ≤ 4 * k) (hu : u ≤ 2 * k + 1) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k, m * (8 * k + 3) + u * (4 * k + 2) = a₁ - a₀ := by
  refine ⟨_, mem_wichmannC (by omega : 4 * k - m ≤ 4 * k), _, mem_wichmannD hu, ?_⟩
  have h1 : (4 * k - m) * (8 * k + 3) ≤ 4 * k * (8 * k + 3) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hsub : (2 * k + 1) * (4 * k + 1) + (4 * k - m) * (8 * k + 3) ≤
      (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) + u * (4 * k + 2) := by omega
  zify [hsub, hm]; ring

private lemma wichmann_CB {k m j : ℕ} (hm : m ≤ 4 * k) (hj : j ≤ 2 * k) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k, m * (8 * k + 3) + j * (4 * k + 1) = a₁ - a₀ := by
  refine ⟨_, mem_wichmannB (by omega : 2 * k - j ≤ 2 * k), _, mem_wichmannC hm, ?_⟩
  have h1 : (2 * k - j + 1) * (4 * k + 1) ≤ (2 * k + 1) * (4 * k + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hsub : (2 * k - j + 1) * (4 * k + 1) ≤ (2 * k + 1) * (4 * k + 1) + m * (8 * k + 3) := by omega
  zify [hsub, hj]; ring

private lemma wichmann_CA {k m i : ℕ} (hm : m ≤ 4 * k) (hi : i ≤ 2 * k) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k,
      (2 * k + 1) * (4 * k + 1) + m * (8 * k + 3) - i = a₁ - a₀ :=
  ⟨i, mem_wichmannA hi, _, mem_wichmannC hm, rfl⟩

private lemma wichmann_EC {k m t : ℕ} (hm : m ≤ 4 * k) (ht : t ≤ 2 * k) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k,
      (2 * k + 1) * (4 * k + 2) + m * (8 * k + 3) + t = a₁ - a₀ := by
  refine ⟨_, mem_wichmannC (by omega : 4 * k - m ≤ 4 * k), _, mem_wichmannE ht, ?_⟩
  have h1 : (4 * k - m) * (8 * k + 3) ≤ 4 * k * (8 * k + 3) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hsub : (2 * k + 1) * (4 * k + 1) + (4 * k - m) * (8 * k + 3) ≤
      (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) + (2 * k + 1) * (4 * k + 2) + t := by omega
  zify [hsub, hm]; ring

private lemma wichmann_DB {k u j : ℕ} (hu : u ≤ 2 * k + 1) (hj : j ≤ 2 * k) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k,
      4 * k * (8 * k + 3) + u * (4 * k + 2) + j * (4 * k + 1) = a₁ - a₀ := by
  refine ⟨_, mem_wichmannB (by omega : 2 * k - j ≤ 2 * k), _, mem_wichmannD hu, ?_⟩
  have h1 : (2 * k - j + 1) * (4 * k + 1) ≤ (2 * k + 1) * (4 * k + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hsub : (2 * k - j + 1) * (4 * k + 1) ≤
      (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) + u * (4 * k + 2) := by omega
  zify [hsub, hj]; ring

private lemma wichmann_EA {k w : ℕ} (hw : w ≤ 2 * k) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k,
      48 * k ^ 2 + 28 * k + 3 - w = a₁ - a₀ := by
  refine ⟨0, mem_wichmannA (Nat.zero_le _), _, mem_wichmannE (by omega : 2 * k - w ≤ 2 * k), ?_⟩
  rw [Nat.sub_zero]
  zify [show w ≤ 48 * k ^ 2 + 28 * k + 3 by nlinarith, hw]; ring

private lemma wichmann_DA {k u i : ℕ} (hu : u ≤ 2 * k + 1) (hi : i ≤ 2 * k) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k,
      48 * k ^ 2 + 28 * k + 3 - (2 * k + u * (4 * k + 2) + i) = a₁ - a₀ := by
  refine ⟨i, mem_wichmannA hi, _, mem_wichmannD (by omega : 2 * k + 1 - u ≤ 2 * k + 1), ?_⟩
  have h1 : i ≤ (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) +
      (2 * k + 1 - u) * (4 * k + 2) := by nlinarith
  have h2 : 2 * k + u * (4 * k + 2) + i ≤ 48 * k ^ 2 + 28 * k + 3 := by nlinarith
  zify [h1, h2, hu]; ring

private lemma wichmann_EB {k j s : ℕ} (hj : j ≤ 2 * k) (hs : s ≤ 2 * k) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k,
      48 * k ^ 2 + 28 * k + 3 - (2 * k + (j + 1) * (4 * k + 1) - s) = a₁ - a₀ := by
  refine ⟨(j + 1) * (4 * k + 1), mem_wichmannB hj, _, mem_wichmannE hs, ?_⟩
  have h1 : (j + 1) * (4 * k + 1) ≤ (2 * k + 1) * (4 * k + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hsub1 : (j + 1) * (4 * k + 1) ≤
      (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) + (2 * k + 1) * (4 * k + 2) + s := by omega
  have hsub2 : 2 * k + (j + 1) * (4 * k + 1) - s ≤ 48 * k ^ 2 + 28 * k + 3 :=
    (Nat.sub_le _ s).trans (by nlinarith)
  zify [hsub1, hsub2, show s ≤ 2 * k + (j + 1) * (4 * k + 1) by omega]; ring

private lemma wichmann_DB_top {k u j : ℕ} (hu : u ≤ 2 * k + 1) (hj : j ≤ 2 * k) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k,
      48 * k ^ 2 + 28 * k + 3 - (2 * k + u * (4 * k + 2) + (j + 1) * (4 * k + 1)) = a₁ - a₀ := by
  refine ⟨(j + 1) * (4 * k + 1), mem_wichmannB hj, _,
    mem_wichmannD (by omega : 2 * k + 1 - u ≤ 2 * k + 1), ?_⟩
  have h1 : (j + 1) * (4 * k + 1) ≤ (2 * k + 1) * (4 * k + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hsub1 : (j + 1) * (4 * k + 1) ≤
      (2 * k + 1) * (4 * k + 1) + 4 * k * (8 * k + 3) + (2 * k + 1 - u) * (4 * k + 2) := by omega
  have hsub2 : 2 * k + u * (4 * k + 2) + (j + 1) * (4 * k + 1) ≤ 48 * k ^ 2 + 28 * k + 3 := by
    nlinarith
  zify [hsub1, hsub2, hu]; ring

private lemma wichmann_perfect_low {k d : ℕ} (hk : 1 ≤ k) (hlow : d < k * (8 * k + 3)) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k, d = a₁ - a₀ := by
  have hH₂_pos : 0 < 4 * k + 2 := by omega
  set u := d / (4 * k + 2)
  set t := d % (4 * k + 2)
  have ht_lt : t < 4 * k + 2 := Nat.mod_lt d hH₂_pos
  have hd_eq : d = u * (4 * k + 2) + t := by
    rw [mul_comm]; exact (Nat.div_add_mod d (4 * k + 2)).symm
  have hu_lt : u < 2 * k := by
    rw [Nat.div_lt_iff_lt_mul hH₂_pos]
    nlinarith
  by_cases ht_le : t ≤ 2 * k
  · rw [hd_eq]; exact wichmann_ED (by omega) ht_le
  · have ht_gt : 2 * k < t := by omega
    by_cases hut : u + t ≤ 4 * k + 1
    · have h : d = (u + 1) * (4 * k + 1) - (4 * k + 1 - u - t) := by
        rw [hd_eq]
        have hle : 4 * k + 1 - u - t ≤ (u + 1) * (4 * k + 1) :=
          (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (by nlinarith))
        zify [hle, show t ≤ 4 * k + 1 - u by omega, show u ≤ 4 * k + 1 by omega]
        ring
      have hi : 4 * k + 1 - u - t ≤ 2 * k :=
        (Nat.sub_le_sub_right (Nat.sub_le _ _) t).trans (Nat.sub_le_of_le_add (by linarith [ht_gt]))
      rw [h]; exact wichmann_BA (by omega) hi
    · set v := 4 * k + 2 - t
      have hvZ : (v : ℤ) = 4 * (k : ℤ) + 2 - (t : ℤ) := by
        dsimp only [v]; zify [show t ≤ 4 * k + 2 by omega]
      by_cases h2v : 2 * v ≤ u + 1
      · have h : d = v * (8 * k + 3) + (u + 1 - 2 * v) * (4 * k + 2) := by
          rw [hd_eq]; zify [h2v]; rw [hvZ]; ring
        rw [h]; exact wichmann_DC (by omega) (by omega)
      · have h : d = (u + 1 - v) * (8 * k + 3) + (2 * v - u - 1) * (4 * k + 1) := by
          rw [hd_eq]
          zify [show v ≤ u + 1 by omega, show 1 ≤ 2 * v - u by omega, show u ≤ 2 * v by omega]
          rw [hvZ]; ring
        rw [h]; exact wichmann_CB (by omega) (by omega)

private lemma wichmann_perfect_mid {k d : ℕ} (hk : 1 ≤ k)
    (hge : k * (8 * k + 3) ≤ d) (hmid : d < (5 * k + 1) * (8 * k + 3) - k) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k, d = a₁ - a₀ := by
  have hQ_pos : 0 < 8 * k + 3 := by omega
  set q := d / (8 * k + 3)
  set rem := d % (8 * k + 3)
  have hrem_lt : rem < 8 * k + 3 := Nat.mod_lt d hQ_pos
  have hd_eq : d = q * (8 * k + 3) + rem := by
    rw [mul_comm]; exact (Nat.div_add_mod d (8 * k + 3)).symm
  have hq_ge : k ≤ q := (Nat.le_div_iff_mul_le hQ_pos).mpr hge
  have hq_le : q ≤ 5 * k := by
    have hlt : q < 5 * k + 1 := (Nat.div_lt_iff_lt_mul hQ_pos).mpr (by omega)
    omega
  by_cases hr1 : rem ≤ k
  · by_cases hq1 : q ≤ 4 * k + rem
    · have h : d = (q - rem) * (8 * k + 3) + (2 * rem) * (4 * k + 2) := by
        rw [hd_eq]; zify [show rem ≤ q by omega]; ring
      rw [h]; exact wichmann_DC (by omega) (by omega)
    · set p := q - 4 * k
      have hpZ : (p : ℤ) = (q : ℤ) - 4 * (k : ℤ) := by
        dsimp only [p]; zify [show 4 * k ≤ q by omega]
      have h : d = 4 * k * (8 * k + 3) + (p + rem) * (4 * k + 2) + (p - rem) * (4 * k + 1) := by
        rw [hd_eq]; zify [show rem ≤ p by omega]; rw [hpZ]; ring
      rw [h]; exact wichmann_DB (by omega) (by omega)
  · by_cases hr2 : rem ≤ 3 * k + 1
    · have h : d = (2 * k + 1) * (4 * k + 1) + (q - k) * (8 * k + 3) - (3 * k + 1 - rem) := by
        rw [hd_eq]
        have hle : 3 * k + 1 - rem ≤ (2 * k + 1) * (4 * k + 1) + (q - k) * (8 * k + 3) :=
          (Nat.sub_le _ _).trans (by nlinarith)
        zify [hle, hr2, hq_ge]; ring
      rw [h]; exact wichmann_CA (by omega) (by omega)
    · by_cases hr3 : rem ≤ 4 * k + 1
      · set a := 4 * k + 1 - rem
        have haZ : (a : ℤ) = 4 * (k : ℤ) + 1 - (rem : ℤ) := by
          dsimp only [a]; zify [hr3]
        by_cases hq3 : q ≤ 4 * k + a
        · have h : d = (q - a) * (8 * k + 3) + (2 * a + 1) * (4 * k + 1) := by
            rw [hd_eq]; zify [show a ≤ q by omega]; rw [haZ]; ring
          rw [h]; exact wichmann_CB (by omega) (by omega)
        · set p := q - 4 * k
          have hpZ : (p : ℤ) = (q : ℤ) - 4 * (k : ℤ) := by
            dsimp only [p]; zify [show 4 * k ≤ q by omega]
          have h : d = 4 * k * (8 * k + 3) + (p - a) * (4 * k + 2) +
              (p + a + 1) * (4 * k + 1) := by
            rw [hd_eq]; zify [show a ≤ p by omega]; rw [hpZ, haZ]; ring
          rw [h]; exact wichmann_DB (by omega) (by omega)
      · by_cases hr4 : rem ≤ 5 * k + 2
        · set b := rem - (4 * k + 2)
          have hbZ : (b : ℤ) = (rem : ℤ) - (4 * (k : ℤ) + 2) := by
            dsimp only [b]; zify [show 4 * k + 2 ≤ rem by omega]
          by_cases hq4 : q ≤ 4 * k + b
          · have h : d = (q - b) * (8 * k + 3) + (2 * b + 1) * (4 * k + 2) := by
              rw [hd_eq]; zify [show b ≤ q by omega]; rw [hbZ]; ring
            rw [h]; exact wichmann_DC (by omega) (by omega)
          · set p := q - 4 * k
            have hpZ : (p : ℤ) = (q : ℤ) - 4 * (k : ℤ) := by
              dsimp only [p]; zify [show 4 * k ≤ q by omega]
            have h : d = 4 * k * (8 * k + 3) + (p + b + 1) * (4 * k + 2) +
                (p - b) * (4 * k + 1) := by
              rw [hd_eq]; zify [show b ≤ p by omega]; rw [hpZ, hbZ]; ring
            rw [h]; exact wichmann_DB (by omega) (by omega)
        · by_cases hr5 : rem ≤ 7 * k + 2
          · have h : d = (2 * k + 1) * (4 * k + 2) + (q - k) * (8 * k + 3) +
                (rem - (5 * k + 2)) := by
              rw [hd_eq]; zify [hq_ge, show 5 * k + 2 ≤ rem by omega]; ring
            rw [h]; exact wichmann_EC (by omega) (by omega)
          · set a := 8 * k + 3 - rem
            have haZ : (a : ℤ) = 8 * (k : ℤ) + 3 - (rem : ℤ) := by
              dsimp only [a]; zify [show rem ≤ 8 * k + 3 by omega]
            by_cases hq6 : q ≤ 4 * k + a - 1
            · have h : d = (q + 1 - a) * (8 * k + 3) + (2 * a) * (4 * k + 1) := by
                rw [hd_eq]; zify [show a ≤ q + 1 by omega]; rw [haZ]; ring
              rw [h]; exact wichmann_CB (by omega) (by omega)
            · have hq_strict : q ≤ 5 * k - 1 := by
                by_contra hge5
                have hq5 : q = 5 * k := by omega
                have hle5 : (5 * k + 1) * (8 * k + 3) - k ≤ d := by
                  rw [hd_eq, hq5]
                  have hsub : k ≤ (5 * k + 1) * (8 * k + 3) := by nlinarith
                  zify [hsub]
                  have hexp : (5 * (k : ℤ) + 1) * (8 * (k : ℤ) + 3) - (k : ℤ) =
                      5 * (k : ℤ) * (8 * (k : ℤ) + 3) + (7 * (k : ℤ) + 3) := by ring
                  linarith [show 7 * (k : ℤ) + 3 ≤ (rem : ℤ) by omega]
                omega
              set p := q - 4 * k
              have hpZ : (p : ℤ) = (q : ℤ) - 4 * (k : ℤ) := by
                dsimp only [p]; zify [show 4 * k ≤ q by omega]
              have h : d = 4 * k * (8 * k + 3) + (p + 1 - a) * (4 * k + 2) +
                  (p + 1 + a) * (4 * k + 1) := by
                rw [hd_eq]; zify [show a ≤ p + 1 by omega]; rw [hpZ, haZ]; ring
              rw [h]; exact wichmann_DB (by omega) (by omega)

private lemma wichmann_perfect_high {k d : ℕ} (hk : 1 ≤ k)
    (hge : (5 * k + 1) * (8 * k + 3) - k ≤ d) (hd_le : d ≤ 48 * k ^ 2 + 28 * k + 3) :
    ∃ a₀ ∈ wichmannRuler k, ∃ a₁ ∈ wichmannRuler k, d = a₁ - a₀ := by
  have hH₂_pos : 0 < 4 * k + 2 := by omega
  set w := 48 * k ^ 2 + 28 * k + 3 - d
  have hd_w : d = 48 * k ^ 2 + 28 * k + 3 - w := by omega
  have hw_le : w ≤ 8 * k ^ 2 + 6 * k := by
    have h2 : (5 * k + 1) * (8 * k + 3) - k = 40 * k ^ 2 + 22 * k + 3 := by
      zify [show k ≤ (5 * k + 1) * (8 * k + 3) by nlinarith]; ring
    omega
  by_cases hw_small : w ≤ 2 * k
  · rw [hd_w]; exact wichmann_EA hw_small
  · set w₁ := w - 2 * k
    set u₁ := w₁ / (4 * k + 2)
    set r₁ := w₁ % (4 * k + 2)
    have hr₁_lt : r₁ < 4 * k + 2 := Nat.mod_lt w₁ hH₂_pos
    have hw₁_eq : w₁ = u₁ * (4 * k + 2) + r₁ := by
      rw [mul_comm]; exact (Nat.div_add_mod w₁ (4 * k + 2)).symm
    have hw₁_le : w₁ ≤ 2 * k * (4 * k + 2) := by
      have hmul : 2 * k * (4 * k + 2) = 8 * k ^ 2 + 4 * k := by ring
      omega
    have hu₁_le : u₁ ≤ 2 * k := (Nat.div_le_iff_le_mul_add_pred hH₂_pos).mpr (by nlinarith)
    by_cases hr₁_le : r₁ ≤ 2 * k
    · have hw_eq : w = 2 * k + u₁ * (4 * k + 2) + r₁ := by
        rw [add_assoc, ← hw₁_eq]; omega
      rw [hd_w, hw_eq]; exact wichmann_DA (by omega) hr₁_le
    · have hr₁_gt : 2 * k < r₁ := by omega
      have hu₁_lt : u₁ < 2 * k := by
        by_contra hge2
        have hu₁_eq : u₁ = 2 * k := by omega
        rw [hu₁_eq] at hw₁_eq
        omega
      by_cases hur : u₁ + r₁ ≤ 4 * k + 1
      · have hw_eq : w = 2 * k + (u₁ + 1) * (4 * k + 1) - (4 * k + 1 - u₁ - r₁) := by
          have hw_sub : w = 2 * k + u₁ * (4 * k + 2) + r₁ := by
            rw [add_assoc, ← hw₁_eq]; omega
          rw [hw_sub]
          have hle : 4 * k + 1 - u₁ - r₁ ≤ 2 * k + (u₁ + 1) * (4 * k + 1) :=
            (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (by nlinarith))
          zify [hle, show r₁ ≤ 4 * k + 1 - u₁ by omega, show u₁ ≤ 4 * k + 1 by omega]
          ring
        have hs : 4 * k + 1 - u₁ - r₁ ≤ 2 * k :=
          (Nat.sub_le_sub_right (Nat.sub_le _ _) r₁).trans (Nat.sub_le_of_le_add (by linarith [hr₁_gt]))
        rw [hd_w, hw_eq]; exact wichmann_EB (by omega) hs
      · set v := 4 * k + 2 - r₁
        have hvZ : (v : ℤ) = 4 * (k : ℤ) + 2 - (r₁ : ℤ) := by
          dsimp only [v]; zify [show r₁ ≤ 4 * k + 2 by omega]
        have hw_eq : w = 2 * k + (u₁ + 1 - v) * (4 * k + 2) + (v - 1 + 1) * (4 * k + 1) := by
          have hw_sub : w = 2 * k + u₁ * (4 * k + 2) + r₁ := by
            rw [add_assoc, ← hw₁_eq]; omega
          rw [hw_sub]
          zify [show v ≤ u₁ + 1 by omega, show 1 ≤ v by omega]
          rw [hvZ]; ring
        rw [hd_w, hw_eq]; exact wichmann_DB_top (by omega) (by omega)

/-- Every `d ≤ 48 k^2 + 28 k + 3` is a difference of two marks of `wichmannRuler k` (for `k ≥ 1`). -/
private lemma wichmann_perfect {k : ℕ} (hk : 1 ≤ k) :
    PerfectRuler (wichmannLen k) (wichmannRuler k) := by
  intro d hd
  have hd_le : d ≤ 48 * k ^ 2 + 28 * k + 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  by_cases hlow : d < k * (8 * k + 3)
  · exact wichmann_perfect_low hk hlow
  · by_cases hmid : d < (5 * k + 1) * (8 * k + 3) - k
    · exact wichmann_perfect_mid hk (by omega) hmid
    · exact wichmann_perfect_high hk (by omega) hd_le

/-- Wichmann (1963): if `F(N) / √N → x`, then `x ≤ √3`. -/
private theorem limit_le_upper_bound {x : ℝ}
    (hx : Filter.Tendsto (fun N : ℕ => (F N : ℝ) / √(N : ℝ)) Filter.atTop (𝓝 x)) :
    x ≤ upper_bound := by
  have hlen_tendsto : Filter.Tendsto wichmannLen Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => ?_⟩
    dsimp only [wichmannLen]
    nlinarith
  have hsubseq : Filter.Tendsto
      (fun k : ℕ => (F (wichmannLen k) : ℝ) / √((wichmannLen k : ℝ))) Filter.atTop (𝓝 x) :=
    hx.comp hlen_tendsto
  have hub_tendsto : Filter.Tendsto
      (fun k : ℕ => (12 * (k : ℝ) + 6) / √(48 * (k : ℝ) ^ 2 + 28 * (k : ℝ) + 3))
      Filter.atTop (𝓝 (√3)) := by
    have hinv : Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hnum : Filter.Tendsto (fun k : ℕ => 12 + 6 * (k : ℝ)⁻¹) Filter.atTop (𝓝 12) := by
      simpa using (hinv.const_mul 6).const_add 12
    have hden_in : Filter.Tendsto
        (fun k : ℕ => 48 + 28 * (k : ℝ)⁻¹ + 3 * ((k : ℝ)⁻¹) ^ 2) Filter.atTop (𝓝 48) := by
      have h1 := (hinv.const_mul 28).const_add 48
      have h2 := (hinv.pow 2).const_mul 3
      simpa using h1.add h2
    have hden : Filter.Tendsto
        (fun k : ℕ => √(48 + 28 * (k : ℝ)⁻¹ + 3 * ((k : ℝ)⁻¹) ^ 2)) Filter.atTop (𝓝 (√48)) :=
      (Real.continuous_sqrt.tendsto 48).comp hden_in
    have hdiv : Filter.Tendsto
        (fun k : ℕ => (12 + 6 * (k : ℝ)⁻¹) / √(48 + 28 * (k : ℝ)⁻¹ + 3 * ((k : ℝ)⁻¹) ^ 2))
        Filter.atTop (𝓝 (12 / √48)) :=
      hnum.div hden (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    have hval : (12 : ℝ) / √48 = √3 := by
      rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))), ← Real.sqrt_mul (by norm_num)]
      have : (3 : ℝ) * 48 = 12 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hsqrt_k : √(48 * (k : ℝ) ^ 2 + 28 * (k : ℝ) + 3) =
        (k : ℝ) * √(48 + 28 * (k : ℝ)⁻¹ + 3 * ((k : ℝ)⁻¹) ^ 2) := by
      have h1 : 48 * (k : ℝ) ^ 2 + 28 * (k : ℝ) + 3 =
          (k : ℝ) ^ 2 * (48 + 28 * (k : ℝ)⁻¹ + 3 * ((k : ℝ)⁻¹) ^ 2) := by
        field_simp [ne_of_gt hk_pos]
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hk_pos)]
    rw [hsqrt_k]
    field_simp [ne_of_gt hk_pos]
  refine le_of_tendsto_of_tendsto hsubseq hub_tendsto ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hF_le : F (wichmannLen k) ≤ 12 * k + 6 :=
    (F_le_card wichmann_le_len (wichmann_perfect hk)).trans (wichmann_card_le k)
  have hcast : ((wichmannLen k : ℕ) : ℝ) = 48 * (k : ℝ) ^ 2 + 28 * (k : ℝ) + 3 := by
    simp only [wichmannLen]; push_cast; ring
  rw [hcast]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast hF_le

/-! ### Section 7: Main theorem -/

/-- The existence of the limit has been proved by Erdős and Gál [ErGa48].
The lower bound has been proven by Leech [Le56], who refined an argument of Rédei and Rényi.
The upper bound is due to Wichmann [Wi63]. -/
lemma erdos170.existing_bounds :
  ∃ x ∈ Set.Icc lower_bound upper_bound,
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) := by
  obtain ⟨x, hx⟩ := exists_limit_F_div_sqrt
  exact ⟨x, ⟨lower_bound_le_limit hx, limit_le_upper_bound hx⟩, hx⟩

end Erdos170
