module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.KonigLemma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Pi.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 193, the `ℤ²` case (Gerver–Ramsey 1979)

Statement and definitions copied verbatim from `google-deepmind/formal-conjectures`
@ `5df6107b116f`, `FormalConjectures/ErdosProblems/193.lean` (attributes dropped).

Proof (our own elementary route; [GeRa79] was not consulted):

1. **Loop erasure + Kőnig.** The range of a walk contains injective `S`-walks from `a 0` of every
   length (erase loops step by step); Kőnig's lemma (`exists_seq_forall_proj_of_forall_finite`)
   then gives an infinite injective `S`-walk `b` inside the range.
2. **Fibres.** With no collinear triple, every line holds at most two points `b n`; so for each
   `v ≠ 0` the bounded-step sequence `det v (b n)` meets each band `[0, C]` finitely often and has
   an eventual strict sign.
3. **Stern–Brocot descent.** Start from the quadrant that eventually contains `b n` and keep
   halving a unimodular cone `(e, e')` (mediant `e + e'`) that eventually contains `b n`, until one
   side has `ℓ¹`-length `≥ 4M` (`M` = largest step length).
4. **Count.** Then `0 < f (b n)` and `4M · f (b n) ≤ ‖b n‖₁ ≤ ‖b 0‖₁ + M n` for a linear form `f`
   whose fibres hold `≤ 2` walk points; `n ∈ [n₀, N]` gives `N - n₀ + 1` points in only
   `≈ N / 4` fibres. Contradiction.
-/

@[expose] public section

open Set

namespace Erdos193

/-- An $S$-walk is a sequence where every difference is in $S$. -/
def IsSWalk {V : Type*} [AddCommGroup V] (S : Set V) (a : ℕ → V) : Prop :=
  ∀ n, a (n + 1) - a n ∈ S

/-- True if set $A$ contains 3 distinct collinear points over $R$. -/
def HasCollinearTriple (R) {V : Type*} [DivisionRing R] [AddCommGroup V] [Module R V] (A : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Collinear R ({x, y, z} : Set V)

namespace GerverRamsey

/-- The 2×2 determinant `det [v x]`; its level sets are the lines parallel to `v`. -/
def det (v x : Fin 2 → ℤ) : ℤ := v 0 * x 1 - v 1 * x 0

/-- A linear form `x ↦ l · x`. -/
def lf (l x : Fin 2 → ℤ) : ℤ := l 0 * x 0 + l 1 * x 1

lemma det_sub (v x y : Fin 2 → ℤ) : det v (x - y) = det v x - det v y := by
  simp only [det, Pi.sub_apply]; ring

lemma exists_smul_of_det_eq_zero {v y : Fin 2 → ℤ} (hv : v ≠ 0) (h : det v y = 0) :
    ∃ r : ℚ, (fun i => (y i : ℚ)) = r • (fun i => (v i : ℚ)) := by
  unfold det at h
  have hq : (v 0 : ℚ) * y 1 = v 1 * y 0 := by exact_mod_cast (by linarith : v 0 * y 1 = v 1 * y 0)
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1; apply hv; funext i; fin_cases i <;> simp [h0, h1]
    have hy0 : y 0 = 0 := by
      rw [h0] at h
      have : v 1 * y 0 = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h1
      · exact h'
    have h1q : (v 1 : ℚ) ≠ 0 := by exact_mod_cast h1
    refine ⟨(y 1 : ℚ) / v 1, ?_⟩
    funext i; fin_cases i
    · simp [h0, hy0]
    · simp; field_simp
  · have h0q : (v 0 : ℚ) ≠ 0 := by exact_mod_cast h0
    refine ⟨(y 0 : ℚ) / v 0, ?_⟩
    funext i; fin_cases i
    · simp; field_simp
    · simp; field_simp; linarith

lemma collinear_of_det_eq {v p q r : Fin 2 → ℤ} (hv : v ≠ 0) (hq : det v q = det v p)
    (hr : det v r = det v p) :
    Collinear ℚ ({(↑) ∘ p, (↑) ∘ q, (↑) ∘ r} : Set (Fin 2 → ℚ)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(↑) ∘ p, fun i => (v i : ℚ), ?_⟩
  have key : ∀ x : Fin 2 → ℤ, det v x = det v p →
      ∃ t : ℚ, ((↑) ∘ x : Fin 2 → ℚ) = t • (fun i => (v i : ℚ)) +ᵥ ((↑) ∘ p) := by
    intro x hx
    obtain ⟨t, ht⟩ := exists_smul_of_det_eq_zero (y := x - p) hv (by rw [det_sub, hx, sub_self])
    refine ⟨t, ?_⟩
    funext i
    have := congrFun ht i
    simp only [Pi.sub_apply, Int.cast_sub, Pi.smul_apply, smul_eq_mul] at this
    simp only [Function.comp_apply, vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact key p rfl
  · exact key q hq
  · exact key r hr

section Core

variable {S : Set (Fin 2 → ℤ)} {b : ℕ → Fin 2 → ℤ}

/-- Standing hypotheses on the injective walk `b`. -/
structure Hyp (S : Set (Fin 2 → ℤ)) (b : ℕ → Fin 2 → ℤ) : Prop where
  fin : S.Finite
  inj : Function.Injective b
  step : ∀ n, b (n + 1) - b n ∈ S
  noCol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    ¬ Collinear ℚ ({(↑) ∘ b i, (↑) ∘ b j, (↑) ∘ b k} : Set (Fin 2 → ℚ))

lemma Hyp.fiber_card (H : Hyp S b) {v : Fin 2 → ℤ} (hv : v ≠ 0) (c : ℤ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, det v (b n) = c) : s.card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.1 hc
  exact H.noCol i j k hij hjk hik
    (collinear_of_det_eq hv (by rw [hs j hj, hs i hi]) (by rw [hs k hk, hs i hi]))

lemma Hyp.fiber_finite (H : Hyp S b) {v : Fin 2 → ℤ} (hv : v ≠ 0) (c : ℤ) :
    {n | det v (b n) = c}.Finite := by
  by_contra h
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq h 3
  have := H.fiber_card hv c t (fun n hn => ht hn)
  omega

lemma Hyp.exists_bound (H : Hyp S b) (f : (Fin 2 → ℤ) → ℤ) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ s ∈ S, |f s| ≤ C := by
  obtain ⟨C, hC⟩ := (H.fin.image (fun s => |f s|)).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun s hs => le_trans ?_ (le_max_left _ _)⟩
  exact hC ⟨s, hs, rfl⟩

/-- For `v ≠ 0`, `det v (b n)` has an eventual strict sign. -/
lemma Hyp.eventual_sign (H : Hyp S b) {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ n₀, ∀ n ≥ n₀, 0 < σ * det v (b n) := by
  obtain ⟨C, hC0, hC⟩ := H.exists_bound (det v)
  have hstep : ∀ n, |det v (b (n + 1)) - det v (b n)| ≤ C := by
    intro n; rw [← det_sub]; exact hC _ (H.step n)
  have hF : (⋃ c ∈ Finset.Icc 0 C, {n | det v (b n) = c}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) (fun c _ => H.fiber_finite hv c)
  obtain ⟨B, hB⟩ := hF.bddAbove
  have hout : ∀ n, B < n → det v (b n) < 0 ∨ C < det v (b n) := by
    intro n hn
    by_contra h
    push Not at h
    have : n ∈ (⋃ c ∈ Finset.Icc 0 C, {n | det v (b n) = c}) := by
      simp only [Set.mem_iUnion]
      exact ⟨_, Finset.mem_Icc.2 ⟨h.1, h.2⟩, rfl⟩
    have := hB this
    omega
  rcases hout (B + 1) (by omega) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, B + 1, ?_⟩
    have : ∀ k, det v (b (B + 1 + k)) < 0 := by
      intro k
      induction k with
      | zero => simpa using hneg
      | succ k ih =>
        have h1 := hstep (B + 1 + k)
        rcases hout (B + 1 + (k + 1)) (by omega) with h2 | h2
        · exact h2
        · rw [show B + 1 + (k + 1) = B + 1 + k + 1 by ring] at h2
          rw [abs_le] at h1
          omega
    intro n hn
    have := this (n - (B + 1))
    rw [show B + 1 + (n - (B + 1)) = n by omega] at this
    linarith
  · refine ⟨1, Or.inl rfl, B + 1, ?_⟩
    have : ∀ k, C < det v (b (B + 1 + k)) := by
      intro k
      induction k with
      | zero => simpa using hpos
      | succ k ih =>
        have h1 := hstep (B + 1 + k)
        rcases hout (B + 1 + (k + 1)) (by omega) with h2 | h2
        · rw [show B + 1 + (k + 1) = B + 1 + k + 1 by ring] at h2
          rw [abs_le] at h1
          omega
        · exact h2
    intro n hn
    have := this (n - (B + 1))
    rw [show B + 1 + (n - (B + 1)) = n by omega] at this
    linarith

/-- Invariant of the Stern–Brocot descent: `(e, e')` is a unimodular pair (`det e e' = d = ±1`),
both sides have positive `l`-length, and `b n` eventually lies strictly inside the cone
`{α e + β e' : α, β > 0}` (with `α = d · det x e'`, `β = d · det e x`). -/
def Good (b : ℕ → Fin 2 → ℤ) (l e e' : Fin 2 → ℤ) (d : ℤ) : Prop :=
  (d = 1 ∨ d = -1) ∧ det e e' = d ∧ 1 ≤ lf l e ∧ 1 ≤ lf l e' ∧
    ∃ n₀, ∀ n ≥ n₀, 0 < d * det (b n) e' ∧ 0 < d * det e (b n)

/-- Cramer's rule in the cone coordinates. -/
lemma lf_cramer {l e e' x : Fin 2 → ℤ} {d : ℤ} (h1 : det e e' = d) (h2 : d * d = 1) :
    lf l x = d * det x e' * lf l e + d * det e x * lf l e' := by
  unfold det at *; unfold lf
  linear_combination (-(l 0 * x 0 + l 1 * x 1) * d) * h1 - (l 0 * x 0 + l 1 * x 1) * h2

lemma ne_zero_of_lf {l e : Fin 2 → ℤ} (h : 1 ≤ lf l e) : e ≠ 0 := by
  rintro rfl; simp [lf] at h

lemma Hyp.descent (H : Hyp S b) :
    ∃ l : Fin 2 → ℤ, ∀ k : ℕ, ∃ e e' : Fin 2 → ℤ, ∃ d : ℤ,
      Good b l e e' d ∧ (k : ℤ) + 2 ≤ lf l e + lf l e' := by
  obtain ⟨σ₁, hσ₁, n₁, hn₁⟩ := H.eventual_sign (v := ![1, 0]) (by
    intro h; have := congrFun h 0; simp at this)
  obtain ⟨τ, hτ, n₂, hn₂⟩ := H.eventual_sign (v := ![0, 1]) (by
    intro h; have := congrFun h 1; simp at this)
  refine ⟨![-τ, σ₁], fun k => ?_⟩
  induction k with
  | zero =>
    refine ⟨![-τ, 0], ![0, σ₁], -τ * σ₁, ⟨?_, ?_, ?_, ?_, max n₁ n₂, fun n hn => ?_⟩, ?_⟩
    · rcases hσ₁ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp
    · simp [det]
    · rcases hτ with rfl | rfl <;> simp [lf]
    · rcases hσ₁ with rfl | rfl <;> simp [lf]
    · have h1 := hn₁ n (le_of_max_le_left hn)
      have h2 := hn₂ n (le_of_max_le_right hn)
      simp only [det, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 ⊢
      rcases hσ₁ with rfl | rfl <;> rcases hτ with rfl | rfl <;> constructor <;> linarith
    · rcases hσ₁ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp [lf]
  | succ k ih =>
    obtain ⟨e, e', d, ⟨hd, hdet, hle, hle', n₀, hn₀⟩, hk⟩ := ih
    have hsum : 2 ≤ lf ![-τ, σ₁] (e + e') := by
      have : lf ![-τ, σ₁] (e + e') = lf ![-τ, σ₁] e + lf ![-τ, σ₁] e' := by
        simp only [lf, Pi.add_apply]; ring
      omega
    obtain ⟨σ, hσ, n₃, hn₃⟩ := H.eventual_sign (ne_zero_of_lf (by omega : 1 ≤ lf ![-τ, σ₁] (e + e')))
    have hlin : ∀ x y z : Fin 2 → ℤ, det (x + y) z = det x z + det y z := by
      intro x y z; simp only [det, Pi.add_apply]; ring
    have hlin' : ∀ x y z : Fin 2 → ℤ, det z (x + y) = det z x + det z y := by
      intro x y z; simp only [det, Pi.add_apply]; ring
    have hanti : ∀ x y : Fin 2 → ℤ, det x y = - det y x := by
      intro x y; simp only [det]; ring
    have hself : ∀ x : Fin 2 → ℤ, det x x = 0 := by intro x; simp only [det]; ring
    have hlfadd : lf ![-τ, σ₁] (e + e') = lf ![-τ, σ₁] e + lf ![-τ, σ₁] e' := by
      simp only [lf, Pi.add_apply]; ring
    have hσd : σ = d ∨ σ = -d := by
      rcases hσ with rfl | rfl <;> rcases hd with rfl | rfl <;> simp
    rcases hσd with rfl | rfl
    · refine ⟨e + e', e', σ, ⟨hd, ?_, by omega, hle', max n₀ n₃, fun n hn => ?_⟩, ?_⟩
      · rw [hlin, hself, add_zero, hdet]
      · exact ⟨(hn₀ n (le_of_max_le_left hn)).1, hn₃ n (le_of_max_le_right hn)⟩
      · push_cast; omega
    · refine ⟨e, e + e', d, ⟨hd, ?_, hle, by omega, max n₀ n₃, fun n hn => ?_⟩, ?_⟩
      · rw [hlin', hself, zero_add, hdet]
      · refine ⟨?_, (hn₀ n (le_of_max_le_left hn)).2⟩
        have := hn₃ n (le_of_max_le_right hn)
        rw [hanti (b n)]; linarith
      · push_cast; omega

lemma Hyp.lf_growth (H : Hyp S b) {l : Fin 2 → ℤ} {M : ℤ} (hM : ∀ s ∈ S, lf l s ≤ M) (n : ℕ) :
    lf l (b n) ≤ lf l (b 0) + M * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hM _ (H.step n)
    have : lf l (b (n + 1) - b n) = lf l (b (n + 1)) - lf l (b n) := by
      simp only [lf, Pi.sub_apply]; ring
    push_cast; linarith

/-- The final count: a linear form with fibres of size `≤ 2` that grows at most like `n / 4`
along the walk. -/
lemma Hyp.final (H : Hyp S b) {w l : Fin 2 → ℤ} (hw : w ≠ 0) {M : ℤ} (hM1 : 1 ≤ M)
    (hM : ∀ s ∈ S, lf l s ≤ M) (n₀ : ℕ)
    (h : ∀ n ≥ n₀, 1 ≤ det w (b n) ∧ 4 * M * det w (b n) ≤ lf l (b n)) : False := by
  set Q : ℤ := lf l (b 0)
  set N : ℕ := 2 * n₀ + Q.toNat + 1 with hN
  set Y : ℤ := (Q + M * N) / (4 * M) with hY
  have h4M : (0 : ℤ) < 4 * M := by omega
  have hmaps : ∀ n ∈ Finset.Icc n₀ N, det w (b n) ∈ Finset.Icc 1 Y := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    obtain ⟨h1, h2⟩ := h n hn.1
    have hg := H.lf_growth hM n
    have : (M * n : ℤ) ≤ M * N := by
      apply mul_le_mul_of_nonneg_left _ (by omega); exact_mod_cast hn.2
    refine ⟨h1, ?_⟩
    rw [hY, Int.le_ediv_iff_mul_le h4M]
    linarith
  have hcard : (Finset.Icc n₀ N).card ≤ 2 * ((Finset.Icc n₀ N).image (fun n => det w (b n))).card :=
    Finset.card_le_mul_card_image _ 2 (fun c _ => H.fiber_card hw c _ (fun n hn => by
      simp only [Finset.mem_filter] at hn; exact hn.2))
  have himg : ((Finset.Icc n₀ N).image (fun n => det w (b n))).card ≤ (Finset.Icc 1 Y).card :=
    Finset.card_le_card (fun c hc => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hc; exact hmaps n hn)
  rw [Nat.card_Icc, Int.card_Icc] at *
  have hYdiv : Y * (4 * M) ≤ Q + M * N := Int.ediv_mul_le _ (by omega)
  have hQ : Q ≤ Q.toNat := Int.self_le_toNat Q
  have hc : ((N + 1 - n₀ : ℕ) : ℤ) ≤ 2 * (Y + 1 - 1).toNat := by exact_mod_cast hcard.trans (by omega)
  have hY0 : 0 ≤ Y := by
    by_contra hneg
    push Not at hneg
    have : (Y + 1 - 1).toNat = 0 := by omega
    rw [this] at hc
    omega
  have hYt : ((Y + 1 - 1).toNat : ℤ) = Y := by omega
  rw [hYt] at hc
  have hN' : (N : ℤ) = 2 * n₀ + Q.toNat + 1 := by rw [hN]; push_cast; ring
  have hsub : ((N + 1 - n₀ : ℕ) : ℤ) = N + 1 - n₀ := by
    have : n₀ ≤ N + 1 := by omega
    push_cast [this]; ring
  rw [hsub, hN'] at hc
  rw [hN'] at hYdiv
  nlinarith

/-- No injective walk with finitely many steps avoids collinear triples. -/
lemma Hyp.false (H : Hyp S b) : False := by
  obtain ⟨l, hl⟩ := H.descent
  obtain ⟨M₀, -, hM₀⟩ := H.exists_bound (lf l)
  set M : ℤ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM : ∀ s ∈ S, lf l s ≤ M := fun s hs => (le_abs_self _).trans ((hM₀ s hs).trans (le_max_left _ _))
  obtain ⟨e, e', d, ⟨hd, hdet, hle, hle', n₀, hn₀⟩, hk⟩ := hl (8 * M).toNat
  have hk' : 8 * M + 2 ≤ lf l e + lf l e' := by
    have : ((8 * M).toNat : ℤ) = 8 * M := Int.toNat_of_nonneg (by omega)
    rw [this] at hk; exact hk
  have hdd : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hd0 : d ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  by_cases he : 4 * M ≤ lf l e
  · -- the form `x ↦ d · det x e'` is small
    have hw : (-d) • e' ≠ 0 := smul_ne_zero (neg_ne_zero.2 hd0) (ne_zero_of_lf hle')
    refine H.final hw hM1 hM n₀ (fun n hn => ?_)
    obtain ⟨h1, h2⟩ := hn₀ n hn
    have hcr := lf_cramer (l := l) (x := b n) hdet hdd
    have hconv : det ((-d) • e') (b n) = d * det (b n) e' := by
      simp only [det, Pi.smul_apply, smul_eq_mul]; ring
    rw [hconv]
    refine ⟨by omega, ?_⟩
    nlinarith
  · -- the form `x ↦ d · det e x` is small
    have he' : 4 * M ≤ lf l e' := by omega
    have hw : d • e ≠ 0 := smul_ne_zero hd0 (ne_zero_of_lf hle)
    refine H.final hw hM1 hM n₀ (fun n hn => ?_)
    obtain ⟨h1, h2⟩ := hn₀ n hn
    have hcr := lf_cramer (l := l) (x := b n) hdet hdd
    have hconv : det (d • e) (b n) = d * det e (b n) := by
      simp only [det, Pi.smul_apply, smul_eq_mul]; ring
    rw [hconv]
    refine ⟨by omega, ?_⟩
    nlinarith

end Core

section Konig

/-- `γ 0, …, γ i` is an injective `S`-walk from `x₀` inside `A`. -/
def Valid (S A : Set (Fin 2 → ℤ)) (x₀ : Fin 2 → ℤ) (i : ℕ) (γ : ℕ → Fin 2 → ℤ) : Prop :=
  γ 0 = x₀ ∧ (∀ k < i, γ (k + 1) - γ k ∈ S) ∧ (∀ k ≤ i, γ k ∈ A) ∧
    (∀ k ≤ i, ∀ m ≤ i, γ k = γ m → k = m)

variable {S A : Set (Fin 2 → ℤ)} {x₀ : Fin 2 → ℤ}

lemma Valid.mono {i L : ℕ} {γ : ℕ → Fin 2 → ℤ} (h : Valid S A x₀ L γ) (hi : i ≤ L) :
    Valid S A x₀ i γ :=
  ⟨h.1, fun k hk => h.2.1 k (by omega), fun k hk => h.2.2.1 k (by omega),
    fun k hk m hm => h.2.2.2 k (by omega) m (by omega)⟩

lemma Valid.congr {i : ℕ} {γ γ' : ℕ → Fin 2 → ℤ} (h : Valid S A x₀ i γ)
    (hγ : ∀ k ≤ i, γ k = γ' k) : Valid S A x₀ i γ' := by
  refine ⟨by rw [← hγ 0 (by omega)]; exact h.1, fun k hk => ?_, fun k hk => ?_,
    fun k hk m hm hkm => ?_⟩
  · rw [← hγ k (by omega), ← hγ (k + 1) (by omega)]; exact h.2.1 k hk
  · rw [← hγ k hk]; exact h.2.2.1 k hk
  · rw [← hγ k hk, ← hγ m hm] at hkm; exact h.2.2.2 k hk m hm hkm

/-- Loop erasure: every point of a walk is reached from `a 0` by an injective `S`-walk inside the
range. -/
lemma loop_erase {a : ℕ → Fin 2 → ℤ} (ha : IsSWalk S a) (T : ℕ) :
    ∃ L γ, Valid S (range a) (a 0) L γ ∧ γ L = a T := by
  induction T with
  | zero =>
    refine ⟨0, fun _ => a 0, ⟨rfl, fun k hk => by omega, fun k _ => ⟨0, rfl⟩,
      fun k hk m hm _ => by omega⟩, rfl⟩
  | succ T ih =>
    obtain ⟨L, γ, hv, hL⟩ := ih
    by_cases hex : ∃ j ≤ L, γ j = a (T + 1)
    · obtain ⟨j, hj, hγj⟩ := hex
      exact ⟨j, γ, hv.mono hj, hγj⟩
    · push Not at hex
      refine ⟨L + 1, fun k => if k = L + 1 then a (T + 1) else γ k,
        ⟨?_, fun k hk => ?_, fun k hk => ?_, fun k hk m hm hkm => ?_⟩, by simp⟩
      · simp only [show (0 : ℕ) ≠ L + 1 by omega, ite_false]; exact hv.1
      · by_cases hkL : k = L
        · subst hkL; simp only [ite_true, show k ≠ k + 1 by omega, ite_false, hL]; exact ha T
        · simp only [show k + 1 ≠ L + 1 by omega, show k ≠ L + 1 by omega, ite_false]
          exact hv.2.1 k (by omega)
      · by_cases hk' : k = L + 1
        · simp only [hk', ite_true]; exact ⟨T + 1, rfl⟩
        · simp only [hk', ite_false]; exact hv.2.2.1 k (by omega)
      · by_cases hk' : k = L + 1 <;> by_cases hm' : m = L + 1
        · omega
        · simp only [hk', hm', ite_true, ite_false] at hkm
          exact absurd hkm.symm (hex m (by omega))
        · simp only [hk', hm', ite_true, ite_false] at hkm
          exact absurd hkm (hex k (by omega))
        · simp only [hk', hm', ite_false] at hkm
          exact hv.2.2.2 k (by omega) m (by omega) hkm

lemma Valid.norm_le {L : ℕ} {γ : ℕ → Fin 2 → ℤ} {M : ℤ}
    (hM : ∀ s ∈ S, |s 0| + |s 1| ≤ M) (h : Valid S A x₀ L γ) :
    ∀ k ≤ L, |γ k 0 - x₀ 0| + |γ k 1 - x₀ 1| ≤ M * k := by
  intro k
  induction k with
  | zero => intro _; rw [h.1]; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := hM _ (h.2.1 k (by omega))
    simp only [Pi.sub_apply] at h2
    have t0 := abs_sub_le (γ (k + 1) 0) (γ k 0) (x₀ 0)
    have t1 := abs_sub_le (γ (k + 1) 1) (γ k 1) (x₀ 1)
    push_cast
    linarith [abs_sub_comm (γ (k + 1) 0) (γ k 0), abs_sub_comm (γ (k + 1) 1) (γ k 1)]

/-- Injective walks of every length inside the range. -/
lemma long_paths {a : ℕ → Fin 2 → ℤ} (hS : S.Finite) (ha : IsSWalk S a) (hinf : (range a).Infinite)
    (i : ℕ) : ∃ γ, Valid S (range a) (a 0) i γ := by
  obtain ⟨M₀, hM₀⟩ := (hS.image (fun s : Fin 2 → ℤ => |s 0| + |s 1|)).bddAbove
  set M : ℤ := max M₀ 1
  have hM : ∀ s ∈ S, |s 0| + |s 1| ≤ M := fun s hs => (hM₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  have hM1 : 1 ≤ M := le_max_right _ _
  set R : ℤ := M * i
  have hfar : ∃ T, R < |a T 0 - a 0 0| + |a T 1 - a 0 1| := by
    by_contra hno
    push Not at hno
    apply hinf
    refine (Set.finite_Icc (a 0 - fun _ => R) (a 0 + fun _ => R)).subset ?_
    rintro _ ⟨T, rfl⟩
    have h := hno T
    constructor <;> intro j <;> fin_cases j <;> simp <;>
      first
      | (have := abs_sub_lt_iff.1 (lt_of_le_of_lt (by linarith [abs_nonneg (a T 1 - a 0 1)] :
            |a T 0 - a 0 0| ≤ R) (lt_add_one R)); omega)
      | (have := abs_sub_lt_iff.1 (lt_of_le_of_lt (by linarith [abs_nonneg (a T 0 - a 0 0)] :
            |a T 1 - a 0 1| ≤ R) (lt_add_one R)); omega)
  obtain ⟨T, hT⟩ := hfar
  obtain ⟨L, γ, hv, hL⟩ := loop_erase ha T
  have hb := hv.norm_le hM L le_rfl
  rw [hL] at hb
  have hiL : i ≤ L := by
    by_contra hlt
    push Not at hlt
    have : (M * L : ℤ) ≤ M * i := mul_le_mul_of_nonneg_left (by exact_mod_cast hlt.le) (by omega)
    linarith
  exact ⟨γ, hv.mono hiL⟩

/-- Normalised paths of length `i` (zero beyond `i`), the levels of the Kőnig tree. -/
def PathT (S A : Set (Fin 2 → ℤ)) (x₀ : Fin 2 → ℤ) (i : ℕ) : Type :=
  {γ : ℕ → Fin 2 → ℤ // Valid S A x₀ i γ ∧ ∀ k, i < k → γ k = 0}

/-- Truncation to length `i`. -/
def trunc (i : ℕ) (γ : ℕ → Fin 2 → ℤ) : ℕ → Fin 2 → ℤ := fun k => if k ≤ i then γ k else 0

lemma trunc_eq {i k : ℕ} {γ : ℕ → Fin 2 → ℤ} (hk : k ≤ i) : trunc i γ k = γ k := by
  simp [trunc, hk]

/-- The restriction maps of the Kőnig tree. -/
def proj {i j : ℕ} (hij : i ≤ j) (γ : PathT S A x₀ j) : PathT S A x₀ i :=
  ⟨trunc i γ.1, (γ.2.1.mono hij).congr (fun k hk => (trunc_eq hk).symm),
    fun k hk => by simp [trunc, show ¬ k ≤ i by omega]⟩

lemma exists_injective_walk {a : ℕ → Fin 2 → ℤ} (hS : S.Finite) (ha : IsSWalk S a)
    (hinf : (range a).Infinite) :
    ∃ b : ℕ → Fin 2 → ℤ, Function.Injective b ∧ (∀ n, b (n + 1) - b n ∈ S) ∧
      ∀ n, b n ∈ range a := by
  have : ∀ i, Nonempty (PathT S (range a) (a 0) i) := fun i => by
    obtain ⟨γ, hγ⟩ := long_paths hS ha hinf i
    exact ⟨⟨trunc i γ, hγ.congr (fun k hk => (trunc_eq hk).symm),
      fun k hk => by simp [trunc, show ¬ k ≤ i by omega]⟩⟩
  have : Subsingleton (PathT S (range a) (a 0) 0) := ⟨fun γ δ => by
    apply Subtype.ext; funext k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [γ.2.1.1, δ.2.1.1]
    · rw [γ.2.2 k hk, δ.2.2 k hk]⟩
  have hfin : ∀ i (x : PathT S (range a) (a 0) i),
      {y : PathT S (range a) (a 0) (i + 1) | proj (Nat.le_add_right i 1) y = x}.Finite := by
    intro i x
    have hagree : ∀ y : PathT S (range a) (a 0) (i + 1), proj (Nat.le_add_right i 1) y = x →
        ∀ k ≤ i, y.1 k = x.1 k := by
      intro y hy k hk
      have := congrFun (congrArg Subtype.val hy) k
      simpa [proj, trunc_eq hk] using this
    apply Set.Finite.of_finite_image (f := fun y : PathT S (range a) (a 0) (i + 1) => y.1 (i + 1))
    · refine ((hS.image (fun s => s + x.1 i))).subset ?_
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨y.1 (i + 1) - y.1 i, y.2.1.2.1 i (by omega), ?_⟩
      simp [hagree y hy i le_rfl]
    · intro y hy z hz hyz
      apply Subtype.ext; funext k
      rcases lt_trichotomy k (i + 1) with hk | rfl | hk
      · rw [hagree y hy k (by omega), hagree z hz k (by omega)]
      · exact hyz
      · rw [y.2.2 k hk, z.2.2 k hk]
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := PathT S (range a) (a 0))
    (fun hij γ => proj hij γ)
    (fun i γ => by apply Subtype.ext; funext k; by_cases hk : k ≤ i
                   · simp [proj, trunc_eq hk]
                   · simp [proj, trunc, hk, γ.2.2 k (by omega)])
    (fun i j k hij hjk γ => by
      apply Subtype.ext; funext m
      simp only [proj, trunc]; split_ifs <;> first | rfl | omega)
    hfin
  have hval : ∀ n m, n ≤ m → (f m).1 n = (f n).1 n := by
    intro n m hnm
    have := congrFun (congrArg Subtype.val (hf hnm)) n
    simpa [proj, trunc_eq le_rfl] using this
  refine ⟨fun n => (f n).1 n, fun n m hnm => ?_, fun n => ?_, fun n => ?_⟩
  · simp only at hnm
    rcases le_total n m with h | h
    · rw [← hval n m h] at hnm
      exact (f m).2.1.2.2.2 n h m le_rfl hnm
    · rw [← hval m n h] at hnm
      exact (f n).2.1.2.2.2 n le_rfl m h hnm
  · simp only
    rw [← hval n (n + 1) (by omega)]
    exact (f (n + 1)).2.1.2.1 n (by omega)
  · exact (f n).2.1.2.2.1 n le_rfl

end Konig

end GerverRamsey

/--
[GeRa79] showed that the answer is yes for $\mathbb{Z}^2$
-/
theorem erdos_193_z2 :
    ∀ S : Set (Fin 2 → ℤ), S.Finite →
      ∀ a : ℕ → Fin 2 → ℤ, IsSWalk S a → (range a).Infinite →
      HasCollinearTriple ℚ (range (fun n ↦ (↑) ∘ a n : ℕ → Fin 2 → ℚ)) := by
  intro S hS a ha hinf
  by_contra hno
  obtain ⟨b, hbinj, hbstep, hbmem⟩ := GerverRamsey.exists_injective_walk hS ha hinf
  have hcast : ∀ n m, ((↑) ∘ b n : Fin 2 → ℚ) = (↑) ∘ b m → n = m := by
    intro n m h
    apply hbinj; funext j
    have := congrFun h j
    simpa using this
  refine GerverRamsey.Hyp.false (S := S) (b := b) ⟨hS, hbinj, hbstep, ?_⟩
  intro i j k hij hjk hik hcol
  have hmem : ∀ n, ((↑) ∘ b n : Fin 2 → ℚ) ∈ range (fun n ↦ (↑) ∘ a n : ℕ → Fin 2 → ℚ) := by
    intro n
    obtain ⟨m, hm⟩ := hbmem n
    exact ⟨m, by simp only [hm]⟩
  exact hno ⟨_, hmem i, _, hmem j, _, hmem k, fun h => hij (hcast _ _ h),
    fun h => hjk (hcast _ _ h), fun h => hik (hcast _ _ h), hcol⟩

end Erdos193
