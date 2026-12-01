module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.LiminfLimsup
public import Mathlib.NumberTheory.Primorial

@[expose] public section

open Filter

namespace Erdos454

noncomputable def f (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else ⨅ i : {i : Fin n // 0 < (i : ℕ)}, (n + i).nth Prime + (n - i).nth Prime

/-- On `ℕ`, the general `Prime` predicate coincides with `Nat.Prime`. -/
lemma prime_eq_natPrime : (Prime : ℕ → Prop) = Nat.Prime := by
  funext p
  exact propext Nat.prime_iff.symm

/-- `nth Nat.Prime k` grows faster than any linear function (Chebyshev-type bound via
`primorial_le_4_pow`). -/
lemma exists_mul_le_nth_prime (M : ℕ) : ∃ K, ∀ k ≥ K, M * k ≤ Nat.nth Nat.Prime k := by
  refine ⟨2 * 16 ^ M, fun k hk => ?_⟩
  set y := 16 ^ M with hy
  set s := Finset.Ico y (k + 1) with hs
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hdvd : ∏ j ∈ s, Nat.nth Nat.Prime j ∣ primorial (Nat.nth Nat.Prime k) := by
    have himg : ∏ j ∈ s, Nat.nth Nat.Prime j = ∏ x ∈ s.image (Nat.nth Nat.Prime), x :=
      (Finset.prod_image (s := s) (g := Nat.nth Nat.Prime) (f := fun x => x)
        (fun a _ b _ h => hmono.injective h)).symm
    rw [himg]
    unfold primorial
    apply Finset.prod_dvd_prod_of_subset
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [hs, Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hmono.monotone (by omega)), Nat.prime_nth_prime j⟩
  have hlow : y ^ s.card ≤ ∏ j ∈ s, Nat.nth Nat.Prime j := by
    apply Finset.pow_card_le_prod
    intro j hj
    rw [hs, Finset.mem_Ico] at hj
    have := Nat.add_two_le_nth_prime j
    omega
  have hcard : s.card = k + 1 - y := by rw [hs, Nat.card_Ico]
  have hpow : ∀ c, y ^ c = 4 ^ (2 * M * c) := fun c => by
    rw [hy, ← pow_mul, show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul, mul_assoc]
  have h4 : 4 ^ (2 * M * (k + 1 - y)) ≤ 4 ^ Nat.nth Nat.Prime k := by
    calc 4 ^ (2 * M * (k + 1 - y)) = y ^ s.card := by rw [hcard, hpow]
      _ ≤ ∏ j ∈ s, Nat.nth Nat.Prime j := hlow
      _ ≤ primorial (Nat.nth Nat.Prime k) := Nat.le_of_dvd (primorial_pos _) hdvd
      _ ≤ 4 ^ Nat.nth Nat.Prime k := primorial_le_four_pow _
  have h5 : 2 * M * (k + 1 - y) ≤ Nat.nth Nat.Prime k :=
    (Nat.pow_le_pow_iff_right (by norm_num)).mp h4
  have h6 : k ≤ 2 * (k + 1 - y) := by omega
  calc M * k ≤ M * (2 * (k + 1 - y)) := Nat.mul_le_mul_left M h6
    _ = 2 * M * (k + 1 - y) := by ring
    _ ≤ _ := h5

/-- Every prime of positive index is odd. -/
lemma odd_nth_prime {j : ℕ} (hj : 1 ≤ j) : Odd (Nat.nth Nat.Prime j) := by
  have h := Nat.add_two_le_nth_prime j
  rcases (Nat.prime_nth_prime j).eq_two_or_odd' with h2 | h2
  · omega
  · exact h2

/-- Pomerance's argument: for every `N ≥ 1` there is `n ≥ N + 1` with
`2 * p_n + 2 ≤ p_(n - i) + p_(n + i)` for all `0 < i < n`. -/
lemma exists_good (N : ℕ) : ∃ n, N + 1 ≤ n ∧
    ∀ i, 0 < i → i < n →
      2 * Nat.nth Nat.Prime n + 2 ≤ Nat.nth Nat.Prime (n + i) + Nat.nth Nat.Prime (n - i) := by
  set q := Nat.nth Nat.Prime (N + 1) with hq
  set α : ℕ := q + 1 with hα
  set g : ℕ → ℤ := fun k => (Nat.nth Nat.Prime k : ℤ) - (α : ℤ) * (k : ℤ) with hg
  have hgN : g (N + 1) = -((α : ℤ) * N) - 1 := by
    simp only [hg, hα, hq]; push_cast; ring
  -- small indices have larger value
  have hsmall : ∀ k, k ≤ N → g (N + 1) < g k := by
    intro k hk
    have h1 : (α : ℤ) * k ≤ (α : ℤ) * N :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)
    have h2 : (0 : ℤ) ≤ Nat.nth Nat.Prime k := by positivity
    rw [hgN]
    simp only [hg]
    linarith
  -- large indices have larger value
  obtain ⟨K, hK⟩ := exists_mul_le_nth_prime (α + 1)
  have hlarge : ∀ k ≥ K, g (N + 1) < g k := by
    intro k hk
    have h1 := hK k hk
    have h1' : ((α : ℤ) + 1) * k ≤ Nat.nth Nat.Prime k := by exact_mod_cast h1
    have h2 : (0 : ℤ) ≤ (α : ℤ) * N := by positivity
    rw [hgN]
    simp only [hg]
    nlinarith
  set B := max K (N + 2) with hB
  set s := Finset.Icc 1 B with hs
  have hNs : N + 1 ∈ s := by rw [hs, Finset.mem_Icc]; omega
  obtain ⟨k0, hk0s, hk0⟩ := Finset.exists_min_image s g ⟨N + 1, hNs⟩
  -- `g k0` is a global minimum over `k ≥ 1`
  have hglob : ∀ j, 1 ≤ j → g k0 ≤ g j := by
    intro j hj
    by_cases hjB : j ≤ B
    · exact hk0 j (by rw [hs, Finset.mem_Icc]; omega)
    · have := hlarge j (by omega)
      have := hk0 (N + 1) hNs
      linarith
  set T := s.filter (fun k => g k = g k0) with hT
  have hk0T : k0 ∈ T := by rw [hT, Finset.mem_filter]; exact ⟨hk0s, rfl⟩
  obtain ⟨n, hnT, hnmax⟩ := Finset.exists_max_image T id ⟨k0, hk0T⟩
  rw [hT, Finset.mem_filter, hs, Finset.mem_Icc] at hnT
  obtain ⟨⟨hn1, hnB⟩, hgn⟩ := hnT
  -- strictness to the right
  have hright : ∀ j, n < j → g n < g j := by
    intro j hj
    rcases lt_or_eq_of_le (hglob j (by omega)) with h | h
    · rw [hgn]; exact h
    · exfalso
      by_cases hjB : j ≤ B
      · have hjT : j ∈ T := by
          rw [hT, Finset.mem_filter, hs, Finset.mem_Icc]; exact ⟨⟨by omega, hjB⟩, h.symm⟩
        have := hnmax j hjT
        simp only [id] at this
        omega
      · have := hlarge j (by omega)
        have := hk0 (N + 1) hNs
        linarith
  have hNn : N + 1 ≤ n := by
    by_contra hcon
    have h1 := hsmall n (by omega)
    have h2 := hk0 (N + 1) hNs
    linarith
  refine ⟨n, hNn, fun i hi0 hin => ?_⟩
  have hA : g n ≤ g (n - i) := by rw [hgn]; exact hglob _ (by omega)
  have hBr : g n < g (n + i) := hright _ (by omega)
  have hsum : (2 * Nat.nth Nat.Prime n : ℤ) <
      Nat.nth Nat.Prime (n + i) + Nat.nth Nat.Prime (n - i) := by
    simp only [hg] at hA hBr
    push_cast [Nat.cast_sub hin.le] at hA hBr
    nlinarith
  have hsumN : 2 * Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + i) + Nat.nth Nat.Prime (n - i) := by
    exact_mod_cast hsum
  obtain ⟨a, ha⟩ := odd_nth_prime (j := n + i) (by omega)
  obtain ⟨b, hb⟩ := odd_nth_prime (j := n - i) (by omega)
  omega

theorem erdos_454.variants.two_le_limsup : 2 ≤ limsup (fun n => (f n - 2 * n.nth Prime : ℕ∞)) atTop := by
  refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [Filter.frequently_atTop]
  intro N0
  obtain ⟨n, hNn, hgood⟩ := exists_good (N0 + 1)
  refine ⟨n, by omega, ?_⟩
  have hn2 : ¬ n ≤ 1 := by omega
  have hne : Nonempty {i : Fin n // 0 < (i : ℕ)} := ⟨⟨⟨1, by omega⟩, by simp⟩⟩
  have hf : 2 * Nat.nth Nat.Prime n + 2 ≤ f n := by
    unfold f
    simp only [hn2, ↓reduceIte]
    rw [prime_eq_natPrime]
    apply le_ciInf
    rintro ⟨i, hi⟩
    exact hgood i hi i.isLt
  rw [prime_eq_natPrime]
  have hcast : ((f n : ℕ∞) - 2 * (Nat.nth Nat.Prime n : ℕ∞)) =
      ((f n - 2 * Nat.nth Nat.Prime n : ℕ) : ℕ∞) := by
    rw [ENat.natCast_sub]
    push_cast
    rfl
  rw [hcast]
  have h2 : 2 ≤ f n - 2 * Nat.nth Nat.Prime n := by omega
  exact_mod_cast h2

end Erdos454
