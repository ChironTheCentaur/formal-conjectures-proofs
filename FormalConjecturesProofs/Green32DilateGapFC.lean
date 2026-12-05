module

public import Mathlib
public import FormalConjecturesProofs.Green38FC

/-!
# Ben Green's Open Problem 32: large gaps in dilates

Standalone proofs of three `research solved` variants from `google-deepmind/formal-conjectures`
(`FormalConjectures/GreensOpenProblems/32.lean` @ `5df6107b116f`):
`Green32.green_32.variants.sh20_general`, `Green32.green_32.variants.sh20_sqrt` and
`Green32.green_32.variants.finite_field`. The definitions `HasGap`, `HasCosetHole`, the notation
`𝔽₂` and the three theorem signatures are copied verbatim from upstream (`𝔽` is imported from
`Green38FC`).

*Reference:* [Sh20] Shakan, George. "A Large Gap in a Dilate of a Set." SIAM J. Discrete Math.
34.4 (2020): 2553-2555. The paper's text was not reachable from the build environment, so the
argument below is our own write-up of a Rédei-type polynomial proof of [Sh20, Theorem 1].

*Proof of `sh20_general`.* Let `k = |A| ≥ 2` and `L = ⌊2p/k - 2⌋ ≥ 1`, and suppose no dilate of
`A` has a gap of length `L`. Then `A + d·{0,…,L-1} = 𝔽_p` for every `d ≠ 0`, so
`F_d(X) = ∏_{a ∈ A, j < L} (X - a - j d)` (degree `n = kL = p + r`) vanishes on `𝔽_p` and is
divisible by `X^p - X`; hence its coefficients at `X^t`, `r + 2 ≤ t < p`, vanish. These
coefficients are `±e_{n-t}(a + j d)`, polynomials in `d` of degree `≤ n - t ≤ p - 2` vanishing at
the `p - 1` nonzero points, so they vanish at `d = 0` too. Thus `h = f_A^L = X^p u + v` with
`deg u = r` and `deg v ≤ r + 1`. Now `f_A^{L-1}` divides `h u' - h' u = v u' - v' u =: W`. If
`W ≠ 0` then `k(L-1) ≤ deg W ≤ 2r + 1`, contradicting `kL + 2k ≤ 2p`. If `W = 0`, a degree
descent gives `v = c u`, so `(X + c)^p = X^p + c` divides `f_A^L`, whose roots have multiplicity
`≤ L < p`. `sh20_sqrt` follows since `|A| ≤ √p` gives `2p/|A| - 2 ≥ 2√p - 2`.

*Proof of `finite_field`.* (Own route.) Write `k = ⌊n/2⌋` and `m = k - 9`. By pigeonhole on the
first `m` coordinates, some fibre `x₀ + U` (`U` of dimension `n - m`) holds a set `B` of at most
`n - m - 1` points of `A`. The span `S` of `B - x₀` has dimension `< n - m`, so there are
`u ∈ U \ S` and a functional `φ` with `φ(u) ≠ 0` and `φ(S) = 0`. Then `x₀ + u + (U ∩ ker φ)` avoids
`A` and has size `≥ 2^(n-m-1) ≥ 128·2^(k+1) ≥ 100√(2^n)`.
-/

@[expose] public section

set_option autoImplicit false

/-- `𝔽₂ n` is the vector space $\mathbb{F}_2^n$. -/
abbrev 𝔽₂ (n : ℕ) := 𝔽 2 n

open Asymptotics Filter
open scoped Pointwise

namespace Green32

open Polynomial

/--
A set $A$ has a gap of length $L$ if there exists $x$ such that $x, x+1, \dots, x+L-1$ are all not
in $A$.
-/
def HasGap {p : ℕ} (A : Finset (ZMod p)) (L : ℕ) : Prop :=
  ∃ x : ZMod p, ∀ (i : ℕ), i < L → x + (i : ZMod p) ∉ A

section Redei

variable {p : ℕ} [hp : Fact p.Prime]

/-- In `𝔽_p[X]`, a polynomial of degree `1 ≤ s < p` has derivative of degree `s - 1` with leading
coefficient `s · lc`. -/
lemma derivative_natDegree_lc {P : (ZMod p)[X]} (h1 : 1 ≤ P.natDegree) (hlt : P.natDegree < p) :
    (derivative P).natDegree = P.natDegree - 1 ∧
      (derivative P).leadingCoeff = P.leadingCoeff * (P.natDegree : ZMod p) := by
  have hP : P ≠ 0 := by rintro rfl; simp at h1
  have hs : (P.natDegree : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hcoeff : (derivative P).coeff (P.natDegree - 1) = P.leadingCoeff * (P.natDegree : ZMod p) := by
    rw [coeff_derivative, Nat.sub_add_cancel h1, leadingCoeff]
    congr 1
    rw [← Nat.cast_add_one, Nat.sub_add_cancel h1]
  have hne : (derivative P).coeff (P.natDegree - 1) ≠ 0 := by
    rw [hcoeff]; exact mul_ne_zero (leadingCoeff_ne_zero.mpr hP) hs
  have hdeg : (derivative P).natDegree = P.natDegree - 1 :=
    le_antisymm (natDegree_derivative_le P) (le_natDegree_of_ne_zero hne)
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg, hcoeff]

lemma derivative_ne_zero_of {P : (ZMod p)[X]} (h1 : 1 ≤ P.natDegree) (hlt : P.natDegree < p) :
    derivative P ≠ 0 := by
  intro h
  have hP : P ≠ 0 := by rintro rfl; simp at h1
  have := (derivative_natDegree_lc h1 hlt).2
  rw [h, leadingCoeff_zero] at this
  have hs : (P.natDegree : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hP) hs this.symm

/-- If `v u' = v' u` with `u, v ≠ 0` of degree `< p`, then `deg v = deg u`. -/
lemma natDegree_eq_of_wronskian {v u : (ZMod p)[X]} (hv : v ≠ 0) (hu : u ≠ 0)
    (hvp : v.natDegree < p) (hup : u.natDegree < p)
    (hW : v * derivative u = derivative v * u) : v.natDegree = u.natDegree := by
  rcases Nat.eq_zero_or_pos v.natDegree with hs | hs <;>
    rcases Nat.eq_zero_or_pos u.natDegree with hr | hr
  · omega
  · -- `v` constant, so `v' = 0` and `v u' = 0`
    exfalso
    have hv' : derivative v = 0 := by rw [eq_C_of_natDegree_eq_zero hs, derivative_C]
    rw [hv', zero_mul] at hW
    rcases mul_eq_zero.mp hW with h | h
    · exact hv h
    · exact derivative_ne_zero_of hr hup h
  · exfalso
    have hu' : derivative u = 0 := by rw [eq_C_of_natDegree_eq_zero hr, derivative_C]
    rw [hu', mul_zero] at hW
    rcases mul_eq_zero.mp hW.symm with h | h
    · exact derivative_ne_zero_of hs hvp h
    · exact hu h
  · obtain ⟨hdu, hlu⟩ := derivative_natDegree_lc hr hup
    obtain ⟨hdv, hlv⟩ := derivative_natDegree_lc hs hvp
    have e1 := coeff_mul_degree_add_degree v (derivative u)
    have e2 := coeff_mul_degree_add_degree (derivative v) u
    rw [hdu] at e1
    rw [hdv] at e2
    have hidx : v.natDegree + (u.natDegree - 1) = v.natDegree - 1 + u.natDegree := by omega
    rw [hidx, hW, e2, hlu, hlv] at e1
    have hlv0 := leadingCoeff_ne_zero.mpr hv
    have hlu0 := leadingCoeff_ne_zero.mpr hu
    have key : (u.natDegree : ZMod p) = v.natDegree := by
      have : v.leadingCoeff * u.leadingCoeff * ((u.natDegree : ZMod p) - v.natDegree) = 0 := by
        linear_combination -e1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (mul_ne_zero hlv0 hlu0)
      · exact sub_eq_zero.mp h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hup, Nat.mod_eq_of_lt hvp] at key
    exact key.symm

/-- The Wronskian descent: if `v u' = v' u` with `u ≠ 0` and both of degree `< p`, then `v` is a
constant multiple of `u`. -/
lemma eq_C_mul_of_wronskian (N : ℕ) : ∀ v u : (ZMod p)[X], v.natDegree < N → u ≠ 0 →
    u.natDegree < p → v.natDegree < p → v * derivative u = derivative v * u →
    ∃ c, v = C c * u := by
  induction N with
  | zero => intro v u h; omega
  | succ N ih =>
    intro v u hN hu hup hvp hW
    by_cases hv0 : v = 0
    · exact ⟨0, by simp [hv0]⟩
    have hdeg := natDegree_eq_of_wronskian hv0 hu hvp hup hW
    have hlu0 := leadingCoeff_ne_zero.mpr hu
    have hlv0 := leadingCoeff_ne_zero.mpr hv0
    set c := v.leadingCoeff / u.leadingCoeff with hc
    have hc0 : c ≠ 0 := div_ne_zero hlv0 hlu0
    set w := v - C c * u with hw
    have hwW : w * derivative u = derivative w * u := by
      rw [hw, derivative_sub, derivative_C_mul]
      linear_combination hW
    by_cases hw0 : w = 0
    · exact ⟨c, sub_eq_zero.mp hw0⟩
    have hdeg' : (C c * u).degree = v.degree := by
      rw [degree_C_mul hc0, degree_eq_natDegree hu, degree_eq_natDegree hv0, hdeg]
    have hlc : v.leadingCoeff = (C c * u).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hlu0]
    have hlt : w.degree < v.degree := degree_sub_lt_left hdeg'.symm hv0 hlc
    have hwlt : w.natDegree < v.natDegree := natDegree_lt_natDegree hw0 hlt
    obtain ⟨c', hc'⟩ := ih w u (by omega) hu hup (by omega) hwW
    refine ⟨c + c', ?_⟩
    have : v = w + C c * u := by rw [hw]; ring
    rw [this, hc', C_add]; ring

end Redei

section Shakan

variable {p : ℕ} [hp : Fact p.Prime]

open Finset

/-- The product `∏_{a ∈ A, j < L} (X - (a + j d))`. -/
noncomputable def Fd (A : Finset (ZMod p)) (L : ℕ) (d : ZMod p) : (ZMod p)[X] :=
  ∏ q ∈ A ×ˢ range L, (X - C (q.1 + (q.2 : ZMod p) * d))

/-- The elementary symmetric polynomials of the roots of `Fd`, as polynomials in `d`. -/
noncomputable def Pd (A : Finset (ZMod p)) (L : ℕ) (i : ℕ) : (ZMod p)[X] :=
  ∑ t ∈ (A ×ˢ range L).powersetCard i, ∏ q ∈ t, (C q.1 + C (q.2 : ZMod p) * X)

lemma Fd_eq_multiset (A : Finset (ZMod p)) (L : ℕ) (d : ZMod p) :
    Fd A L d = (((A ×ˢ range L).val.map fun q => q.1 + (q.2 : ZMod p) * d).map
      fun z => X - C z).prod := by
  rw [Fd, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

lemma Fd_coeff (A : Finset (ZMod p)) (L : ℕ) (d : ZMod p) {t : ℕ} (ht : t ≤ (A ×ˢ range L).card) :
    (Fd A L d).coeff t =
      (-1) ^ ((A ×ˢ range L).card - t) * (Pd A L ((A ×ˢ range L).card - t)).eval d := by
  rw [Fd_eq_multiset, Multiset.prod_X_sub_C_coeff _ (by simpa using ht), Multiset.card_map,
    Finset.esymm_map_val, Pd, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp

lemma linear_natDegree_le (a b : ZMod p) : (C a + C b * X).natDegree ≤ 1 := by
  compute_degree

lemma Pd_natDegree (A : Finset (ZMod p)) (L i : ℕ) : (Pd A L i).natDegree ≤ i := by
  apply natDegree_sum_le_of_forall_le
  intro s hs
  rw [Finset.mem_powersetCard] at hs
  have h1 := natDegree_prod_le s fun q : ZMod p × ℕ => C q.1 + C (q.2 : ZMod p) * X
  have h2 : ∑ q ∈ s, (C q.1 + C (q.2 : ZMod p) * X).natDegree ≤ ∑ _q ∈ s, 1 :=
    Finset.sum_le_sum fun q _ => linear_natDegree_le q.1 _
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hs.2] at h2
  exact h1.trans h2

lemma Fd_monic (A : Finset (ZMod p)) (L : ℕ) (d : ZMod p) : (Fd A L d).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma Fd_natDegree (A : Finset (ZMod p)) (L : ℕ) (d : ZMod p) :
    (Fd A L d).natDegree = (A ×ˢ range L).card :=
  natDegree_finsetProd_X_sub_C_eq_card _ _

/-- For `d ≠ 0`, covering forces the coefficients of `Fd d` at `t ∈ [r+2, p)` to vanish. -/
lemma Fd_coeff_eq_zero_of_cover (A : Finset (ZMod p)) (L : ℕ) (d : ZMod p)
    (hcov : ∀ y : ZMod p, ∃ q ∈ A ×ˢ range L, y = q.1 + (q.2 : ZMod p) * d)
    {r t : ℕ} (hn : (A ×ˢ range L).card = p + r) (hrt : r + 2 ≤ t) (htp : t < p) :
    (Fd A L d).coeff t = 0 := by
  have hp1 : 1 < p := hp.out.one_lt
  set F := Fd A L d with hF
  have heval : ∀ x, F.eval x = 0 := by
    intro x
    obtain ⟨q, hq, hx⟩ := hcov x
    rw [hF, Fd, eval_prod]
    exact Finset.prod_eq_zero hq (by simp [hx])
  set g : (ZMod p)[X] := X ^ p - X with hg
  have hgm : g.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp1)
  have hgdeg : g.natDegree = p := by
    rw [hg, natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp1]
  have hR : F %ₘ g = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Finset.univ
    · intro x _
      have h := modByMonic_add_div F g
      have hgx : g.eval x = 0 := by simp [hg, ZMod.pow_card]
      have := congrArg (eval x) h
      rw [eval_add, eval_mul, hgx, zero_mul, add_zero, heval] at this
      exact this
    · rw [Finset.card_univ, ZMod.card]
      by_cases h0 : F %ₘ g = 0
      · rw [h0, natDegree_zero]; omega
      · have := natDegree_lt_natDegree h0 (degree_modByMonic_lt F hgm)
        omega
  set Q := F /ₘ g with hQ
  have hFQ : F = g * Q := by
    have h := modByMonic_add_div F g
    rw [hR, zero_add] at h
    exact h.symm
  have hF0 : F ≠ 0 := (Fd_monic A L d).ne_zero
  have hQ0 : Q ≠ 0 := by rintro h; rw [h, mul_zero] at hFQ; exact hF0 hFQ
  have hQdeg : Q.natDegree = r := by
    have := hgm.natDegree_mul' hQ0
    rw [← hFQ, hgdeg, hF, Fd_natDegree, hn] at this
    omega
  rw [hFQ, hg, sub_mul, coeff_sub, coeff_X_pow_mul']
  simp only [show ¬ p ≤ t by omega, ↓reduceIte, zero_sub, neg_eq_zero]
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [coeff_X_mul]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Interpolation in `d`: if the covering holds for every `d ≠ 0`, then the coefficients of
`Fd 0 = f_A^L` at `t ∈ [r+2, p)` vanish. -/
lemma Fd0_coeff_eq_zero (A : Finset (ZMod p)) (L : ℕ)
    (hcov : ∀ d : ZMod p, d ≠ 0 → ∀ y : ZMod p, ∃ q ∈ A ×ˢ range L, y = q.1 + (q.2 : ZMod p) * d)
    {r t : ℕ} (hn : (A ×ˢ range L).card = p + r) (hrt : r + 2 ≤ t) (htp : t < p) :
    (Fd A L 0).coeff t = 0 := by
  set n := (A ×ˢ range L).card with hndef
  have htn : t ≤ n := by omega
  have hP : Pd A L (n - t) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (Finset.univ.erase 0)
    · intro d hd
      have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
      have h := Fd_coeff A L d htn
      rw [Fd_coeff_eq_zero_of_cover A L d (hcov d hd0) hn hrt htp] at h
      rcases mul_eq_zero.mp h.symm with h' | h'
      · exact absurd h' (pow_ne_zero _ (by norm_num))
      · exact h'
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      have := Pd_natDegree A L (n - t)
      omega
  rw [Fd_coeff A L 0 htn, hP, eval_zero, mul_zero]

lemma Fd_zero_eq_pow (A : Finset (ZMod p)) (L : ℕ) :
    Fd A L 0 = (∏ a ∈ A, (X - C a)) ^ L := by
  rw [Fd, Finset.prod_product, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp

lemma count_roots_Fd_zero_le (A : Finset (ZMod p)) (L : ℕ) (x : ZMod p) :
    (Fd A L 0).roots.count x ≤ L := by
  classical
  rw [Fd_eq_multiset, roots_multiset_prod_X_sub_C, Multiset.count_map]
  have : Multiset.filter (fun q : ZMod p × ℕ => x = q.1 + (q.2 : ZMod p) * 0) (A ×ˢ range L).val
      = ((A ×ˢ range L).filter fun q => x = q.1 + (q.2 : ZMod p) * 0).val := rfl
  rw [this, Finset.card_val]
  calc ((A ×ˢ range L).filter fun q => x = q.1 + (q.2 : ZMod p) * 0).card
      ≤ (({x} : Finset (ZMod p)) ×ˢ range L).card := by
        apply Finset.card_le_card
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, mul_zero, add_zero] at hq
        rw [Finset.mem_product, Finset.mem_singleton]
        exact ⟨hq.2.symm, hq.1.2⟩
    _ = L := by simp

/-- **Shakan's theorem, core.** If `A + d·{0,…,L-1} = 𝔽_p` for every `d ≠ 0`, with `|A| = k ≥ 2`
and `L ≥ 1`, then `k L + 2k > 2p`. -/
theorem shakan_core (A : Finset (ZMod p)) (hk : 2 ≤ A.card) (L : ℕ) (hL : 1 ≤ L)
    (hLk : A.card * L + 2 * A.card ≤ 2 * p)
    (hcov : ∀ d : ZMod p, d ≠ 0 → ∀ y : ZMod p, ∃ q ∈ A ×ˢ range L, y = q.1 + (q.2 : ZMod p) * d) :
    False := by
  classical
  set k := A.card with hkdef
  have hcard : (A ×ˢ range L).card = k * L := by rw [Finset.card_product, Finset.card_range]
  -- `kL ≥ p`
  have hnp : p ≤ k * L := by
    rw [← hcard]
    calc p = (Finset.univ : Finset (ZMod p)).card := by rw [Finset.card_univ, ZMod.card]
      _ ≤ ((A ×ˢ range L).image fun q => q.1 + (q.2 : ZMod p) * 1).card := by
          apply Finset.card_le_card
          intro y _
          obtain ⟨q, hq, hy⟩ := hcov 1 one_ne_zero y
          exact Finset.mem_image.mpr ⟨q, hq, hy.symm⟩
      _ ≤ _ := Finset.card_image_le
  set r := k * L - p with hr
  have hn : (A ×ˢ range L).card = p + r := by omega
  have hkL2 : 2 * L ≤ k * L := Nat.mul_le_mul_right _ hk
  have hrp : r + 4 ≤ p := by omega
  set h := Fd A L 0 with hh
  have hhm : h.Monic := Fd_monic A L 0
  have hh0 : h ≠ 0 := hhm.ne_zero
  have hhdeg : h.natDegree = p + r := by rw [hh, Fd_natDegree, hn]
  have hkey : ∀ t, r + 2 ≤ t → t < p → h.coeff t = 0 :=
    fun t h1 h2 => Fd0_coeff_eq_zero A L hcov hn h1 h2
  -- split `h = X^p u + v`
  set u : (ZMod p)[X] := ∑ i ∈ range (r + 1), C (h.coeff (p + i)) * X ^ i with hu
  set v : (ZMod p)[X] := ∑ i ∈ range p, C (h.coeff i) * X ^ i with hv
  have hsplit : h = X ^ p * u + v := by
    ext t
    rw [coeff_add, coeff_X_pow_mul', hu, hv, finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    by_cases h1 : p ≤ t
    · have h4 : ¬ t < p := by omega
      simp only [h1, h4, ↓reduceIte, add_zero]
      by_cases h2 : t - p < r + 1
      · simp only [h2, ↓reduceIte]; congr 1; omega
      · simp only [h2, ↓reduceIte]; exact coeff_eq_zero_of_natDegree_lt (by omega)
    · simp [h1, show t < p by omega]
  have hudeg : u.natDegree ≤ r :=
    natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_C_mul_X_pow_le _ _).trans (by simp at hi; omega)
  have hu0 : u ≠ 0 := by
    intro h0
    have : u.coeff r = 1 := by
      rw [hu, finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      simp only [Finset.sum_ite_eq, Finset.mem_range, show r < r + 1 by omega, ↓reduceIte]
      rw [← hhdeg]
      exact hhm.coeff_natDegree
    rw [h0, coeff_zero] at this
    exact zero_ne_one this
  have hvdeg : v.natDegree ≤ r + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hv, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h1
    · simp at h1; exact hkey N (by exact_mod_cast hN) h1
    · rfl
  -- derivative
  have hder : derivative h = X ^ p * derivative u + derivative v := by
    rw [hsplit, derivative_add, derivative_mul, derivative_X_pow]
    simp
  set W := v * derivative u - derivative v * u with hW
  have hWid : h * derivative u - derivative h * u = W := by
    rw [hder, hW]
    nth_rewrite 1 [hsplit]
    ring
  set f : (ZMod p)[X] := ∏ a ∈ A, (X - C a) with hf
  have hhf : h = f ^ L := Fd_zero_eq_pow A L
  have hdvd : f ^ (L - 1) ∣ W := by
    rw [← hWid]
    apply dvd_sub
    · apply dvd_mul_of_dvd_left
      rw [hhf]; exact pow_dvd_pow f (Nat.sub_le L 1)
    · apply dvd_mul_of_dvd_left
      rw [hhf, derivative_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hfdeg : f.natDegree = k := natDegree_finsetProd_X_sub_C_eq_card A id
  have hfm : f.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  by_cases hW0 : W = 0
  · -- degenerate case: `v = c u`, so `h = (X + c)^p u` has a root of multiplicity `≥ p`
    have hWr : v * derivative u = derivative v * u := sub_eq_zero.mp (hW ▸ hW0)
    obtain ⟨c, hc⟩ := eq_C_mul_of_wronskian (v.natDegree + 1) v u (by omega) hu0
      (by omega) (by omega) hWr
    have hfrob : (X - C (-c)) ^ p = X ^ p + C c := by
      rw [map_neg, sub_neg_eq_add, add_pow_char, ← C_pow, ZMod.pow_card]
    have hdv : (X - C (-c)) ^ p ∣ h := by
      rw [hfrob, hsplit, hc]
      exact ⟨u, by ring⟩
    have hmult := (le_rootMultiplicity_iff hh0).mpr hdv
    rw [← count_roots] at hmult
    have := count_roots_Fd_zero_le A L (-c)
    rw [← hh] at this
    omega
  · -- main case: `k (L-1) ≤ deg W ≤ 2r + 1`
    have h1 : (f ^ (L - 1)).natDegree ≤ W.natDegree := natDegree_le_of_dvd hdvd hW0
    rw [hfm.natDegree_pow, hfdeg] at h1
    have h2 : W.natDegree ≤ 2 * r + 1 := by
      rw [hW]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        have := natDegree_derivative_le u
        omega
      · refine natDegree_mul_le.trans ?_
        have := natDegree_derivative_le v
        omega
    have h3 : (L - 1) * k + k = k * L := by
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    omega

end Shakan

section Statements

open Finset

lemma HasGap.mono {p : ℕ} {A : Finset (ZMod p)} {L L' : ℕ} (h : HasGap A L) (hL : L' ≤ L) :
    HasGap A L' := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, fun i hi => hx i (by omega)⟩

open scoped Pointwise in
/-- If no dilate of `A` has a gap of length `L`, then `A + d·{0,…,L-1} = 𝔽_p` for all `d ≠ 0`. -/
lemma cover_of_no_gap {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (L : ℕ)
    (hno : ∀ c : (ZMod p)ˣ, ¬ HasGap (c • A) L) :
    ∀ d : ZMod p, d ≠ 0 → ∀ y : ZMod p, ∃ q ∈ A ×ˢ range L, y = q.1 + (q.2 : ZMod p) * d := by
  intro d hd y
  have hd' : -d⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hd)
  have h := hno (Units.mk0 _ hd')
  simp only [HasGap, not_exists, not_forall, not_not] at h
  obtain ⟨i, hi, hmem⟩ := h (-d⁻¹ * y)
  rw [Finset.mem_smul_finset] at hmem
  obtain ⟨a, ha, hax⟩ := hmem
  rw [Units.smul_def, Units.val_mk0, smul_eq_mul] at hax
  refine ⟨(a, i), Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr hi⟩, ?_⟩
  have : a = y - (i : ZMod p) * d := by
    have := congrArg (fun z => -d * z) hax
    field_simp at this
    linear_combination this
  simp only
  rw [this]; ring

end Statements

/-- [Sh20, Theorem 1] implies a gap of at least $\lfloor 2p/|A| - 2 \rfloor$. -/
theorem green_32.variants.sh20_general :
    ∀ (p : ℕ), p.Prime → -- Theorem 1 is for any prime p, not just asymptotically
      ∀ A : Finset (ZMod p), 1 < A.card →
      ∃ c : (ZMod p)ˣ, HasGap (c • A) ⌊2 * (p : ℝ) / A.card - 2⌋₊ := by
  intro p hp A hA
  have := Fact.mk hp
  by_contra hno
  push Not at hno
  set L := ⌊2 * (p : ℝ) / A.card - 2⌋₊ with hL
  rcases Nat.eq_zero_or_pos L with hL0 | hL1
  · exact hno 1 (by rw [hL0]; exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩)
  · have hk0 : (0 : ℝ) < A.card := by exact_mod_cast (by omega : 0 < A.card)
    have ha : 1 ≤ 2 * (p : ℝ) / A.card - 2 := Nat.floor_pos.mp hL1
    have hLr : (L : ℝ) ≤ 2 * p / A.card - 2 := Nat.floor_le (by linarith)
    have hLk : A.card * L + 2 * A.card ≤ 2 * p := by
      have h1 : (L : ℝ) + 2 ≤ 2 * p / A.card := by linarith
      rw [le_div_iff₀ hk0] at h1
      have h2 : (A.card : ℝ) * L + 2 * A.card ≤ 2 * p := by linarith
      exact_mod_cast h2
    exact shakan_core A hA L hL1 hLk (cover_of_no_gap A L hno)

/--
[Sh20] has used the polynomial method to show that this is true with 100 replaced by 2 [Gr24].

Note: More precisely [Sh20, Theorem 1] implies a gap of at least $\lfloor 2p/|A| - 2 \rfloor$.
For a set $A$ of size $\lfloor \sqrt{p} \rfloor$, this guarantees a gap of at least
$\lfloor 2\sqrt{p} \rfloor - 2$.
-/
theorem green_32.variants.sh20_sqrt :
    ∀ᶠ p in atTop, p.Prime →
      ∀ A : Finset (ZMod p), A.card = ⌊Real.sqrt p⌋₊ →
      ∃ c : (ZMod p)ˣ, HasGap (c • A) (⌊2 * Real.sqrt p⌋₊ - 2) := by
  filter_upwards [eventually_ge_atTop 4] with p hp4 hp A hA
  have hp4' : (4 : ℝ) ≤ p := by exact_mod_cast hp4
  have hs2 : (2 : ℝ) ≤ Real.sqrt p := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hp4'
  have hk2 : 2 ≤ A.card := by rw [hA]; exact Nat.le_floor (by exact_mod_cast hs2)
  obtain ⟨c, hc⟩ := green_32.variants.sh20_general p hp A (by omega)
  refine ⟨c, hc.mono ?_⟩
  have hkle : (A.card : ℝ) ≤ Real.sqrt p := by rw [hA]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have hk0 : (0 : ℝ) < A.card := by exact_mod_cast (by omega : 0 < A.card)
  have hsq : Real.sqrt (p : ℝ) * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have key : 2 * Real.sqrt (p : ℝ) - 2 ≤ 2 * p / A.card - 2 := by
    have : 2 * Real.sqrt (p : ℝ) ≤ 2 * p / A.card := by
      rw [le_div_iff₀ hk0]; nlinarith [Real.sqrt_nonneg (p : ℝ)]
    linarith
  calc ⌊2 * Real.sqrt p⌋₊ - 2 = ⌊2 * Real.sqrt p - 2⌋₊ := (Nat.floor_sub_ofNat _ 2).symm
    _ ≤ _ := Nat.floor_le_floor key

/--
A set $A$ has a coset hole of size $L$ if there exists a subspace $W$ and a vector $v$ such that
the affine space $v + W$ has size at least $L$ and is disjoint from $A$.
-/
def HasCosetHole {n : ℕ} (A : Finset (𝔽₂ n)) (L : ℕ) : Prop :=
  ∃ W : Submodule (ZMod 2) (𝔽₂ n), ∃ v : 𝔽₂ n,
    L ≤ Nat.card W ∧ ∀ w : W, v + (w : 𝔽₂ n) ∉ A

open Module in
/-- Core of the finite-field variant: if `|A| ≤ 2^m K` with `K < n - m`, then the complement of
`A` contains a coset of size at least `2^(n-m-1)`. -/
theorem hasCosetHole_of_card_le {n m K : ℕ} (hm : m ≤ n) (hK : K < n - m)
    (A : Finset (𝔽₂ n)) (hA : A.card ≤ 2 ^ m * K) : HasCosetHole A (2 ^ (n - m - 1)) := by
  classical
  -- projection onto the first `m` coordinates
  let π : 𝔽₂ n →ₗ[ZMod 2] (Fin m → ZMod 2) := LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castLE hm)
  have hπ : Function.Surjective π :=
    LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castLE_injective hm)
  -- pigeonhole: some fibre has at most `K` points
  obtain ⟨c, -, hc⟩ : ∃ c ∈ (Finset.univ : Finset (Fin m → ZMod 2)),
      (A.filter fun a => π a = c).card ≤ K := by
    apply Finset.exists_card_fiber_le_of_card_le_mul Finset.univ_nonempty
    simpa [Finset.card_univ, ZMod.card] using hA
  set B := A.filter fun a => π a = c with hB
  obtain ⟨x0, hx0⟩ := hπ c
  obtain ⟨U, hU⟩ : ∃ U, U = LinearMap.ker π := ⟨_, rfl⟩
  set S : Submodule (ZMod 2) (𝔽₂ n) :=
    Submodule.span (ZMod 2) ((B.image fun b => b - x0 : Finset (𝔽₂ n)) : Set (𝔽₂ n)) with hS
  have hSU : S ≤ U := by
    rw [hS, Submodule.span_le]
    intro y hy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hB, Finset.mem_filter] at hy
    obtain ⟨b, ⟨-, hb⟩, rfl⟩ := hy
    rw [hU, SetLike.mem_coe, LinearMap.mem_ker, map_sub, hb, hx0, sub_self]
  have hSrank : finrank (ZMod 2) S ≤ K := by
    calc finrank (ZMod 2) S ≤ (B.image fun b => b - x0).card := finrank_span_finset_le_card _
      _ ≤ B.card := Finset.card_image_le
      _ ≤ K := hc
  have hUrank : finrank (ZMod 2) U = n - m := by
    rw [hU]
    have h1 := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h1
    omega
  have hSlt : S < U := by
    refine lt_of_le_of_ne hSU fun h => ?_
    have : finrank (ZMod 2) S = finrank (ZMod 2) U := by rw [h]
    omega
  obtain ⟨u, huU, huS⟩ := IsConcreteLE.exists_of_lt hSlt
  obtain ⟨f, hfu, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem huS inferInstance
  set W := U ⊓ LinearMap.ker f with hW
  refine ⟨W, x0 + u, ?_, ?_⟩
  · -- `dim W ≥ n - m - 1`
    have hker : n - 1 ≤ finrank (ZMod 2) (LinearMap.ker f) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker f
      have h2 : finrank (ZMod 2) (LinearMap.range f) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range f)
      rw [Module.finrank_fin_fun] at h1
      omega
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker f)
    have h4 : finrank (ZMod 2) ↥(U ⊔ LinearMap.ker f) ≤ n := by
      simpa using Submodule.finrank_le (U ⊔ LinearMap.ker f)
    have hWr : n - m - 1 ≤ finrank (ZMod 2) W := by rw [hW]; omega
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact Nat.pow_le_pow_right (by norm_num) hWr
  · rintro ⟨w, hwW⟩ hmem
    obtain ⟨hwU, hwf⟩ := Submodule.mem_inf.mp hwW
    have hwU' : π w = 0 := by rw [hU] at hwU; exact hwU
    have huU' : π u = 0 := by rw [hU] at huU; exact huU
    have hwf' : f w = 0 := hwf
    have hBmem : x0 + u + w ∈ B := by
      rw [hB, Finset.mem_filter]
      refine ⟨hmem, ?_⟩
      simp [map_add, hx0, hwU', huU']
    have hSmem : u + w ∈ S := by
      apply Submodule.subset_span
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨_, hBmem, by abel⟩
    have : f (u + w) = 0 := by
      have : f (u + w) ∈ S.map f := Submodule.mem_map_of_mem hSmem
      rw [hfS] at this
      exact (Submodule.mem_bot (ZMod 2)).mp this
    rw [map_add, hwf', add_zero] at this
    exact hfu this


/--
Tom Sanders' finite field variant [Gr24].
If $N = 2^n$ and $A$ is a subset of size $\lfloor \sqrt{N} \rfloor$, then $A^c$ contains a coset of
size at least $100\sqrt{N}$ for sufficiently large $n$.
-/
theorem green_32.variants.finite_field :
    ∀ᶠ n in atTop,
      ∀ A : Finset (𝔽₂ n), A.card = ⌊Real.sqrt (2^n : ℝ)⌋₊ →
      HasCosetHole A ⌊100 * Real.sqrt (2^n : ℝ)⌋₊ := by
  filter_upwards [eventually_ge_atTop 2100] with n hn A hA
  set k := n / 2 with hkdef
  have hk : 1050 ≤ k := by omega
  have hsq : Real.sqrt (2 ^ n : ℝ) ≤ 2 ^ (k + 1) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq0 : 0 ≤ Real.sqrt (2 ^ n : ℝ) := Real.sqrt_nonneg _
  have hcard : A.card ≤ 2 ^ (k - 9) * (n - (k - 9) - 1) := by
    rw [hA]
    have h1 : ⌊Real.sqrt (2 ^ n : ℝ)⌋₊ ≤ 2 ^ (k + 1) :=
      Nat.floor_le_of_le (by exact_mod_cast hsq)
    have h2 : (2 : ℕ) ^ (k + 1) = 2 ^ (k - 9) * 2 ^ 10 := by
      rw [← pow_add]; congr 1; omega
    calc _ ≤ 2 ^ (k + 1) := h1
      _ = 2 ^ (k - 9) * 2 ^ 10 := h2
      _ ≤ _ := Nat.mul_le_mul_left _ (by norm_num; omega)
  obtain ⟨W, v, hW, hv⟩ :=
    hasCosetHole_of_card_le (m := k - 9) (K := n - (k - 9) - 1) (by omega) (by omega) A hcard
  refine ⟨W, v, le_trans ?_ hW, hv⟩
  apply Nat.floor_le_of_le
  calc 100 * Real.sqrt (2 ^ n : ℝ) ≤ 128 * 2 ^ (k + 1) := by nlinarith
    _ = 2 ^ (k + 8) := by ring
    _ ≤ ((2 ^ (n - (k - 9) - 1) : ℕ) : ℝ) := by
      push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)

end Green32
