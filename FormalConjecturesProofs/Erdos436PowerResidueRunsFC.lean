/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 436: Runs of Consecutive Power Residues

Formalization of solved theorems from Erdős Problem 436 concerning `Λ(k, m)`, the limit superior
over primes `p` of the least `r ≥ 1` such that `r, r + 1, ..., r + m - 1` are all `k`-th power
residues modulo `p`:

- `erdos_436.parts.i`: `∀ k ≥ 2, runLimsup k 2 < ⊤` (Hildebrand 1991; combinatorial proof via a
  divisibility-constrained Schur/Ramsey theorem).
- `erdos_436.variants.two_two`: `runLimsup 2 2 = 9` (Lehmer & Lehmer 1962).
- `erdos_436.variants.even_three`: `∀ k ≥ 2, Even k → runLimsup k 3 = ⊤` (Lehmer & Lehmer 1962).
- `erdos_436.variants.ge_four`: `∀ k ≥ 2, ∀ l ≥ 4, runLimsup k l = ⊤` (Graham 1964).
- `erdos_436.variants.three_two`: `runLimsup 3 2 = 77` (Dunton 1965).
-/

open Filter

namespace Erdos436

/-- `IsPowerResidue k p a` means that $a$ is a $k$th power residue modulo $p$, that is,
$p \nmid a$ and $a \equiv x^k \pmod{p}$ for some $x$. -/
def IsPowerResidue (k p a : ℕ) : Prop :=
  (a : ZMod p) ≠ 0 ∧ ∃ x : ZMod p, x ^ k = a

/-- `r k m p` is the least $r \geq 1$ such that $r, r + 1, \ldots, r + m - 1$ are all $k$th
power residues modulo $p$, or `⊤` if there is no such $r$. -/
noncomputable def r (k m p : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ ∀ i < m, IsPowerResidue k p (n + i)), (n : ℕ∞)

/-- $\Lambda(k, m) = \limsup_{p \to \infty} r(k, m, p)$, where $p$ runs over the primes. -/
noncomputable def runLimsup (k m : ℕ) : ℕ∞ :=
  limsup (r k m) (atTop ⊓ 𝓟 {p | p.Prime})

/-! ### Shared basic helpers for `IsPowerResidue`, `r`, and `runLimsup` -/

private lemma primeFilter_neBot : (atTop ⊓ 𝓟 {p : ℕ | p.Prime}).NeBot := by
  rw [inf_principal_neBot_iff]
  intro s hs
  rw [mem_atTop_sets] at hs
  obtain ⟨N, hN⟩ := hs
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  exact ⟨p, hN p hpN, hp⟩

private lemma r_le_of_run {k m p n : ℕ} (hn : 1 ≤ n)
    (hrun : ∀ i < m, IsPowerResidue k p (n + i)) : r k m p ≤ n :=
  iInf₂_le n ⟨hn, hrun⟩

private lemma le_r_of_no_run {k m p B : ℕ}
    (hno : ∀ n, 1 ≤ n → n < B → ¬ ∀ i < m, IsPowerResidue k p (n + i)) :
    (B : ℕ∞) ≤ r k m p := by
  refine le_iInf₂ ?_
  rintro n ⟨hn, hrun⟩
  have : B ≤ n := by
    by_contra hlt
    exact hno n hn (Nat.lt_of_not_ge hlt) hrun
  exact_mod_cast this

private lemma r_mono_right {k m₁ m₂ p : ℕ} (hm : m₁ ≤ m₂) : r k m₁ p ≤ r k m₂ p := by
  refine le_iInf₂ ?_
  rintro n ⟨hn, hrun⟩
  exact iInf₂_le n ⟨hn, fun i hi => hrun i (lt_of_lt_of_le hi hm)⟩

private lemma isPowerResidue_of_dvd {k₁ k₂ p a : ℕ} (hdvd : k₁ ∣ k₂)
    (h : IsPowerResidue k₂ p a) : IsPowerResidue k₁ p a := by
  obtain ⟨h0, x, hx⟩ := h
  obtain ⟨t, rfl⟩ := hdvd
  exact ⟨h0, x ^ t, by rw [← pow_mul, mul_comm, hx]⟩

private lemma r_mono_dvd_left {k₁ k₂ m p : ℕ} (hdvd : k₁ ∣ k₂) : r k₁ m p ≤ r k₂ m p := by
  refine le_iInf₂ ?_
  rintro n ⟨hn, hrun⟩
  exact iInf₂_le n ⟨hn, fun i hi => isPowerResidue_of_dvd hdvd (hrun i hi)⟩

private lemma runLimsup_mono_right {k m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    runLimsup k m₁ ≤ runLimsup k m₂ :=
  limsup_le_limsup (Eventually.of_forall fun p => r_mono_right hm)

private lemma runLimsup_mono_dvd_left {k₁ k₂ m : ℕ} (hdvd : k₁ ∣ k₂) :
    runLimsup k₁ m ≤ runLimsup k₂ m :=
  limsup_le_limsup (Eventually.of_forall fun p => r_mono_dvd_left hdvd)

private lemma runLimsup_le_of_eventually {k m B : ℕ}
    (h : ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → r k m p ≤ B) :
    runLimsup k m ≤ B := by
  obtain ⟨N, hN⟩ := h
  refine limsup_le_of_le (by isBoundedDefault) ?_
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop N] with p hpN hp
  exact hN p hp hpN

private lemma le_runLimsup_of_frequently {k m B : ℕ}
    (h : ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (B : ℕ∞) ≤ r k m p) :
    (B : ℕ∞) ≤ runLimsup k m := by
  have : (atTop ⊓ 𝓟 {p : ℕ | p.Prime}).NeBot := primeFilter_neBot
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [frequently_inf_principal, frequently_atTop]
  intro N
  obtain ⟨p, hNp, hp, hr⟩ := h N
  exact ⟨p, hNp.le, hp, hr⟩

private lemma runLimsup_eq_top_of_forall_frequently {k m : ℕ}
    (h : ∀ B N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (B : ℕ∞) ≤ r k m p) :
    runLimsup k m = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun x hx => ?_
  cases x with
  | top => exact (lt_irrefl _ hx).elim
  | coe B =>
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self B))
      (le_runLimsup_of_frequently (h (B + 1)))

private lemma natCast_ne_zero_of_pos_lt {p a : ℕ} [Fact p.Prime] (ha0 : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact (Nat.not_dvd_of_pos_of_lt ha0 hap) h

/-! ### Part 1: `erdos_436.parts.i` (Hildebrand 1991 via factorial-Ramsey Schur) -/

private def ramseyBound : ℕ → ℕ
  | 0 => 2
  | c + 1 => (c + 1) * (ramseyBound c - 1) + 2

private lemma two_le_ramseyBound : ∀ c, 2 ≤ ramseyBound c
  | 0 => le_rfl
  | c + 1 => by simp [ramseyBound]

private lemma exists_mono_triangle :
    ∀ c (col : ℕ → ℕ → Fin c),
      ∃ i j l, i < j ∧ j < l ∧ l < ramseyBound c ∧
        col i j = col j l ∧ col j l = col i l
  | 0, col => (col 0 1).elim0
  | c + 1, col => by
    let N := ramseyBound (c + 1)
    let M := ramseyBound c
    have hM2 : 2 ≤ M := two_le_ramseyBound c
    let V : Finset ℕ := Finset.Ico 1 N
    have hVcard : V.card = (c + 1) * (M - 1) + 1 := by
      simp [V, N, M, ramseyBound]
    have hmul : (Finset.univ : Finset (Fin (c + 1))).card * (M - 1) < V.card := by
      rw [Finset.card_univ, Fintype.card_fin, hVcard]
      omega
    obtain ⟨a, _, ha⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := fun v => col 0 v) (s := V) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hmul
    let S := V.filter (fun v => col 0 v = a)
    have hScard : M ≤ S.card := by
      change M - 1 < S.card at ha
      omega
    by_cases hhit : ∃ u ∈ S, ∃ v ∈ S, u < v ∧ col u v = a
    · obtain ⟨u, huS, v, hvS, huv, hcuv⟩ := hhit
      have huV : u ∈ V := (Finset.mem_filter.mp huS).1
      have hvV : v ∈ V := (Finset.mem_filter.mp hvS).1
      have h0u : col 0 u = a := (Finset.mem_filter.mp huS).2
      have h0v : col 0 v = a := (Finset.mem_filter.mp hvS).2
      exact ⟨0, u, v, (Finset.mem_Ico.mp huV).1, huv, (Finset.mem_Ico.mp hvV).2,
        h0u.trans hcuv.symm, hcuv.trans h0v.symm⟩
    · push Not at hhit
      let e := S.orderEmbOfFin rfl
      have hne : ∀ i j : Fin M, i < j →
          col (e ⟨i.1, lt_of_lt_of_le i.2 hScard⟩) (e ⟨j.1, lt_of_lt_of_le j.2 hScard⟩) ≠ a := by
        intro i j hij
        have hiS : e ⟨i.1, lt_of_lt_of_le i.2 hScard⟩ ∈ S := S.orderEmbOfFin_mem rfl _
        have hjS : e ⟨j.1, lt_of_lt_of_le j.2 hScard⟩ ∈ S := S.orderEmbOfFin_mem rfl _
        have hlt : e ⟨i.1, lt_of_lt_of_le i.2 hScard⟩ < e ⟨j.1, lt_of_lt_of_le j.2 hScard⟩ :=
          e.strictMono (Fin.mk_lt_mk.mpr hij)
        exact hhit _ hiS _ hjS hlt
      let hcol' : ∀ x : Fin (c + 1), x ≠ a → Fin c := fun x hx =>
        if hlt : x.1 < a.1 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by
          have : x.1 ≠ a.1 := fun heq => hx (Fin.ext heq)
          omega⟩
      have hcol'_inj : ∀ {x y : Fin (c + 1)} (hx : x ≠ a) (hy : y ≠ a),
          hcol' x hx = hcol' y hy → x = y := by
        intro x y hx hy h
        have hxa : x.1 ≠ a.1 := fun heq => hx (Fin.ext heq)
        have hya : y.1 ≠ a.1 := fun heq => hy (Fin.ext heq)
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp only [hcol'] at hv
        split_ifs at hv <;> dsimp only at hv <;> omega
      have hcpos : 0 < c := by
        by_contra hc0
        have hc' : c = 0 := by omega
        have h01 : (⟨0, by omega⟩ : Fin M) < ⟨1, by omega⟩ := by
          show (0 : ℕ) < 1; omega
        have hne01 := hne ⟨0, by omega⟩ ⟨1, by omega⟩ h01
        apply hne01
        apply Fin.ext
        omega
      let col' : ℕ → ℕ → Fin c := fun i j =>
        if h : i < j ∧ j < M then
          hcol' (col (e ⟨i, lt_of_lt_of_le (lt_trans h.1 h.2) hScard⟩)
                     (e ⟨j, lt_of_lt_of_le h.2 hScard⟩))
                (hne ⟨i, lt_trans h.1 h.2⟩ ⟨j, h.2⟩ h.1)
        else ⟨0, hcpos⟩
      obtain ⟨i, j, l, hij, hjl, hlM, h1, h2⟩ := exists_mono_triangle c col'
      have hil : i < l := lt_trans hij hjl
      have hjM : j < M := lt_trans hjl hlM
      have hiM : i < M := lt_trans hij hjM
      have h1' : hcol' (col (e ⟨i, lt_of_lt_of_le hiM hScard⟩) (e ⟨j, lt_of_lt_of_le hjM hScard⟩))
          (hne ⟨i, hiM⟩ ⟨j, hjM⟩ hij) =
        hcol' (col (e ⟨j, lt_of_lt_of_le hjM hScard⟩) (e ⟨l, lt_of_lt_of_le hlM hScard⟩))
          (hne ⟨j, hjM⟩ ⟨l, hlM⟩ hjl) := by
        simpa [col', M, hij, hjM, hjl, hlM] using h1
      have h2' : hcol' (col (e ⟨j, lt_of_lt_of_le hjM hScard⟩) (e ⟨l, lt_of_lt_of_le hlM hScard⟩))
          (hne ⟨j, hjM⟩ ⟨l, hlM⟩ hjl) =
        hcol' (col (e ⟨i, lt_of_lt_of_le hiM hScard⟩) (e ⟨l, lt_of_lt_of_le hlM hScard⟩))
          (hne ⟨i, hiM⟩ ⟨l, hlM⟩ hil) := by
        simpa [col', M, hjl, hlM, hil] using h2
      have hlv : e ⟨l, lt_of_lt_of_le hlM hScard⟩ ∈ V :=
        (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl _)).1
      exact ⟨e ⟨i, lt_of_lt_of_le hiM hScard⟩,
             e ⟨j, lt_of_lt_of_le hjM hScard⟩,
             e ⟨l, lt_of_lt_of_le hlM hScard⟩,
             e.strictMono (Fin.mk_lt_mk.mpr hij),
             e.strictMono (Fin.mk_lt_mk.mpr hjl),
             (Finset.mem_Ico.mp hlv).2,
             hcol'_inj (hne ⟨i, hiM⟩ ⟨j, hjM⟩ hij) (hne ⟨j, hjM⟩ ⟨l, hlM⟩ hjl) h1',
             hcol'_inj (hne ⟨j, hjM⟩ ⟨l, hlM⟩ hjl) (hne ⟨i, hiM⟩ ⟨l, hlM⟩ hil) h2'⟩

private def factSeq : ℕ → ℕ
  | 0 => 0
  | n + 1 => factSeq n + (factSeq n).factorial

private lemma factSeq_strictMono : StrictMono factSeq :=
  strictMono_nat_of_lt_succ fun _ =>
    Nat.lt_add_of_pos_right (Nat.factorial_pos _)

private lemma factSeq_sub_dvd_sub {i j l : ℕ} (hij : i < j) (hjl : j ≤ l) :
    factSeq j - factSeq i ∣ factSeq l - factSeq j := by
  induction l with
  | zero =>
    have : j = 0 := by omega
    subst this
    simp
  | succ l ih =>
    rcases eq_or_lt_of_le hjl with rfl | hlt
    · simp
    · have hjle : j ≤ l := Nat.le_of_lt_succ hlt
      have h1 : factSeq j ≤ factSeq l := factSeq_strictMono.monotone hjle
      have h2 : factSeq (l + 1) - factSeq j =
          (factSeq l - factSeq j) + (factSeq l).factorial := by
        simp only [factSeq]
        omega
      rw [h2]
      refine dvd_add (ih hjle) ?_
      refine Nat.dvd_factorial ?_ ?_
      · have := factSeq_strictMono hij
        omega
      · omega

private lemma card_quotient_pow_range_le {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    Nat.card ((ZMod p)ˣ ⧸ (powMonoidHom (α := (ZMod p)ˣ) k).range) ≤ k := by
  let f : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom k
  have h1 : Nat.card f.range * f.range.index = Nat.card (ZMod p)ˣ :=
    Subgroup.card_mul_index f.range
  have h2 : Nat.card f.ker * Nat.card f.range = Nat.card (ZMod p)ˣ := by
    have hq := QuotientGroup.quotientKerEquivRange f
    have hcard : Nat.card ((ZMod p)ˣ ⧸ f.ker) = Nat.card f.range := Nat.card_congr hq.toEquiv
    rw [← hcard]
    exact Subgroup.card_mul_index f.ker
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  have hidx : f.range.index = Nat.card f.ker := by
    have hmul : Nat.card f.range * f.range.index = Nat.card f.range * Nat.card f.ker := by
      rw [h1, mul_comm, h2]
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  rw [← Subgroup.index_eq_card, hidx]
  have hinj : Function.Injective
      (fun u : f.ker => (⟨(u.1 : ZMod p), by
        rw [Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hk (1 : ZMod p)),
            Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C]
        have hu : u.1 ^ k = 1 := u.2
        have : ((u.1 ^ k : (ZMod p)ˣ) : ZMod p) = 1 := by rw [hu]; rfl
        rw [Units.val_pow_eq_pow_val] at this
        exact sub_eq_zero.mpr this⟩ :
        {x : ZMod p // x ∈ (Polynomial.X ^ k - Polynomial.C (1 : ZMod p)).roots})) := by
    intro u v huv
    apply Subtype.ext
    apply Units.ext
    exact congrArg Subtype.val huv
  calc Nat.card f.ker
      ≤ Nat.card {x : ZMod p // x ∈ (Polynomial.X ^ k - Polynomial.C (1 : ZMod p)).roots} :=
        Nat.card_le_card_of_injective _ hinj
    _ ≤ (Polynomial.X ^ k - Polynomial.C (1 : ZMod p)).roots.toFinset.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset] at hx ⊢
        exact hx
    _ ≤ (Polynomial.X ^ k - Polynomial.C (1 : ZMod p)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (Polynomial.X ^ k - Polynomial.C (1 : ZMod p)).natDegree := Polynomial.card_roots' _
    _ = k := Polynomial.natDegree_X_pow_sub_C

private lemma erdos_436_parts_i_proof : ∀ k ≥ 2, runLimsup k 2 < ⊤ := by
  intro k hk
  let R := ramseyBound k
  let B := factSeq R
  have hle : runLimsup k 2 ≤ B := by
    refine runLimsup_le_of_eventually ⟨B + 1, fun p hp hpB => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    let f : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom k
    let H := f.range
    have hcard : Nat.card ((ZMod p)ˣ ⧸ H) ≤ k :=
      card_quotient_pow_range_le (by omega)
    have hfin : Fintype.card ((ZMod p)ˣ ⧸ H) ≤ k := by
      rwa [← Nat.card_eq_fintype_card]
    let emb : ((ZMod p)ˣ ⧸ H) ↪ Fin k :=
      (Fintype.equivFin ((ZMod p)ˣ ⧸ H)).toEmbedding.trans
        (Fin.castLEOrderEmb hfin).toEmbedding
    let unitOf : ℕ → (ZMod p)ˣ := fun n =>
      if h : (n : ZMod p) ≠ 0 then Units.mk0 (n : ZMod p) h else 1
    let col : ℕ → ℕ → Fin k := fun i j =>
      emb (QuotientGroup.mk (unitOf (factSeq j - factSeq i)))
    obtain ⟨i, j, l, hij, hjl, hlR, h1, h2⟩ := exists_mono_triangle k col
    have hq1 : (QuotientGroup.mk (unitOf (factSeq j - factSeq i)) : (ZMod p)ˣ ⧸ H) =
        QuotientGroup.mk (unitOf (factSeq l - factSeq j)) := emb.injective h1
    have hq2 : (QuotientGroup.mk (unitOf (factSeq l - factSeq j)) : (ZMod p)ˣ ⧸ H) =
        QuotientGroup.mk (unitOf (factSeq l - factSeq i)) := emb.injective h2
    set x := factSeq j - factSeq i
    set y := factSeq l - factSeq j
    have hx_pos : 0 < x := Nat.sub_pos_of_lt (factSeq_strictMono hij)
    have hy_pos : 0 < y := Nat.sub_pos_of_lt (factSeq_strictMono hjl)
    have hxy_eq : x + y = factSeq l - factSeq i := by
      have h1' := factSeq_strictMono hij
      have h2' := factSeq_strictMono hjl
      omega
    have hdvd : x ∣ y := factSeq_sub_dvd_sub hij hjl.le
    obtain ⟨m, hm⟩ := hdvd
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      omega
    have hfl_le_B : factSeq l ≤ B := factSeq_strictMono.monotone (le_of_lt hlR)
    have hfl_lt : factSeq l < p := lt_of_le_of_lt hfl_le_B (by omega)
    have hx_lt : x < p := lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_lt_of_le (factSeq_strictMono hjl) hfl_lt.le)
    have hy_lt : y < p := lt_of_le_of_lt (Nat.sub_le _ _) hfl_lt
    have hxy_lt : x + y < p := by
      rw [hxy_eq]
      exact lt_of_le_of_lt (Nat.sub_le _ _) hfl_lt
    have hm_le_B : m ≤ B := by
      have hm_le_y : m ≤ y := by
        calc m = 1 * m := (one_mul m).symm
          _ ≤ x * m := Nat.mul_le_mul_right m hx_pos
          _ = y := hm.symm
      exact le_trans hm_le_y (le_trans (Nat.sub_le _ _) hfl_le_B)
    have hm1_lt : m + 1 < p := by
      have : m + 1 ≤ x + y := by
        calc m + 1 = 1 * (m + 1) := (one_mul _).symm
          _ ≤ x * (m + 1) := Nat.mul_le_mul_right _ hx_pos
          _ = x + x * m := by ring
          _ = x + y := by rw [hm]
      exact lt_of_le_of_lt this hxy_lt
    have hm_lt : m < p := lt_trans (Nat.lt_succ_self m) hm1_lt
    have hx0 : (x : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hx_pos hx_lt
    have hy0 : (y : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hy_pos hy_lt
    have hxy0 : ((x + y : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) hxy_lt
    have hm0 : (m : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) hm_lt
    have hm10 : ((m + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) hm1_lt
    have hval_unitOf : ∀ {n : ℕ}, (n : ZMod p) ≠ 0 → (unitOf n : ZMod p) = (n : ZMod p) := by
      intro n hn
      simp [unitOf, hn]
    have huy : unitOf y = unitOf x * unitOf m := by
      apply Units.ext
      rw [Units.val_mul, hval_unitOf hy0, hval_unitOf hx0, hval_unitOf hm0, hm, Nat.cast_mul]
    have huxy : unitOf (x + y) = unitOf x * unitOf (m + 1) := by
      apply Units.ext
      rw [Units.val_mul, hval_unitOf hxy0, hval_unitOf hx0, hval_unitOf hm10]
      have hxy_mul : x + y = x * (m + 1) := by rw [hm]; ring
      rw [hxy_mul, Nat.cast_mul]
    have hmk_m : (QuotientGroup.mk (unitOf m) : (ZMod p)ˣ ⧸ H) = 1 := by
      have hq : (QuotientGroup.mk (unitOf x) : (ZMod p)ˣ ⧸ H) =
          QuotientGroup.mk (unitOf x) * QuotientGroup.mk (unitOf m) := by
        rw [← QuotientGroup.mk_mul, ← huy]
        exact hq1
      exact (mul_left_cancel (a := (QuotientGroup.mk (unitOf x) : (ZMod p)ˣ ⧸ H))
        (by rw [mul_one]; exact hq)).symm
    have hmk_m1 : (QuotientGroup.mk (unitOf (m + 1)) : (ZMod p)ˣ ⧸ H) = 1 := by
      have hq : (QuotientGroup.mk (unitOf x) : (ZMod p)ˣ ⧸ H) =
          QuotientGroup.mk (unitOf x) * QuotientGroup.mk (unitOf (m + 1)) := by
        rw [← QuotientGroup.mk_mul, ← huxy, hxy_eq]
        exact hq1.trans hq2
      exact (mul_left_cancel (a := (QuotientGroup.mk (unitOf x) : (ZMod p)ˣ ⧸ H))
        (by rw [mul_one]; exact hq)).symm
    have hres_of_mk_one : ∀ {n : ℕ}, (n : ZMod p) ≠ 0 →
        (QuotientGroup.mk (unitOf n) : (ZMod p)ˣ ⧸ H) = 1 → IsPowerResidue k p n := by
      intro n hn0 hmk
      have hmem : unitOf n ∈ H := by
        rw [← QuotientGroup.mk_one, QuotientGroup.eq, mul_one, inv_mem_iff] at hmk
        exact hmk
      obtain ⟨z, hz⟩ := hmem
      refine ⟨hn0, (z : ZMod p), ?_⟩
      change z ^ k = unitOf n at hz
      have hval : ((z ^ k : (ZMod p)ˣ) : ZMod p) = (unitOf n : ZMod p) := congrArg Units.val hz
      rw [Units.val_pow_eq_pow_val, hval_unitOf hn0] at hval
      exact hval
    have hres_m : IsPowerResidue k p m := hres_of_mk_one hm0 hmk_m
    have hres_m1 : IsPowerResidue k p (m + 1) := hres_of_mk_one hm10 hmk_m1
    have hr_le : r k 2 p ≤ m := by
      refine r_le_of_run hm_pos fun t ht => ?_
      interval_cases t
      · simpa using hres_m
      · simpa using hres_m1
    exact le_trans hr_le (by exact_mod_cast hm_le_B)
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top B)

/-- Hildebrand [Hi91] proved that $\Lambda(k, 2)$ is finite for all $k \geq 2$. -/
theorem erdos_436.parts.i : ∀ k ≥ 2, runLimsup k 2 < ⊤ :=
  erdos_436_parts_i_proof

/-! ### Part 2: `erdos_436.variants.two_two` (Lehmer & Lehmer 1962) -/

private lemma isPowerResidue_two_iff_legendreSym_eq_one {p a : ℕ} [Fact p.Prime]
    (ha : (a : ZMod p) ≠ 0) :
    IsPowerResidue 2 p a ↔ legendreSym p a = 1 := by
  have ha' : ((a : ℤ) : ZMod p) ≠ 0 := by simpa using ha
  rw [legendreSym.eq_one_iff p ha']
  constructor
  · rintro ⟨_, x, hx⟩
    exact ⟨x, by simpa [sq] using hx.symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨ha, x, by simpa [sq] using hx.symm⟩

private lemma not_isPowerResidue_two_of_legendreSym_eq_neg_one {p a : ℕ} [Fact p.Prime]
    (h : legendreSym p a = -1) : ¬ IsPowerResidue 2 p a := by
  rintro ⟨ha, x, hx⟩
  have h1 : legendreSym p a = 1 :=
    (isPowerResidue_two_iff_legendreSym_eq_one ha).mp ⟨ha, x, hx⟩
  omega

private lemma not_isSquare_two_zmod3 : ¬ IsSquare ((2 : ℤ) : ZMod 3) := by decide
private lemma not_isSquare_two_zmod5 : ¬ IsSquare ((2 : ℤ) : ZMod 5) := by decide
private lemma not_isSquare_three_zmod7 : ¬ IsSquare ((3 : ℤ) : ZMod 7) := by decide

private lemma erdos_436_two_two_proof : runLimsup 2 2 = 9 := by
  apply le_antisymm
  · refine runLimsup_le_of_eventually ⟨11, fun p hp hp11 => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have hsq : ∀ c : ℕ, 0 < c → c * c < p → IsPowerResidue 2 p (c * c) := by
      intro c hc hlt
      exact ⟨natCast_ne_zero_of_pos_lt (Nat.mul_pos hc hc) hlt, (c : ZMod p), by
        push_cast; ring⟩
    have h1 : IsPowerResidue 2 p 1 := hsq 1 (by norm_num) (by omega)
    have h4 : IsPowerResidue 2 p 4 := hsq 2 (by norm_num) (by omega)
    have h9 : IsPowerResidue 2 p 9 := hsq 3 (by norm_num) (by omega)
    by_cases h2 : IsPowerResidue 2 p 2
    · refine le_trans (r_le_of_run (n := 1) le_rfl ?_) (by norm_num)
      intro i hi; interval_cases i <;> simpa
    · by_cases h5 : IsPowerResidue 2 p 5
      · refine le_trans (r_le_of_run (n := 4) (by norm_num) ?_) (by norm_num)
        intro i hi; interval_cases i <;> simpa
      · have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by norm_num) (by omega)
        have h50 : ((5 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by norm_num) (by omega)
        have h100 : ((10 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by norm_num) (by omega)
        have hl2 : legendreSym p 2 = -1 := by
          rcases legendreSym.eq_one_or_neg_one p (a := (2 : ℤ)) (by exact_mod_cast h20) with hl | hl
          · exact (h2 ((isPowerResidue_two_iff_legendreSym_eq_one h20).mpr hl)).elim
          · exact hl
        have hl5 : legendreSym p 5 = -1 := by
          rcases legendreSym.eq_one_or_neg_one p (a := (5 : ℤ)) (by exact_mod_cast h50) with hl | hl
          · exact (h5 ((isPowerResidue_two_iff_legendreSym_eq_one h50).mpr hl)).elim
          · exact hl
        have hl10 : legendreSym p 10 = 1 := by
          have : (10 : ℤ) = 2 * 5 := by norm_num
          rw [this, legendreSym.mul, hl2, hl5]
          norm_num
        have h10 : IsPowerResidue 2 p 10 :=
          (isPowerResidue_two_iff_legendreSym_eq_one h100).mpr hl10
        refine r_le_of_run (n := 9) (by norm_num) ?_
        intro i hi; interval_cases i <;> simpa
  · refine le_runLimsup_of_frequently fun N => ?_
    obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max N 10)
      (q := 840) (a := 437) (by norm_num) (by decide)
    have : Fact p.Prime := ⟨hp⟩
    have hp10 : 10 < p := lt_of_le_of_lt (le_max_right _ _) hpN
    have hpN' : N < p := lt_of_le_of_lt (le_max_left _ _) hpN
    have hp8 : p % 8 = 5 := by
      have h := Nat.ModEq.of_dvd (show 8 ∣ 840 by norm_num) hmod
      simpa [Nat.ModEq] using h
    have hp4 : p % 4 = 1 := by omega
    have hp3 : p % 3 = 2 := by
      have h := Nat.ModEq.of_dvd (show 3 ∣ 840 by norm_num) hmod
      simpa [Nat.ModEq] using h
    have hp5 : p % 5 = 2 := by
      have h := Nat.ModEq.of_dvd (show 5 ∣ 840 by norm_num) hmod
      simpa [Nat.ModEq] using h
    have hp7 : p % 7 = 3 := by
      have h := Nat.ModEq.of_dvd (show 7 ∣ 840 by norm_num) hmod
      simpa [Nat.ModEq] using h
    have hl2 : legendreSym p 2 = -1 := by
      rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
      omega
    have hl3 : legendreSym p 3 = -1 := by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      rw [show (3 : ℤ) = (3 : ℕ) from rfl,
          ← legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) hp4 (by norm_num),
          legendreSym.mod]
      have : ((p : ℤ) % ((3 : ℕ) : ℤ)) = 2 := by exact_mod_cast hp3
      rw [this, legendreSym.eq_neg_one_iff]
      exact not_isSquare_two_zmod3
    have hl5 : legendreSym p 5 = -1 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      rw [show (5 : ℤ) = (5 : ℕ) from rfl,
          ← legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 5) hp4 (by norm_num),
          legendreSym.mod]
      have : ((p : ℤ) % ((5 : ℕ) : ℤ)) = 2 := by exact_mod_cast hp5
      rw [this, legendreSym.eq_neg_one_iff]
      exact not_isSquare_two_zmod5
    have hl7 : legendreSym p 7 = -1 := by
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      rw [show (7 : ℤ) = (7 : ℕ) from rfl,
          ← legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 7) hp4 (by norm_num),
          legendreSym.mod]
      have : ((p : ℤ) % ((7 : ℕ) : ℤ)) = 3 := by exact_mod_cast hp7
      rw [this, legendreSym.eq_neg_one_iff]
      exact not_isSquare_three_zmod7
    have hl8 : legendreSym p 8 = -1 := by
      rw [show (8 : ℤ) = 2 * 2 * 2 by norm_num, legendreSym.mul, legendreSym.mul, hl2]
      norm_num
    have hnr2 := not_isPowerResidue_two_of_legendreSym_eq_neg_one hl2
    have hnr3 := not_isPowerResidue_two_of_legendreSym_eq_neg_one hl3
    have hnr5 := not_isPowerResidue_two_of_legendreSym_eq_neg_one hl5
    have hnr7 := not_isPowerResidue_two_of_legendreSym_eq_neg_one hl7
    have hnr8 := not_isPowerResidue_two_of_legendreSym_eq_neg_one hl8
    refine ⟨p, hpN', hp, le_r_of_no_run fun n hn hlt hrun => ?_⟩
    interval_cases n
    · exact hnr2 (hrun 1 (by norm_num))
    · exact hnr2 (hrun 0 (by norm_num))
    · exact hnr3 (hrun 0 (by norm_num))
    · exact hnr5 (hrun 1 (by norm_num))
    · exact hnr5 (hrun 0 (by norm_num))
    · exact hnr7 (hrun 1 (by norm_num))
    · exact hnr7 (hrun 0 (by norm_num))
    · exact hnr8 (hrun 0 (by norm_num))

/-- Lehmer and Lehmer [LeLe62] proved $\Lambda(2, 2) = 9$. -/
theorem erdos_436.variants.two_two : runLimsup 2 2 = 9 :=
  erdos_436_two_two_proof

/-! ### Part 3: `erdos_436.variants.even_three` (Lehmer & Lehmer 1962) -/

private lemma exists_nat_legendreSym_eq_neg_one {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) :
    ∃ a : ℕ, a.Coprime q ∧ legendreSym q a = -1 := by
  have hq : q.Prime := Fact.out
  let f : (ZMod q)ˣ →* (ZMod q)ˣ := powMonoidHom 2
  have hne : (-1 : (ZMod q)ˣ) ≠ 1 := by
    intro h
    have hval : ((-1 : ZMod q)) = 1 := congrArg Units.val h
    have h20 : (2 : ZMod q) = 0 := by linear_combination -hval
    rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) from rfl, ZMod.natCast_eq_zero_iff] at h20
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h20)
  have hker : 2 ≤ Nat.card f.ker := by
    have h1 : (1 : (ZMod q)ˣ) ∈ f.ker := by simp [f]
    have hneg1 : (-1 : (ZMod q)ˣ) ∈ f.ker := by simp [f]
    have hcard : ({⟨1, h1⟩, ⟨-1, hneg1⟩} : Finset f.ker).card = 2 := by
      rw [Finset.card_pair]
      intro heq
      exact hne (congrArg Subtype.val heq).symm
    rw [Nat.card_eq_fintype_card, ← hcard]
    exact Finset.card_le_univ _
  have hrange_lt : Nat.card f.range < Nat.card (ZMod q)ˣ := by
    have hqker := QuotientGroup.quotientKerEquivRange f
    have h2 : Nat.card f.ker * Nat.card f.range = Nat.card (ZMod q)ˣ := by
      have hc : Nat.card ((ZMod q)ˣ ⧸ f.ker) = Nat.card f.range := Nat.card_congr hqker.toEquiv
      rw [← hc]
      exact Subgroup.card_mul_index f.ker
    have hpos : 0 < Nat.card f.range := Nat.card_pos
    nlinarith
  have hex : ∃ u : (ZMod q)ˣ, u ∉ f.range := by
    by_contra hall
    push Not at hall
    have htop : f.range = ⊤ := eq_top_iff.mpr fun u _ => hall u
    have hcard_eq : Nat.card f.range = Nat.card (ZMod q)ˣ := by
      rw [htop]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    omega
  obtain ⟨u, hu⟩ := hex
  refine ⟨(u : ZMod q).val, ?_, ?_⟩
  · have hu0 : (u : ZMod q) ≠ 0 := u.ne_zero
    have hval0 : (u : ZMod q).val ≠ 0 := by
      intro h0
      apply hu0
      rw [← ZMod.natCast_zmod_val (u : ZMod q), h0, Nat.cast_zero]
    exact (hq.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hval0) (ZMod.val_lt (u : ZMod q)))).symm
  · rw [legendreSym.eq_neg_one_iff']
    rw [ZMod.natCast_zmod_val]
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hy
      exact u.ne_zero hy
    apply hu
    refine ⟨Units.mk0 y hy0, ?_⟩
    apply Units.ext
    simpa [f, sq] using hy.symm

private lemma crt_primes_mod_eight (L : List ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ q ≠ 2) (hnd : L.Nodup)
    (f : ℕ → ℕ) (hf : ∀ q ∈ L, (f q).Coprime q) :
    ∃ A : ℕ, A.Coprime (8 * L.prod) ∧ A ≡ 5 [MOD 8] ∧
      ∀ q ∈ L, A ≡ f q [MOD q] := by
  induction L with
  | nil =>
    exact ⟨5, by decide, rfl, by simp⟩
  | cons q rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨A, hAM, hA8, hArest⟩ :=
      ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) hnd.2
         (fun r hr => hf r (List.mem_cons_of_mem _ hr))
    have hqP : q.Prime := (hL q (List.mem_cons_self ..)).1
    have hq2 : q ≠ 2 := (hL q (List.mem_cons_self ..)).2
    have hq_cop_8 : q.Coprime 8 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
      exact (hqP.coprime_iff_not_dvd.mpr fun h =>
        hq2 ((Nat.prime_dvd_prime_iff_eq hqP Nat.prime_two).mp h)).pow_right 3
    have hq_cop_rest : q.Coprime rest.prod := by
      refine Nat.coprime_list_prod_right_iff.mpr fun r hr => ?_
      have hrP : r.Prime := (hL r (List.mem_cons_of_mem _ hr)).1
      exact (Nat.coprime_primes hqP hrP).mpr fun heq => hnd.1 (heq ▸ hr)
    have hcop : q.Coprime (8 * rest.prod) := hq_cop_8.mul_right hq_cop_rest
    let res := Nat.chineseRemainder hcop (f q) A
    have hres_q : res.1 ≡ f q [MOD q] := res.2.1
    have hres_M : res.1 ≡ A [MOD 8 * rest.prod] := res.2.2
    refine ⟨res.1, ?_, ?_, ?_⟩
    · rw [List.prod_cons, show 8 * (q * rest.prod) = q * (8 * rest.prod) by ring]
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.Coprime, hres_q.gcd_eq]
        exact hf q (List.mem_cons_self ..)
      · rw [Nat.Coprime, hres_M.gcd_eq]
        exact hAM
    · exact (Nat.ModEq.of_dvd (dvd_mul_right 8 rest.prod) hres_M).trans hA8
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact hres_q
      · exact (Nat.ModEq.of_dvd (dvd_mul_of_dvd_right (List.dvd_prod hmem) 8) hres_M).trans
          (hArest r hmem)

private lemma legendreSym_eq_mod_three_of_primes {p B : ℕ} [Fact p.Prime]
    (hprimes : ∀ q : ℕ, q.Prime → q ≤ B + 2 → q ≠ 3 →
      legendreSym p q = if q % 3 = 1 then 1 else -1) :
    ∀ m : ℕ, 1 ≤ m → m ≤ B + 2 → m % 3 ≠ 0 →
      legendreSym p m = if m % 3 = 1 then 1 else -1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hmB hm3
    by_cases h1 : m = 1
    · subst h1; simp [legendreSym.at_one]
    · let q := m.minFac
      have hqP : q.Prime := Nat.minFac_prime h1
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      obtain ⟨m', hm'⟩ := hq_dvd
      have hq_le : q ≤ B + 2 := le_trans (Nat.minFac_le (by omega)) hmB
      have hq_ne3 : q ≠ 3 := by
        intro h3
        rw [h3] at hm'
        omega
      have hm'_pos : 1 ≤ m' := by
        by_contra h0
        have : m' = 0 := by omega
        rw [this, mul_zero] at hm'
        omega
      have hm'_lt : m' < m := by
        have hq2 : 2 ≤ q := hqP.two_le
        nlinarith
      have hm'_le : m' ≤ B + 2 := le_trans hm'_lt.le hmB
      have hm'_3 : m' % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ m' := Nat.dvd_of_mod_eq_zero h0
        have : 3 ∣ m := hm' ▸ dvd_mul_of_dvd_right this q
        exact hm3 (Nat.mod_eq_zero_of_dvd this)
      have hq_mod : q % 3 = 1 ∨ q % 3 = 2 := by
        have hq3 : q % 3 ≠ 0 := by
          intro h0
          have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
          exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide) hqP).mp hdvd).symm
        omega
      have hm'_mod : m' % 3 = 1 ∨ m' % 3 = 2 := by omega
      have hlq := hprimes q hqP hq_le hq_ne3
      have hlm' := ih m' hm'_lt hm'_pos hm'_le hm'_3
      have hmul : legendreSym p m = legendreSym p q * legendreSym p m' := by
        rw [hm', Nat.cast_mul, legendreSym.mul]
      rw [hmul, hlq, hlm']
      have hmod_mul : m % 3 = (q % 3 * (m' % 3)) % 3 := by
        rw [hm', Nat.mul_mod]
      rcases hq_mod with hq1 | hq2 <;> rcases hm'_mod with hm1' | hm2' <;>
        simp_all

private lemma erdos_436_even_three_proof : ∀ k ≥ 2, Even k → runLimsup k 3 = ⊤ := by
  intro k _ hk
  have hdvd : 2 ∣ k := even_iff_two_dvd.mp hk
  rw [eq_top_iff]
  refine le_trans ?_ (runLimsup_mono_dvd_left hdvd)
  rw [← eq_top_iff]
  refine runLimsup_eq_top_of_forall_frequently fun B N => ?_
  let L : List ℕ := ((Finset.range (B + 3)).filter (fun q => q.Prime ∧ q ≠ 2 ∧ q ≠ 3)).toList
  have hL : ∀ q ∈ L, q.Prime ∧ q ≠ 2 := by
    intro q hq
    simp only [L, Finset.mem_toList, Finset.mem_filter] at hq
    exact ⟨hq.2.1, hq.2.2.1⟩
  have hnd : L.Nodup := Finset.nodup_toList _
  let f : ℕ → ℕ := fun q =>
    if h : q.Prime ∧ q ≠ 2 ∧ q % 3 = 2 then
      have : Fact q.Prime := ⟨h.1⟩
      (exists_nat_legendreSym_eq_neg_one h.2.1).choose
    else 1
  have hf : ∀ q ∈ L, (f q).Coprime q := by
    intro q hq
    simp only [f]
    split_ifs with h
    · have : Fact q.Prime := ⟨h.1⟩
      exact (exists_nat_legendreSym_eq_neg_one h.2.1).choose_spec.1
    · exact Nat.coprime_one_left q
  obtain ⟨A, hAM, hA8, hAL⟩ := crt_primes_mod_eight L hL hnd f hf
  have hM0 : 8 * L.prod ≠ 0 := by
    have hprod : L.prod ≠ 0 := List.prod_ne_zero fun h0 => by
      exact (hL 0 h0).1.ne_zero rfl
    exact mul_ne_zero (by norm_num) hprod
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max N (B + 2)) hM0 hAM
  have : Fact p.Prime := ⟨hp⟩
  have hpN' : N < p := lt_of_le_of_lt (le_max_left _ _) hpN
  have hp8 : p % 8 = 5 := by
    have h := (Nat.ModEq.of_dvd (dvd_mul_right 8 L.prod) hmod).trans hA8
    simpa [Nat.ModEq] using h
  have hp4 : p % 4 = 1 := by omega
  have hprimes : ∀ q : ℕ, q.Prime → q ≤ B + 2 → q ≠ 3 →
      legendreSym p q = if q % 3 = 1 then 1 else -1 := by
    intro q hqP hqB hq3
    by_cases hq2 : q = 2
    · subst hq2
      rw [Nat.cast_ofNat, legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hp8]
      omega
    · have hqL : q ∈ L := by
        simp only [L, Finset.mem_toList, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hqP, hq2, hq3⟩
      have hmod_q : p ≡ f q [MOD q] :=
        (Nat.ModEq.of_dvd (dvd_mul_of_dvd_right (List.dvd_prod hqL) 8) hmod).trans (hAL q hqL)
      have : Fact q.Prime := ⟨hqP⟩
      rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := q) hp4 hq2]
      have hleg_eq : legendreSym q p = legendreSym q (f q) := by
        rw [legendreSym.mod, legendreSym.mod q (f q)]
        congr 1
        exact Int.natCast_modEq_iff.mpr hmod_q
      rw [hleg_eq]
      have hq_mod3 : q % 3 = 1 ∨ q % 3 = 2 := by
        have h0 : q % 3 ≠ 0 := by
          intro h
          have hdvd3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
          exact hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hqP).mp hdvd3).symm
        omega
      rcases hq_mod3 with h1 | h2
      · simp [f, h1, legendreSym.at_one]
      · have hcond : q.Prime ∧ q ≠ 2 ∧ q % 3 = 2 := ⟨hqP, hq2, h2⟩
        simp only [f, dite_eq_left hcond]
        rw [ite_eq_right (by omega)]
        exact (exists_nat_legendreSym_eq_neg_one hq2).choose_spec.2
  have hall := legendreSym_eq_mod_three_of_primes hprimes
  refine ⟨p, hpN', hp, le_r_of_no_run fun n hn hnB hrun => ?_⟩
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hleg := hall (n + 2) (by omega) (by omega) (by omega)
    rw [ite_eq_right (by omega)] at hleg
    exact not_isPowerResidue_two_of_legendreSym_eq_neg_one hleg (hrun 2 (by norm_num))
  · have hleg := hall (n + 1) (by omega) (by omega) (by omega)
    rw [ite_eq_right (by omega)] at hleg
    exact not_isPowerResidue_two_of_legendreSym_eq_neg_one hleg (hrun 1 (by norm_num))
  · have hleg := hall n (by omega) (by omega) (by omega)
    rw [ite_eq_right (by omega)] at hleg
    exact not_isPowerResidue_two_of_legendreSym_eq_neg_one hleg (hrun 0 (by norm_num))

/-- Lehmer and Lehmer [LeLe62] proved $\Lambda(k, 3) = \infty$ for all even $k$. -/
theorem erdos_436.variants.even_three : ∀ k ≥ 2, Even k → runLimsup k 3 = ⊤ :=
  erdos_436_even_three_proof

/-! ### Bauer's Theorem via Dedekind Zeta Functions -/

section Bauer

open scoped NumberField Topology

private noncomputable def idealNormCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

private def splitCompletelyPrimes (K : Type*) [Field K] [NumberField K] : Set ℕ :=
  {p : ℕ | p.Prime ∧ idealNormCount K p = Module.finrank ℚ K}

private lemma idealNormCount_one (K : Type*) [Field K] [NumberField K] :
    idealNormCount K 1 = 1 := by
  unfold idealNormCount
  have : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} :=
    { default := ⟨⊤, Ideal.absNorm_top⟩
      uniq := fun ⟨I, hI⟩ => Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI) }
  exact Nat.card_unique

private lemma absNorm_normalizedFactors_prod {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
  associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)

private lemma idealNormCount_mul_of_coprime (K : Type*) [Field K] [NumberField K]
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n) :
    idealNormCount K (m * n) = idealNormCount K m * idealNormCount K n := by
  classical
  unfold idealNormCount
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.symm ?_)
  refine
    { toFun := fun ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ => ⟨I * J, by rw [map_mul, hI, hJ]⟩
      invFun := fun ⟨L, hL⟩ =>
        let s := UniqueFactorizationMonoid.normalizedFactors L
        let s₁ := s.filter (fun P => (Ideal.absNorm P).Coprime n)
        let s₂ := s.filter (fun P => ¬ (Ideal.absNorm P).Coprime n)
        ⟨⟨s₁.prod, by
          have hL0 : L ≠ ⊥ := by
            intro hbot; rw [hbot, Ideal.absNorm_bot] at hL; exact mul_ne_zero hm hn hL.symm
          have hprod : s₁.prod * s₂.prod = L := by
            rw [← Multiset.prod_add, Multiset.filter_add_not, absNorm_normalizedFactors_prod hL0]
          have hnorm_prod : Ideal.absNorm s₁.prod * Ideal.absNorm s₂.prod = m * n := by
            rw [← map_mul, hprod, hL]
          have hs₁_cop : (Ideal.absNorm s₁.prod).Coprime n := by
            rw [map_multiset_prod]
            refine Nat.coprime_multiset_prod_left_iff.mpr fun a ha => ?_
            obtain ⟨P, hPs₁, rfl⟩ := Multiset.mem_map.mp ha
            exact (Multiset.mem_filter.mp hPs₁).2
          have hs₂_cop : (Ideal.absNorm s₂.prod).Coprime m := by
            rw [map_multiset_prod]
            refine Nat.coprime_multiset_prod_left_iff.mpr fun a ha => ?_
            obtain ⟨P, hPs₂, rfl⟩ := Multiset.mem_map.mp ha
            have hPs : P ∈ s := (Multiset.mem_filter.mp hPs₂).1
            have hnot : ¬ (Ideal.absNorm P).Coprime n := (Multiset.mem_filter.mp hPs₂).2
            have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPs
            have hPisPrime : P.IsPrime := Ideal.isPrime_of_prime hPprime
            have hPmax : P.IsMaximal := hPisPrime.isMaximal hPprime.ne_zero
            obtain ⟨q, f, _, _, hqP, hnormP⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
            rw [hnormP] at hnot ⊢
            have hq_dvd_n : q ∣ n := by
              by_contra hqn
              exact hnot ((hqP.coprime_iff_not_dvd.mpr hqn).pow_left f)
            have hq_ndvd_m : ¬ q ∣ m := fun hqm =>
              hqP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqm hq_dvd_n)
            exact (hqP.coprime_iff_not_dvd.mpr hq_ndvd_m).pow_left f
          have hdvd1 : Ideal.absNorm s₁.prod ∣ m :=
            hs₁_cop.dvd_of_dvd_mul_right ⟨Ideal.absNorm s₂.prod, hnorm_prod.symm⟩
          have hdvd2 : Ideal.absNorm s₂.prod ∣ n :=
            hs₂_cop.dvd_of_dvd_mul_left ⟨Ideal.absNorm s₁.prod, by linarith⟩
          obtain ⟨a, ha⟩ := hdvd1
          obtain ⟨b, hb⟩ := hdvd2
          have hab : a * b = 1 := by
            have h1 : Ideal.absNorm s₁.prod * Ideal.absNorm s₂.prod * (a * b) =
                Ideal.absNorm s₁.prod * Ideal.absNorm s₂.prod * 1 := by
              calc Ideal.absNorm s₁.prod * Ideal.absNorm s₂.prod * (a * b)
                  = (Ideal.absNorm s₁.prod * a) * (Ideal.absNorm s₂.prod * b) := by ring
                _ = m * n := by rw [← ha, ← hb]
                _ = Ideal.absNorm s₁.prod * Ideal.absNorm s₂.prod * 1 := by rw [mul_one, hnorm_prod]
            have hpos : 0 < Ideal.absNorm s₁.prod * Ideal.absNorm s₂.prod := by
              rw [hnorm_prod]; exact Nat.pos_of_ne_zero (mul_ne_zero hm hn)
            exact Nat.eq_of_mul_eq_mul_left hpos h1
          have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right hab
          rw [ha, ha1, mul_one]⟩,
        ⟨s₂.prod, by
          have hL0 : L ≠ ⊥ := by
            intro hbot; rw [hbot, Ideal.absNorm_bot] at hL; exact mul_ne_zero hm hn hL.symm
          have hprod : s₁.prod * s₂.prod = L := by
            rw [← Multiset.prod_add, Multiset.filter_add_not, absNorm_normalizedFactors_prod hL0]
          have hnorm_prod : Ideal.absNorm s₁.prod * Ideal.absNorm s₂.prod = m * n := by
            rw [← map_mul, hprod, hL]
          have hs₁_cop : (Ideal.absNorm s₁.prod).Coprime n := by
            rw [map_multiset_prod]
            refine Nat.coprime_multiset_prod_left_iff.mpr fun a ha => ?_
            obtain ⟨P, hPs₁, rfl⟩ := Multiset.mem_map.mp ha
            exact (Multiset.mem_filter.mp hPs₁).2
          have hs₂_cop : (Ideal.absNorm s₂.prod).Coprime m := by
            rw [map_multiset_prod]
            refine Nat.coprime_multiset_prod_left_iff.mpr fun a ha => ?_
            obtain ⟨P, hPs₂, rfl⟩ := Multiset.mem_map.mp ha
            have hPs : P ∈ s := (Multiset.mem_filter.mp hPs₂).1
            have hnot : ¬ (Ideal.absNorm P).Coprime n := (Multiset.mem_filter.mp hPs₂).2
            have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPs
            have hPisPrime : P.IsPrime := Ideal.isPrime_of_prime hPprime
            have hPmax : P.IsMaximal := hPisPrime.isMaximal hPprime.ne_zero
            obtain ⟨q, f, _, _, hqP, hnormP⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
            rw [hnormP] at hnot ⊢
            have hq_dvd_n : q ∣ n := by
              by_contra hqn
              exact hnot ((hqP.coprime_iff_not_dvd.mpr hqn).pow_left f)
            have hq_ndvd_m : ¬ q ∣ m := fun hqm =>
              hqP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqm hq_dvd_n)
            exact (hqP.coprime_iff_not_dvd.mpr hq_ndvd_m).pow_left f
          have hdvd1 : Ideal.absNorm s₁.prod ∣ m :=
            hs₁_cop.dvd_of_dvd_mul_right ⟨Ideal.absNorm s₂.prod, hnorm_prod.symm⟩
          have hdvd2 : Ideal.absNorm s₂.prod ∣ n :=
            hs₂_cop.dvd_of_dvd_mul_left ⟨Ideal.absNorm s₁.prod, by linarith⟩
          obtain ⟨a, ha⟩ := hdvd1
          obtain ⟨b, hb⟩ := hdvd2
          have hab : a * b = 1 := by
            have h1 : Ideal.absNorm s₁.prod * Ideal.absNorm s₂.prod * (a * b) =
                Ideal.absNorm s₁.prod * Ideal.absNorm s₂.prod * 1 := by
              calc Ideal.absNorm s₁.prod * Ideal.absNorm s₂.prod * (a * b)
                  = (Ideal.absNorm s₁.prod * a) * (Ideal.absNorm s₂.prod * b) := by ring
                _ = m * n := by rw [← ha, ← hb]
                _ = Ideal.absNorm s₁.prod * Ideal.absNorm s₂.prod * 1 := by rw [mul_one, hnorm_prod]
            have hpos : 0 < Ideal.absNorm s₁.prod * Ideal.absNorm s₂.prod := by
              rw [hnorm_prod]; exact Nat.pos_of_ne_zero (mul_ne_zero hm hn)
            exact Nat.eq_of_mul_eq_mul_left hpos h1
          have hb1 : b = 1 := Nat.eq_one_of_mul_eq_one_left hab
          rw [hb, hb1, mul_one]⟩⟩
      left_inv := fun ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ => by
        have hI0 : I ≠ ⊥ := fun h => hm (by rw [← hI, h, Ideal.absNorm_bot])
        have hJ0 : J ≠ ⊥ := fun h => hn (by rw [← hJ, h, Ideal.absNorm_bot])
        have hnf : UniqueFactorizationMonoid.normalizedFactors (I * J) =
            UniqueFactorizationMonoid.normalizedFactors I +
            UniqueFactorizationMonoid.normalizedFactors J :=
          UniqueFactorizationMonoid.normalizedFactors_mul hI0 hJ0
        have hI_all : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
            (Ideal.absNorm P).Coprime n := by
          intro P hP
          have hPdvd : P ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
          have hndvd : Ideal.absNorm P ∣ m :=
            hI ▸ Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPdvd)
          exact hcop.coprime_dvd_left hndvd
        have hJ_none : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors J,
            ¬ (Ideal.absNorm P).Coprime n := by
          intro P hP
          have hPdvd : P ∣ J := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
          have hndvd : Ideal.absNorm P ∣ n :=
            hJ ▸ Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPdvd)
          have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
          have hPne1 : Ideal.absNorm P ≠ 1 := by
            intro h1
            exact hPprime.not_isUnit (isUnit_iff_eq_one.mpr
              (by rw [Ideal.one_eq_top]; exact Ideal.absNorm_eq_one_iff.mp h1))
          intro hcn
          exact hPne1 (Nat.eq_one_of_dvd_one (hcn.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hndvd))
        have hfilt1 : (UniqueFactorizationMonoid.normalizedFactors (I * J)).filter
            (fun P => (Ideal.absNorm P).Coprime n) =
            UniqueFactorizationMonoid.normalizedFactors I := by
          rw [hnf, Multiset.filter_add, Multiset.filter_eq_self.mpr hI_all,
              Multiset.filter_eq_nil.mpr hJ_none, add_zero]
        have hfilt2 : (UniqueFactorizationMonoid.normalizedFactors (I * J)).filter
            (fun P => ¬ (Ideal.absNorm P).Coprime n) =
            UniqueFactorizationMonoid.normalizedFactors J := by
          rw [hnf, Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun P hP => not_not.mpr (hI_all P hP)),
              Multiset.filter_eq_self.mpr hJ_none, zero_add]
        ext
        · dsimp only
          rw [hfilt1, absNorm_normalizedFactors_prod hI0]
        · dsimp only
          rw [hfilt2, absNorm_normalizedFactors_prod hJ0]
      right_inv := fun ⟨L, hL⟩ => by
        have hL0 : L ≠ ⊥ := fun h => mul_ne_zero hm hn (by rw [← hL, h, Ideal.absNorm_bot])
        ext
        dsimp only
        rw [← Multiset.prod_add, Multiset.filter_add_not, absNorm_normalizedFactors_prod hL0] }

private lemma summable_and_tsum_geom_fin_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (g : ℕ) :
    Summable (fun k : Fin g → ℕ => r ^ (∑ i : Fin g, k i)) ∧
      (∑' k : Fin g → ℕ, r ^ (∑ i : Fin g, k i)) = (1 - r)⁻¹ ^ g := by
  induction g with
  | zero =>
    constructor
    · exact Summable.of_finite
    · rw [tsum_eq_single (fun i : Fin 0 => i.elim0) (fun k hk => (hk (funext fun i => i.elim0)).elim)]
      simp
  | succ g ih =>
    obtain ⟨hsum_g, htsum_g⟩ := ih
    have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
    let heqv : (ℕ × (Fin g → ℕ)) ≃ (Fin (g + 1) → ℕ) :=
      { toFun := fun p => Fin.cases p.1 p.2
        invFun := fun k => (k 0, fun i => k i.succ)
        left_inv := fun ⟨n, k⟩ => by ext <;> rfl
        right_inv := fun k => by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i }
    have hcongr : ∀ x : ℕ × (Fin g → ℕ),
        r ^ (∑ i : Fin (g + 1), heqv x i) = r ^ x.1 * r ^ (∑ i : Fin g, x.2 i) := by
      rintro ⟨n, k⟩
      simp only [heqv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, pow_add]
    let f1 : ℕ → ℝ := fun n => r ^ n
    let f2 : (Fin g → ℕ) → ℝ := fun k => r ^ (∑ i : Fin g, k i)
    have hf1 : Summable (fun n => ‖f1 n‖) := hgeom.norm
    have hf2 : Summable (fun k => ‖f2 k‖) := hsum_g.norm
    have hprod_sum : Summable (fun x : ℕ × (Fin g → ℕ) => f1 x.1 * f2 x.2) :=
      summable_mul_of_summable_norm (f := f1) (g := f2) hf1 hf2
    have hsum_succ : Summable (fun k : Fin (g + 1) → ℕ => r ^ (∑ i : Fin (g + 1), k i)) := by
      rw [← Equiv.summable_iff heqv]
      exact hprod_sum.congr fun x => (hcongr x).symm
    refine ⟨hsum_succ, ?_⟩
    rw [← Equiv.tsum_eq heqv]
    simp_rw [hcongr]
    change (∑' x : ℕ × (Fin g → ℕ), f1 x.1 * f2 x.2) = (1 - r)⁻¹ ^ (g + 1)
    rw [← tsum_mul_tsum_of_summable_norm (f := f1) (g := f2) hf1 hf2]
    change (∑' n : ℕ, r ^ n) * (∑' k : Fin g → ℕ, r ^ (∑ i : Fin g, k i)) = (1 - r)⁻¹ ^ (g + 1)
    rw [tsum_geometric_of_lt_one hr0 hr1, htsum_g, pow_succ']

private lemma galois_prime_params (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) :
    let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
    let g := (Ideal.primesOver pI (𝓞 K)).ncard
    let e := pI.ramificationIdxIn (𝓞 K)
    let f := pI.inertiaDegIn (𝓞 K)
    g * (e * f) = Module.finrank ℚ K ∧
      1 ≤ f ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → P.LiesOver pI → Ideal.absNorm P = p ^ f) ∧
      (¬ ((p : ℤ) ∣ NumberField.discr K) → e = 1) := by
  intro pI g e f
  let : MulSemiringAction Gal(K/ℚ) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  have : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  have : Fact p.Prime := ⟨hp⟩
  have hpI_max : pI.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hpI_prime : pI.IsPrime := hpI_max.isPrime
  have hfund : g * (e * f) = Module.finrank ℚ K := by
    have h1 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pI (𝓞 K) Gal(K/ℚ)
    rw [IsGalois.card_aut_eq_finrank] at h1
    exact h1
  have hf1 : 1 ≤ f := Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero (G := Gal(K/ℚ)))
  have habs : ∀ P : Ideal (𝓞 K), P.IsPrime → P.LiesOver pI → Ideal.absNorm P = p ^ f := by
    intro P hP hL
    have hfP : f = P.inertiaDeg ℤ := Ideal.inertiaDegIn_eq_inertiaDeg pI P Gal(K/ℚ)
    rw [hfP]
    have h1 := Ideal.absNorm_pow_inertiaDeg pI P
    have hpI_norm : Ideal.absNorm pI = p := by
      have hspan : Ideal.span {(Ideal.absNorm pI : ℤ)} = Ideal.span {(p : ℤ)} :=
        Int.ideal_span_absNorm_eq_self pI
      have hassoc : Associated (Ideal.absNorm pI : ℤ) (p : ℤ) :=
        Ideal.span_singleton_eq_span_singleton.mp hspan
      have hnat := Int.associated_iff_natAbs.mp hassoc
      simpa using hnat
    rw [hpI_norm] at h1
    exact h1.symm
  have hunram : ¬ ((p : ℤ) ∣ NumberField.discr K) → e = 1 := by
    intro hndvd
    obtain ⟨⟨P, hP, hL⟩⟩ := (inferInstance : Nonempty (Ideal.primesOver pI (𝓞 K)))
    have hP0 : P ≠ ⊥ := by
      intro hbot
      have h := hL.over
      rw [hbot, Ideal.under_bot] at h
      exact (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hp.ne_zero)) h
    have hPmax : P.IsMaximal := hP.isMaximal hP0
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hunr := (NumberField.not_dvd_discr_iff_forall_liesOver K (𝓞 K) hp_int).mp hndvd P hPmax hL
    have he_eq : e = P.ramificationIdx ℤ := Ideal.ramificationIdxIn_eq_ramificationIdx pI P Gal(K/ℚ)
    rw [he_eq]
    exact Ideal.ramificationIdx_eq_one_iff.mpr hunr
  exact ⟨hfund, hf1, habs, hunram⟩

private lemma normalizedFactors_finset_prod_pow {R : Type*} [CommRing R]
    [IsDedekindDomain R] {ι : Type*} (s : Finset ι) (P : ι → Ideal R) (k : ι → ℕ)
    (hP : ∀ i ∈ s, Prime (P i)) :
    UniqueFactorizationMonoid.normalizedFactors (∏ i ∈ s, P i ^ k i) =
      ∑ i ∈ s, Multiset.replicate (k i) (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, UniqueFactorizationMonoid.normalizedFactors_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hPa : Prime (P a) := hP a (Finset.mem_insert_self a s)
    have hPs : ∀ i ∈ s, Prime (P i) := fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have h1 : P a ^ k a ≠ 0 := pow_ne_zero _ hPa.ne_zero
    have h2 : (∏ i ∈ s, P i ^ k i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hPs i hi).ne_zero
    rw [UniqueFactorizationMonoid.normalizedFactors_mul h1 h2,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hPa.irreducible,
        normalize_eq, ih hPs, Multiset.nsmul_singleton]

private lemma multiset_prod_eq_finset_prod_count {M : Type*} [CommMonoid M] [DecidableEq M]
    (s : Multiset M) : (∏ x ∈ s.toFinset, x ^ Multiset.count x s) = s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha, ← ih]
      rw [← Finset.mul_prod_erase s.toFinset (fun x => x ^ Multiset.count x (a ::ₘ s)) ha,
          ← Finset.mul_prod_erase s.toFinset (fun x => x ^ Multiset.count x s) ha]
      rw [Multiset.count_cons_self, pow_succ', mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x ≠ a := (Finset.mem_erase.mp hx).1
      rw [Multiset.count_cons_of_ne hne]
    · rw [Finset.prod_insert ha, Multiset.count_cons_self]
      have h0 : Multiset.count a s = 0 := Multiset.count_eq_zero.mpr (by simpa using ha)
      rw [h0, pow_one, ← ih]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x ≠ a := fun heq => ha (heq ▸ hx)
      rw [Multiset.count_cons_of_ne hne]

private lemma idealNormCount_prime_pow_eq (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) (e : ℕ) :
    let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
    let g := (Ideal.primesOver pI (𝓞 K)).ncard
    let f := pI.inertiaDegIn (𝓞 K)
    idealNormCount K (p ^ e) = Nat.card {k : Fin g → ℕ // (∑ i : Fin g, k i) * f = e} := by
  classical
  intro pI g f
  have : Fact p.Prime := ⟨hp⟩
  have hpI_max : pI.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hpI_prime : pI.IsPrime := hpI_max.isPrime
  obtain ⟨hfund, hf1, habs, _⟩ := galois_prime_params K hp
  have hfin : (Ideal.primesOver pI (𝓞 K)).Finite := by
    refine (Ideal.finite_setOfPred_absNorm_le (p ^ f)).subset fun P hP => ?_
    change Ideal.absNorm P ≤ p ^ f
    exact (habs P hP.1 hP.2).le
  let : Fintype (Ideal.primesOver pI (𝓞 K)) := hfin.fintype
  have hg_card : Fintype.card (Ideal.primesOver pI (𝓞 K)) = g := Set.fintypeCard_eq_ncard _
  let eqvP : Fin g ≃ Ideal.primesOver pI (𝓞 K) := (Fintype.equivFinOfCardEq hg_card).symm
  have hmem_over_aux : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = p ^ e →
      ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, Q ∈ Ideal.primesOver pI (𝓞 K) := by
    intro I hI Q hQ
    have hQp : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
    have hQisP : Q.IsPrime := Ideal.isPrime_of_prime hQp
    have hQdvd : Ideal.absNorm Q ∣ p ^ e :=
      hI ▸ Ideal.absNorm_dvd_absNorm_of_le
        (Ideal.dvd_iff_le.mp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ))
    have hQmax : Q.IsMaximal := hQisP.isMaximal hQp.ne_zero
    obtain ⟨q, m, hm0, hqQ, hqP, hnormQ⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
    have hqp : q = p := by
      have hqdvd : q ∣ p ^ e := (dvd_pow_self q hm0.ne').trans (hnormQ ▸ hQdvd)
      exact (Nat.prime_dvd_prime_iff_eq hqP hp).mp (hqP.dvd_of_dvd_pow hqdvd)
    subst hqp
    exact ⟨hQisP, (Ideal.liesOver_span_iff hQisP.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
      (by simpa using hqQ)⟩
  have hprod_aux : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = p ^ e →
      (∏ i : Fin g, (eqvP i).1 ^
        Multiset.count (eqvP i).1 (UniqueFactorizationMonoid.normalizedFactors I)) = I := by
    intro I hI
    have hI0 : I ≠ ⊥ := fun h => by
      rw [h, Ideal.absNorm_bot] at hI
      exact pow_ne_zero e hp.ne_zero hI.symm
    set s := UniqueFactorizationMonoid.normalizedFactors I
    have hsub : s.toFinset ⊆ Finset.univ.image (fun i : Fin g => (eqvP i).1) := by
      intro Q hQ
      rw [Multiset.mem_toFinset] at hQ
      rw [Finset.mem_image]
      exact ⟨eqvP.symm ⟨Q, hmem_over_aux I hI Q hQ⟩, Finset.mem_univ _, by simp⟩
    have hinj : Function.Injective (fun i : Fin g => (eqvP i).1) :=
      Subtype.val_injective.comp eqvP.injective
    calc (∏ i : Fin g, (eqvP i).1 ^ Multiset.count (eqvP i).1 s)
        = ∏ Q ∈ Finset.univ.image (fun i : Fin g => (eqvP i).1), Q ^ Multiset.count Q s := by
          rw [Finset.prod_image (fun i _ j _ h => hinj h)]
      _ = ∏ Q ∈ s.toFinset, Q ^ Multiset.count Q s := by
          refine (Finset.prod_subset hsub fun Q _ hQnot => ?_).symm
          rw [Multiset.mem_toFinset] at hQnot
          rw [Multiset.count_eq_zero.mpr hQnot, pow_zero]
      _ = s.prod := multiset_prod_eq_finset_prod_count s
      _ = I := absNorm_normalizedFactors_prod hI0
  unfold idealNormCount
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨I, hI⟩ =>
        ⟨fun i => Multiset.count (eqvP i).1 (UniqueFactorizationMonoid.normalizedFactors I), by
          have hprod_eq := hprod_aux I hI
          have hnorm_eq : p ^ ((∑ i : Fin g,
              Multiset.count (eqvP i).1 (UniqueFactorizationMonoid.normalizedFactors I)) * f) =
              p ^ e := by
            rw [← hI]
            conv_rhs => rw [← hprod_eq]
            rw [map_prod]
            simp_rw [map_pow]
            have hterm : ∀ i : Fin g,
                Ideal.absNorm (eqvP i).1 ^
                  Multiset.count (eqvP i).1 (UniqueFactorizationMonoid.normalizedFactors I) =
                p ^ (Multiset.count (eqvP i).1 (UniqueFactorizationMonoid.normalizedFactors I) * f) := by
              intro i
              rw [habs (eqvP i).1 (eqvP i).2.1 (eqvP i).2.2, ← pow_mul, mul_comm]
            simp_rw [hterm, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul]
          exact Nat.pow_right_injective hp.two_le hnorm_eq⟩
      invFun := fun ⟨k, hk⟩ =>
        ⟨∏ i : Fin g, (eqvP i).1 ^ k i, by
          rw [map_prod]
          simp_rw [map_pow]
          have hterm : ∀ i : Fin g, Ideal.absNorm (eqvP i).1 ^ k i = p ^ (k i * f) := by
            intro i
            rw [habs (eqvP i).1 (eqvP i).2.1 (eqvP i).2.2, ← pow_mul, mul_comm]
          simp_rw [hterm, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, hk]⟩
      left_inv := fun ⟨I, hI⟩ => Subtype.ext (hprod_aux I hI)
      right_inv := fun ⟨k, hk⟩ => by
        apply Subtype.ext
        funext i
        dsimp only
        have hprime_i : ∀ j : Fin g, Prime (eqvP j).1 := fun j => by
          have hne0 : (eqvP j).1 ≠ ⊥ := by
            intro hbot
            have hL := (eqvP j).2.2.over
            rw [hbot, Ideal.under_bot] at hL
            exact (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hp.ne_zero)) hL
          exact Ideal.prime_of_isPrime hne0 (eqvP j).2.1
        have hnf_prod := normalizedFactors_finset_prod_pow Finset.univ
          (fun j : Fin g => (eqvP j).1) k (fun j _ => hprime_i j)
        rw [hnf_prod, Multiset.count_sum']
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          have hne : (eqvP j).1 ≠ (eqvP i).1 := fun h => hji (eqvP.injective (Subtype.ext h))
          rw [Multiset.count_replicate, ite_eq_right hne]
        · intro hi; exact (hi (Finset.mem_univ i)).elim }

private lemma idealNormCount_prime_eq_iff (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) :
    let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
    let g := (Ideal.primesOver pI (𝓞 K)).ncard
    let f := pI.inertiaDegIn (𝓞 K)
    (f = 1 → idealNormCount K p = g) ∧ (2 ≤ f → idealNormCount K p = 0) := by
  intro pI g f
  have h1 : idealNormCount K p = Nat.card {k : Fin g → ℕ // (∑ i : Fin g, k i) * f = 1} := by
    simpa only [pow_one] using idealNormCount_prime_pow_eq K hp 1
  constructor
  · intro hf1
    rw [h1]
    simp only [hf1, mul_one]
    have hex : ∀ (k : Fin g → ℕ), (∑ i : Fin g, k i) = 1 → ∃ i : Fin g, k i = 1 := by
      intro k hk
      by_contra hall
      push Not at hall
      have hzero : ∀ i : Fin g, k i = 0 := by
        intro i
        have hle : k i ≤ ∑ j : Fin g, k j :=
          Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hne := hall i
        omega
      have : ∑ i : Fin g, k i = 0 := Finset.sum_eq_zero fun i _ => hzero i
      omega
    refine (Nat.card_congr (Equiv.symm ?_)).trans (by simp : Nat.card (Fin g) = g)
    refine
      { toFun := fun i => ⟨fun j => if j = i then 1 else 0, by simp⟩
        invFun := fun ⟨k, hk⟩ => (hex k hk).choose
        left_inv := fun i => by
          dsimp only
          have hspec := (hex (fun j => if j = i then 1 else 0) (by simp)).choose_spec
          by_contra hne
          rw [ite_eq_right hne] at hspec
          exact zero_ne_one hspec
        right_inv := fun ⟨k, hk⟩ => by
          apply Subtype.ext
          funext j
          dsimp only
          have hi0 : k (hex k hk).choose = 1 := (hex k hk).choose_spec
          by_cases hj : j = (hex k hk).choose
          · rw [ite_eq_left hj, hj, hi0]
          · rw [ite_eq_right hj]
            have hsum2 : k (hex k hk).choose + k j ≤ ∑ x : Fin g, k x := by
              rw [← Finset.sum_pair (Ne.symm hj)]
              exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
            omega }
  · intro hf2
    rw [h1]
    have : IsEmpty {k : Fin g → ℕ // (∑ i : Fin g, k i) * f = 1} := by
      refine ⟨fun ⟨k, hk⟩ => ?_⟩
      have h1' : f ∣ 1 := ⟨∑ i, k i, by rw [mul_comm]; exact hk.symm⟩
      have := Nat.le_of_dvd (by norm_num) h1'
      omega
    let : Fintype {k : Fin g → ℕ // (∑ i : Fin g, k i) * f = 1} := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]

private lemma localEulerFactor_eq (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) :
    let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
    let g := (Ideal.primesOver pI (𝓞 K)).ncard
    let f := pI.inertiaDegIn (𝓞 K)
    (∑' e : ℕ, (idealNormCount K (p ^ e) : ℝ) * ((p ^ e : ℕ) : ℝ) ^ (-s)) =
      (1 - (p : ℝ) ^ (-((f : ℝ) * s)))⁻¹ ^ g := by
  intro pI g f
  obtain ⟨_, hf1, _, _⟩ := galois_prime_params K hp
  set r : ℝ := (p : ℝ) ^ (-((f : ℝ) * s))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hr0 : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
  have hr1 : r < 1 := by
    have hneg : -((f : ℝ) * s) < 0 := by
      have hfpos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf1
      nlinarith
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 hneg
  obtain ⟨hsum_k, htsum_k⟩ := summable_and_tsum_geom_fin_pow hr0 hr1 g
  rw [← htsum_k]
  rw [← (hsum_k.hasSum.tsum_fiberwise (fun k : Fin g → ℕ => (∑ i : Fin g, k i) * f)).tsum_eq]
  refine tsum_congr fun e => ?_
  rw [idealNormCount_prime_pow_eq K hp e]
  have hconst : ∀ k : ((fun k : Fin g → ℕ => (∑ i : Fin g, k i) * f) ⁻¹' {e}),
      r ^ (∑ i : Fin g, k.1 i) = ((p ^ e : ℕ) : ℝ) ^ (-s) := by
    rintro ⟨k, hk⟩
    have hk' : (∑ i : Fin g, k i) * f = e := hk
    simp only [r]
    rw [← Real.rpow_mul_natCast hp_pos.le, Nat.cast_pow, ← Real.rpow_natCast_mul hp_pos.le]
    congr 1
    have hkR : ((∑ i : Fin g, k i : ℕ) : ℝ) * (f : ℝ) = (e : ℝ) := by exact_mod_cast hk'
    rw [← hkR]
    ring
  simp_rw [hconst]
  have hfin : Finite ((fun k : Fin g → ℕ => (∑ i : Fin g, k i) * f) ⁻¹' {e}) := by
    refine Finite.of_injective
      (fun k : ((fun k : Fin g → ℕ => (∑ i : Fin g, k i) * f) ⁻¹' {e}) =>
        (fun i : Fin g => (⟨k.1 i, by
          have hk' : (∑ j : Fin g, k.1 j) * f = e := k.2
          have h1 : k.1 i ≤ ∑ j, k.1 j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have h2 : ∑ j, k.1 j ≤ (∑ j, k.1 j) * f := Nat.le_mul_of_pos_right _ hf1
          omega⟩ : Fin (e + 1)))) ?_
    intro a b hab
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun hab i)
  let : Fintype ((fun k : Fin g → ℕ => (∑ i : Fin g, k i) * f) ⁻¹' {e}) := Fintype.ofFinite _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl

private lemma log_one_sub_bounds {x : ℝ} (hx1 : x ≤ 1 / 2) :
    x ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hpos : 0 < 1 - x := by linarith
  constructor
  · rw [le_neg, Real.log_le_iff_le_exp hpos]
    have := Real.add_one_le_exp (-x)
    linarith
  · rw [neg_le, Real.le_log_iff_exp_le hpos, Real.exp_neg]
    have hexp : 1 + (x + 2 * x ^ 2) ≤ Real.exp (x + 2 * x ^ 2) := by
      linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
    have hmul : 1 ≤ (1 - x) * (1 + (x + 2 * x ^ 2)) := by nlinarith
    have hmul2 : (1 - x) * (1 + (x + 2 * x ^ 2)) ≤ (1 - x) * Real.exp (x + 2 * x ^ 2) :=
      mul_le_mul_of_nonneg_left hexp hpos.le
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith

private lemma dedekindZeta_real_summable_and_re (K : Type*) [Field K] [NumberField K]
    {s : ℝ} (hs : 1 < s) :
    let h : ℕ → ℝ := fun n => if n = 0 then 0 else (idealNormCount K n : ℝ) * (n : ℝ) ^ (-s)
    Summable (fun n => ‖h n‖) ∧ (NumberField.dedekindZeta K (s : ℂ)).re = ∑' n, h n := by
  intro h
  have htend : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealNormCount K k : ℝ)) / (n : ℝ))
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
      fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr 1
    norm_cast
    simp only [idealNormCount]
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hbigO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealNormCount K k : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have h1 := htend.isBigO_one ℝ
    have h2 : (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, (idealNormCount K k : ℝ)) / (n : ℝ)) * (n : ℝ))
        =O[atTop] fun n : ℕ => (1 : ℝ) * (n : ℝ) :=
      h1.mul (Asymptotics.isBigO_refl _ _)
    refine h2.congr' ?_ (Eventually.of_forall fun n => by simp)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    exact div_mul_cancel₀ _ hnR
  have hLS : LSeriesSummable (fun n => ((idealNormCount K n : ℝ) : ℂ)) (s : ℂ) :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg hbigO (fun _ => Nat.cast_nonneg _)
      zero_le_one (by simpa using hs)
  have hterm_eq : ∀ n : ℕ, LSeries.term (fun k => ((idealNormCount K k : ℝ) : ℂ)) (s : ℂ) n =
      ((h n : ℝ) : ℂ) := by
    intro n
    by_cases hn : n = 0
    · simp [hn, h]
    · simp only [LSeries.term_of_ne_zero hn, h, ite_eq_right hn]
      rw [Complex.ofReal_mul, ← Complex.ofReal_natCast n,
          ← Complex.ofReal_cpow (Nat.cast_nonneg n), div_eq_mul_inv,
          ← Complex.ofReal_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum_norm : Summable (fun n => ‖h n‖) := by
    have h1 : Summable (fun n => ‖LSeries.term (fun k => ((idealNormCount K k : ℝ) : ℂ)) (s : ℂ) n‖) :=
      hLS.norm
    exact h1.congr fun n => by rw [hterm_eq n, Complex.norm_real]
  have hre : (NumberField.dedekindZeta K (s : ℂ)).re = ∑' n, h n := by
    have hdef : NumberField.dedekindZeta K (s : ℂ) =
        ∑' n, ((h n : ℝ) : ℂ) := by
      unfold NumberField.dedekindZeta LSeries
      refine tsum_congr fun n => ?_
      have := hterm_eq n
      simpa [idealNormCount] using this
    rw [hdef, Complex.re_tsum (Complex.summable_ofReal.mpr (Summable.of_norm hsum_norm))]
    simp only [Complex.ofReal_re]
  exact ⟨hsum_norm, hre⟩

private lemma log_dedekindZeta_re_bounds (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 < s →
      0 < (NumberField.dedekindZeta K (s : ℂ)).re ∧
      Summable (fun p : splitCompletelyPrimes K => (p.1 : ℝ) ^ (-s)) ∧
      (Module.finrank ℚ K : ℝ) * (∑' p : splitCompletelyPrimes K, (p.1 : ℝ) ^ (-s)) ≤
        Real.log (NumberField.dedekindZeta K (s : ℂ)).re ∧
      Real.log (NumberField.dedekindZeta K (s : ℂ)).re ≤
        (Module.finrank ℚ K : ℝ) * (∑' p : splitCompletelyPrimes K, (p.1 : ℝ) ^ (-s)) + C := by
  classical
  let d := Module.finrank ℚ K
  have hsum2 : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
    simp
  let C2 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ)
  have hC2_nn : 0 ≤ C2 := tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  let C : ℝ := 3 * (d : ℝ) * C2 + (d : ℝ) * ((NumberField.discr K).natAbs : ℝ)
  refine ⟨C, by positivity, fun s hs => ?_⟩
  let h : ℕ → ℝ := fun n => if n = 0 then 0 else (idealNormCount K n : ℝ) * (n : ℝ) ^ (-s)
  obtain ⟨hsum_norm, hre_eq⟩ := dedekindZeta_real_summable_and_re K hs
  have hh_nn : ∀ n, 0 ≤ h n := fun n => by
    dsimp only [h]
    split_ifs
    · exact le_rfl
    · positivity
  have hh_sum : Summable h := Summable.of_norm hsum_norm
  have hre_ge_one : (1 : ℝ) ≤ (NumberField.dedekindZeta K (s : ℂ)).re := by
    rw [hre_eq]
    calc (1 : ℝ) = h 1 := by simp [h, idealNormCount_one]
      _ ≤ ∑' n, h n := hh_sum.le_tsum 1 (fun n _ => hh_nn n)
  have hre_pos : 0 < (NumberField.dedekindZeta K (s : ℂ)).re := lt_of_lt_of_le zero_lt_one hre_ge_one
  have hh0 : h 0 = 0 := by simp [h]
  have hh1 : h 1 = 1 := by simp [h, idealNormCount_one]
  have hhmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n := by
    intro m n hcop
    by_cases hm : m = 0
    · simp [hm, h]
    · by_cases hn : n = 0
      · simp [hn, h]
      · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp only [h, ite_eq_right hm, ite_eq_right hn, ite_eq_right hmn]
        rw [idealNormCount_mul_of_coprime K hm hn hcop, Nat.cast_mul, Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
        ring
  have heuler := EulerProduct.eulerProduct hh1 hhmul hsum_norm hh0
  rw [← hre_eq] at heuler
  have hlocal : ∀ p : ℕ, p.Prime →
      (∑' e : ℕ, h (p ^ e)) =
        (1 - (p : ℝ) ^ (-((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) * s))⁻¹ ^
          (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard := by
    intro p hp
    have hpe : ∀ e : ℕ, h (p ^ e) = (idealNormCount K (p ^ e) : ℝ) * ((p ^ e : ℕ) : ℝ) ^ (-s) := by
      intro e
      dsimp only [h]
      rw [ite_eq_right (pow_ne_zero e hp.ne_zero)]
    simp_rw [hpe]
    rw [localEulerFactor_eq K hp hs, neg_mul]
  have hlog_tend : Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N, Real.log (∑' e : ℕ, h (p ^ e)))
      atTop (𝓝 (Real.log (NumberField.dedekindZeta K (s : ℂ)).re)) := by
    have hcont : ContinuousAt Real.log (NumberField.dedekindZeta K (s : ℂ)).re :=
      Real.continuousAt_log hre_pos.ne'
    refine (hcont.tendsto.comp heuler).congr' ?_
    refine Eventually.of_forall fun N => ?_
    dsimp only [Function.comp_apply]
    rw [Real.log_prod]
    intro p hp
    have hpP : p.Prime := (Nat.mem_primesBelow.mp hp).2
    rw [hlocal p hpP]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.one_lt
    obtain ⟨_, hf1, _, _⟩ := galois_prime_params K hpP
    have hlt1 : (p : ℝ) ^ (-((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) * s) < 1 := by
      refine Real.rpow_lt_one_of_one_lt_of_neg hp1 ?_
      have : (0 : ℝ) < ((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) := by exact_mod_cast hf1
      nlinarith
    exact pow_ne_zero _ (inv_ne_zero (by linarith))
  have hlog_p_eq : ∀ p : ℕ, p.Prime →
      Real.log (∑' e : ℕ, h (p ^ e)) =
        ((Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard : ℝ) *
          (-Real.log (1 - (p : ℝ) ^ (-((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) * s))) := by
    intro p hp
    rw [hlocal p hp, Real.log_pow, Real.log_inv]
  have hlog_p_nn : ∀ p : ℕ, p.Prime → 0 ≤ Real.log (∑' e : ℕ, h (p ^ e)) := by
    intro p hp
    rw [hlog_p_eq p hp]
    obtain ⟨_, hf1, _, _⟩ := galois_prime_params K hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hx0 : 0 ≤ (p : ℝ) ^ (-((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) * s) :=
      Real.rpow_nonneg (by linarith) _
    have hx1 : (p : ℝ) ^ (-((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) * s) ≤ 1 / 2 := by
      have hexp : -((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) * s ≤ -1 := by
        have : (1 : ℝ) ≤ ((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) := by exact_mod_cast hf1
        nlinarith
      calc (p : ℝ) ^ (-((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) * s)
          ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
        _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
    exact mul_nonneg (Nat.cast_nonneg _) (le_trans hx0 (log_one_sub_bounds hx1).1)
  have hlog_split : ∀ p : ℕ, p ∈ splitCompletelyPrimes K →
      (d : ℝ) * (p : ℝ) ^ (-s) ≤ Real.log (∑' e : ℕ, h (p ^ e)) ∧
      Real.log (∑' e : ℕ, h (p ^ e)) ≤ (d : ℝ) * (p : ℝ) ^ (-s) + 2 * (d : ℝ) * (p : ℝ) ^ (-2 : ℝ) := by
    intro p ⟨hp, hcount⟩
    obtain ⟨hfund, hf1, _, _⟩ := galois_prime_params K hp
    obtain ⟨hif1, hif2⟩ := idealNormCount_prime_eq_iff K hp
    have hd_pos : 0 < d := Module.finrank_pos
    have hf_eq1 : (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) = 1 := by
      by_contra hne
      have hf2 : 2 ≤ (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) := by omega
      have h0 := hif2 hf2
      omega
    have hg_eq : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = d := by
      rw [← hif1 hf_eq1, hcount]
    rw [hlog_p_eq p hp, hg_eq, hf_eq1]
    simp only [Nat.cast_one, neg_mul, one_mul]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hx1 : (p : ℝ) ^ (-s) ≤ 1 / 2 := by
      calc (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
    have hb := log_one_sub_bounds hx1
    have hsq : ((p : ℝ) ^ (-s)) ^ 2 ≤ (p : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
    constructor
    · exact mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg d)
    · calc (d : ℝ) * (-Real.log (1 - (p : ℝ) ^ (-s)))
          ≤ (d : ℝ) * ((p : ℝ) ^ (-s) + 2 * ((p : ℝ) ^ (-s)) ^ 2) :=
            mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg d)
        _ ≤ (d : ℝ) * ((p : ℝ) ^ (-s) + 2 * (p : ℝ) ^ (-2 : ℝ)) := by
            gcongr
        _ = (d : ℝ) * (p : ℝ) ^ (-s) + 2 * (d : ℝ) * (p : ℝ) ^ (-2 : ℝ) := by ring
  have hlog_nonsplit_unram : ∀ p : ℕ, p.Prime → p ∉ splitCompletelyPrimes K →
      ¬ ((p : ℤ) ∣ NumberField.discr K) →
      Real.log (∑' e : ℕ, h (p ^ e)) ≤ 3 * (d : ℝ) * (p : ℝ) ^ (-2 : ℝ) := by
    intro p hp hnot hndvd
    obtain ⟨hfund, hf1, _, hunram⟩ := galois_prime_params K hp
    obtain ⟨hif1, _⟩ := idealNormCount_prime_eq_iff K hp
    have he1 : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) = 1 := hunram hndvd
    have hf2 : 2 ≤ (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) := by
      by_contra hlt
      have hf_eq1 : (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) = 1 := by omega
      have hg_eq : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = d := by
        rw [he1, hf_eq1, mul_one, mul_one] at hfund; exact hfund
      exact hnot ⟨hp, by rw [hif1 hf_eq1, hg_eq]⟩
    have hg_le : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard ≤ d := by
      have : 1 ≤ (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) *
          (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) := by rw [he1, one_mul]; omega
      calc (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard
          ≤ (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard *
            ((Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) *
              (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K)) := Nat.le_mul_of_pos_right _ this
        _ = d := hfund
    rw [hlog_p_eq p hp]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    set x := (p : ℝ) ^ (-((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) * s)
    have hx0 : 0 ≤ x := Real.rpow_nonneg (by linarith) _
    have hx_le2 : x ≤ (p : ℝ) ^ (-2 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : (2 : ℝ) ≤ ((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) := by exact_mod_cast hf2
      nlinarith
    have hx1 : x ≤ 1 / 2 := le_trans hx_le2 (by
      calc (p : ℝ) ^ (-2 : ℝ) ≤ (p : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2)
    have hb := log_one_sub_bounds hx1
    have hx2 : x ^ 2 ≤ x := by nlinarith
    calc ((Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard : ℝ) * (-Real.log (1 - x))
        ≤ (d : ℝ) * (x + 2 * x ^ 2) :=
          mul_le_mul (by exact_mod_cast hg_le) hb.2 (le_trans hx0 hb.1) (Nat.cast_nonneg d)
      _ ≤ (d : ℝ) * (3 * x) := by nlinarith
      _ ≤ (d : ℝ) * (3 * (p : ℝ) ^ (-2 : ℝ)) := by gcongr
      _ = 3 * (d : ℝ) * (p : ℝ) ^ (-2 : ℝ) := by ring
  have hlog_ram : ∀ p : ℕ, p.Prime → Real.log (∑' e : ℕ, h (p ^ e)) ≤ (d : ℝ) := by
    intro p hp
    obtain ⟨hfund, hf1, _, _⟩ := galois_prime_params K hp
    have he1 : 1 ≤ (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) := by
      have : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) *
          (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hfund
        exact (Module.finrank_pos (R := ℚ) (M := K)).ne' hfund.symm
      exact Nat.pos_of_ne_zero (left_ne_zero_of_mul this)
    have hg_le : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard ≤ d := by
      have hpos : 0 < (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) *
          (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) := Nat.mul_pos he1 hf1
      exact le_trans (Nat.le_mul_of_pos_right _ hpos) hfund.le
    rw [hlog_p_eq p hp]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    set x := (p : ℝ) ^ (-((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) * s)
    have hx0 : 0 ≤ x := Real.rpow_nonneg (by linarith) _
    have hx1 : x ≤ 1 / 2 := by
      have hexp : -((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) * s ≤ -1 := by
        have : (1 : ℝ) ≤ ((Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) : ℝ) := by exact_mod_cast hf1
        nlinarith
      calc x ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
        _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
    have hb := log_one_sub_bounds hx1
    have hle1 : x + 2 * x ^ 2 ≤ 1 := by nlinarith
    calc ((Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard : ℝ) * (-Real.log (1 - x))
        ≤ (d : ℝ) * 1 :=
          mul_le_mul (by exact_mod_cast hg_le) (le_trans hb.2 hle1) (le_trans hx0 hb.1)
            (Nat.cast_nonneg d)
      _ = d := mul_one _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hfin_bound : ∀ F : Finset (splitCompletelyPrimes K),
      (d : ℝ) * (∑ p ∈ F, (p.1 : ℝ) ^ (-s)) ≤ Real.log (NumberField.dedekindZeta K (s : ℂ)).re := by
    intro F
    let N := F.sup (fun p => p.1) + 1
    have hle_M : ∀ M ≥ N, (d : ℝ) * (∑ p ∈ F, (p.1 : ℝ) ^ (-s)) ≤
        ∑ p ∈ Nat.primesBelow M, Real.log (∑' e : ℕ, h (p ^ e)) := by
      intro M hM
      rw [Finset.mul_sum]
      calc ∑ p ∈ F, (d : ℝ) * (p.1 : ℝ) ^ (-s)
          ≤ ∑ p ∈ F, Real.log (∑' e : ℕ, h (p.1 ^ e)) :=
            Finset.sum_le_sum fun p _ => (hlog_split p.1 p.2).1
        _ = ∑ q ∈ F.image Subtype.val, Real.log (∑' e : ℕ, h (q ^ e)) := by
            rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
        _ ≤ ∑ q ∈ Nat.primesBelow M, Real.log (∑' e : ℕ, h (q ^ e)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ =>
              hlog_p_nn q (Nat.mem_primesBelow.mp hq).2
            intro q hq
            obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp hq
            rw [Nat.mem_primesBelow]
            have hle_sup : p.1 ≤ F.sup (fun x => x.1) := Finset.le_sup hpF
            exact ⟨by omega, p.2.1⟩
    exact ge_of_tendsto hlog_tend (eventually_ge_atTop N |>.mono hle_M)
  have hsum_split : Summable (fun p : splitCompletelyPrimes K => (p.1 : ℝ) ^ (-s)) := by
    refine summable_of_sum_le (c := Real.log (NumberField.dedekindZeta K (s : ℂ)).re / (d : ℝ))
      (fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun F => ?_
    exact (le_div_iff₀' hd_pos).mpr (hfin_bound F)
  have hlower : (d : ℝ) * (∑' p : splitCompletelyPrimes K, (p.1 : ℝ) ^ (-s)) ≤
      Real.log (NumberField.dedekindZeta K (s : ℂ)).re := by
    rw [← tsum_mul_left]
    refine (hsum_split.mul_left (d : ℝ)).tsum_le_of_sum_le fun F => ?_
    rw [← Finset.mul_sum]
    exact hfin_bound F
  have hupper : Real.log (NumberField.dedekindZeta K (s : ℂ)).re ≤
      (d : ℝ) * (∑' p : splitCompletelyPrimes K, (p.1 : ℝ) ^ (-s)) + C := by
    refine le_of_tendsto hlog_tend (Eventually.of_forall fun N => ?_)
    let P_split : Finset ℕ := (Nat.primesBelow N).filter (fun p : ℕ => p ∈ splitCompletelyPrimes K)
    let P_other : Finset ℕ := (Nat.primesBelow N).filter (fun p : ℕ => p ∉ splitCompletelyPrimes K)
    let P_ram : Finset ℕ := P_other.filter (fun p : ℕ => (p : ℤ) ∣ NumberField.discr K)
    let P_unram : Finset ℕ := P_other.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ NumberField.discr K))
    have hsplit_sum : ∑ p ∈ Nat.primesBelow N, Real.log (∑' e : ℕ, h (p ^ e)) =
        (∑ p ∈ P_split, Real.log (∑' e : ℕ, h (p ^ e))) +
        (∑ p ∈ P_ram, Real.log (∑' e : ℕ, h (p ^ e))) +
        (∑ p ∈ P_unram, Real.log (∑' e : ℕ, h (p ^ e))) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesBelow N)
            (fun p : ℕ => p ∈ splitCompletelyPrimes K),
          ← Finset.sum_filter_add_sum_filter_not P_other
            (fun p : ℕ => (p : ℤ) ∣ NumberField.discr K), add_assoc]
    rw [hsplit_sum]
    have h1 : ∑ p ∈ P_split, Real.log (∑' e : ℕ, h (p ^ e)) ≤
        (d : ℝ) * (∑ p ∈ P_split, (p : ℝ) ^ (-s)) +
        3 * (d : ℝ) * (∑ p ∈ P_split, (p : ℝ) ^ (-2 : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpS : p ∈ splitCompletelyPrimes K := (Finset.mem_filter.mp hp).2
      have hb := (hlog_split p hpS).2
      have hnn : 0 ≤ (d : ℝ) * (p : ℝ) ^ (-2 : ℝ) := by positivity
      linarith
    have h2 : ∑ p ∈ P_unram, Real.log (∑' e : ℕ, h (p ^ e)) ≤
        3 * (d : ℝ) * (∑ p ∈ P_unram, (p : ℝ) ^ (-2 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp1 := Finset.mem_filter.mp hp
      have hp2 := Finset.mem_filter.mp hp1.1
      exact hlog_nonsplit_unram p (Nat.mem_primesBelow.mp hp2.1).2 hp2.2 hp1.2
    have h3 : ∑ p ∈ P_ram, Real.log (∑' e : ℕ, h (p ^ e)) ≤
        (d : ℝ) * ((NumberField.discr K).natAbs : ℝ) := by
      have hcard_ram : P_ram.card ≤ (NumberField.discr K).natAbs := by
        have hsub : P_ram ⊆ Finset.Icc 1 (NumberField.discr K).natAbs := by
          intro p hp
          have hp1 := Finset.mem_filter.mp hp
          have hp2 := Finset.mem_filter.mp hp1.1
          have hpP : p.Prime := (Nat.mem_primesBelow.mp hp2.1).2
          rw [Finset.mem_Icc]
          have hdvd_nat : p ∣ (NumberField.discr K).natAbs :=
            Int.natCast_dvd.mp hp1.2
          have hdiscr_pos : 0 < (NumberField.discr K).natAbs :=
            Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
          exact ⟨hpP.pos, Nat.le_of_dvd hdiscr_pos hdvd_nat⟩
        calc P_ram.card ≤ (Finset.Icc 1 (NumberField.discr K).natAbs).card := Finset.card_le_card hsub
          _ = (NumberField.discr K).natAbs := by simp
      calc ∑ p ∈ P_ram, Real.log (∑' e : ℕ, h (p ^ e))
          ≤ ∑ _p ∈ P_ram, (d : ℝ) := Finset.sum_le_sum fun p hp =>
            hlog_ram p (Nat.mem_primesBelow.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
        _ = (P_ram.card : ℝ) * (d : ℝ) := by simp
        _ ≤ ((NumberField.discr K).natAbs : ℝ) * (d : ℝ) := by gcongr
        _ = (d : ℝ) * ((NumberField.discr K).natAbs : ℝ) := mul_comm _ _
    have hPsplit_le : ∑ p ∈ P_split, (p : ℝ) ^ (-s) ≤
        ∑' p : splitCompletelyPrimes K, (p.1 : ℝ) ^ (-s) := by
      let femb : {x : ℕ // x ∈ P_split} ↪ splitCompletelyPrimes K :=
        ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
         fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      let F : Finset (splitCompletelyPrimes K) := P_split.attach.map femb
      have hsum_F : ∑ p ∈ P_split, (p : ℝ) ^ (-s) = ∑ p ∈ F, (p.1 : ℝ) ^ (-s) := by
        rw [Finset.sum_map]
        exact (Finset.sum_attach P_split (fun p => (p : ℝ) ^ (-s))).symm
      rw [hsum_F]
      exact hsum_split.sum_le_tsum F (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hdisj : Disjoint P_split P_unram := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2 (Finset.mem_filter.mp hp1).2
    have h2sum : (∑ p ∈ P_split, (p : ℝ) ^ (-2 : ℝ)) + (∑ p ∈ P_unram, (p : ℝ) ^ (-2 : ℝ)) ≤ C2 := by
      rw [← Finset.sum_union hdisj]
      exact hsum2.sum_le_tsum _ (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hC_def : C = 3 * (d : ℝ) * C2 + (d : ℝ) * ((NumberField.discr K).natAbs : ℝ) := rfl
    nlinarith
  exact ⟨hre_pos, hsum_split, hlower, hupper⟩

private theorem infinite_splitCompletelyPrimes_diff
    (L M : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    [Field M] [NumberField M] [IsGalois ℚ M]
    (hdeg : Module.finrank ℚ L < Module.finrank ℚ M) :
    (splitCompletelyPrimes L \ splitCompletelyPrimes M).Infinite := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨C_L, hCL0, hL⟩ := log_dedekindZeta_re_bounds L
  obtain ⟨C_M, _, hM⟩ := log_dedekindZeta_re_bounds M
  let dL : ℕ := Module.finrank ℚ L
  let dM : ℕ := Module.finrank ℚ M
  let B0 : ℕ := (splitCompletelyPrimes L \ splitCompletelyPrimes M).ncard
  have hbound : ∀ s : ℝ, 1 < s →
      ((dM : ℝ) - (dL : ℝ)) * Real.log (1 / (s - 1)) +
      (dM : ℝ) * Real.log ((s - 1) * (NumberField.dedekindZeta L (s : ℂ)).re) -
      (dL : ℝ) * Real.log ((s - 1) * (NumberField.dedekindZeta M (s : ℂ)).re) ≤
        (dM : ℝ) * C_L + (dL : ℝ) * (dM : ℝ) * (B0 : ℝ) := by
    intro s hs
    obtain ⟨hLpos, hLsum, _, hLupper⟩ := hL s hs
    obtain ⟨hMpos, hMsum, hMlower, _⟩ := hM s hs
    have hsum_diff : (∑' p : splitCompletelyPrimes L, (p.1 : ℝ) ^ (-s)) ≤
        (∑' p : splitCompletelyPrimes M, (p.1 : ℝ) ^ (-s)) + (B0 : ℝ) := by
      refine hLsum.tsum_le_of_sum_le fun F => ?_
      let F_in : Finset (splitCompletelyPrimes L) :=
        F.filter (fun p : splitCompletelyPrimes L => p.1 ∈ splitCompletelyPrimes M)
      let F_out : Finset (splitCompletelyPrimes L) :=
        F.filter (fun p : splitCompletelyPrimes L => p.1 ∉ splitCompletelyPrimes M)
      rw [← Finset.sum_filter_add_sum_filter_not F
        (fun p : splitCompletelyPrimes L => p.1 ∈ splitCompletelyPrimes M)]
      refine add_le_add ?_ ?_
      · let gemb : {x : splitCompletelyPrimes L // x ∈ F_in} ↪ splitCompletelyPrimes M :=
          ⟨fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩,
           fun a b h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))⟩
        let G : Finset (splitCompletelyPrimes M) := F_in.attach.map gemb
        have heq : ∑ p ∈ F_in, (p.1 : ℝ) ^ (-s) = ∑ q ∈ G, (q.1 : ℝ) ^ (-s) := by
          rw [Finset.sum_map]
          exact (Finset.sum_attach F_in (fun p => (p.1 : ℝ) ^ (-s))).symm
        rw [heq]
        exact hMsum.sum_le_tsum G (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · have hcard : F_out.card ≤ B0 := by
          have hsub : (F_out.image Subtype.val : Set ℕ) ⊆
              splitCompletelyPrimes L \ splitCompletelyPrimes M := by
            intro p hp
            simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp
            obtain ⟨x, hx, rfl⟩ := hp
            exact ⟨x.2, (Finset.mem_filter.mp hx).2⟩
          have h1 : (F_out.image Subtype.val : Set ℕ).ncard ≤ B0 :=
            Set.ncard_le_ncard hsub hfin
          rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective] at h1
          exact h1
        calc ∑ p ∈ F_out, (p.1 : ℝ) ^ (-s)
            ≤ ∑ _p ∈ F_out, (1 : ℝ) := by
              refine Finset.sum_le_sum fun p _ => ?_
              have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.1.one_le
              exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
          _ = (F_out.card : ℝ) := by simp
          _ ≤ (B0 : ℝ) := by exact_mod_cast hcard
    have hs1 : 0 < s - 1 := sub_pos.mpr hs
    have hlogL : Real.log ((s - 1) * (NumberField.dedekindZeta L (s : ℂ)).re) =
        Real.log (NumberField.dedekindZeta L (s : ℂ)).re - Real.log (1 / (s - 1)) := by
      rw [Real.log_mul hs1.ne' hLpos.ne', one_div, Real.log_inv]
      ring
    have hlogM : Real.log ((s - 1) * (NumberField.dedekindZeta M (s : ℂ)).re) =
        Real.log (NumberField.dedekindZeta M (s : ℂ)).re - Real.log (1 / (s - 1)) := by
      rw [Real.log_mul hs1.ne' hMpos.ne', one_div, Real.log_inv]
      ring
    rw [hlogL, hlogM]
    change Real.log (NumberField.dedekindZeta L (s : ℂ)).re ≤
      (dL : ℝ) * (∑' p : splitCompletelyPrimes L, (p.1 : ℝ) ^ (-s)) + C_L at hLupper
    change (dM : ℝ) * (∑' p : splitCompletelyPrimes M, (p.1 : ℝ) ^ (-s)) ≤
      Real.log (NumberField.dedekindZeta M (s : ℂ)).re at hMlower
    have hdL0 : (0 : ℝ) ≤ (dL : ℝ) := Nat.cast_nonneg dL
    have hdM0 : (0 : ℝ) ≤ (dM : ℝ) := Nat.cast_nonneg dM
    have hprod0 : (0 : ℝ) ≤ (dL : ℝ) * (dM : ℝ) := mul_nonneg hdL0 hdM0
    have hmul : (dM : ℝ) * Real.log (NumberField.dedekindZeta L (s : ℂ)).re -
        (dL : ℝ) * Real.log (NumberField.dedekindZeta M (s : ℂ)).re ≤
        (dM : ℝ) * C_L + (dL : ℝ) * (dM : ℝ) * (B0 : ℝ) := by
      set SL := ∑' p : splitCompletelyPrimes L, (p.1 : ℝ) ^ (-s)
      set SM := ∑' p : splitCompletelyPrimes M, (p.1 : ℝ) ^ (-s)
      calc (dM : ℝ) * Real.log (NumberField.dedekindZeta L (s : ℂ)).re -
            (dL : ℝ) * Real.log (NumberField.dedekindZeta M (s : ℂ)).re
          ≤ (dM : ℝ) * ((dL : ℝ) * SL + C_L) - (dL : ℝ) * ((dM : ℝ) * SM) := by nlinarith
        _ = (dL : ℝ) * (dM : ℝ) * (SL - SM) + (dM : ℝ) * C_L := by ring
        _ ≤ (dL : ℝ) * (dM : ℝ) * (B0 : ℝ) + (dM : ℝ) * C_L := by nlinarith
        _ = (dM : ℝ) * C_L + (dL : ℝ) * (dM : ℝ) * (B0 : ℝ) := by ring
    linarith
  have htL : Tendsto (fun s : ℝ => (s - 1) * (NumberField.dedekindZeta L (s : ℂ)).re)
      (𝓝[>] 1) (𝓝 (NumberField.dedekindZeta_residue L)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT L)
    refine h.congr fun s => ?_
    simp [Complex.mul_re]
  have htM : Tendsto (fun s : ℝ => (s - 1) * (NumberField.dedekindZeta M (s : ℂ)).re)
      (𝓝[>] 1) (𝓝 (NumberField.dedekindZeta_residue M)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT M)
    refine h.congr fun s => ?_
    simp [Complex.mul_re]
  have hlogL_tend : Tendsto (fun s : ℝ =>
      (dM : ℝ) * Real.log ((s - 1) * (NumberField.dedekindZeta L (s : ℂ)).re))
      (𝓝[>] 1) (𝓝 ((dM : ℝ) * Real.log (NumberField.dedekindZeta_residue L))) :=
    ((Real.continuousAt_log (NumberField.dedekindZeta_residue_ne_zero L)).tendsto.comp htL).const_mul _
  have hlogM_tend : Tendsto (fun s : ℝ =>
      (dL : ℝ) * Real.log ((s - 1) * (NumberField.dedekindZeta M (s : ℂ)).re))
      (𝓝[>] 1) (𝓝 ((dL : ℝ) * Real.log (NumberField.dedekindZeta_residue M))) :=
    ((Real.continuousAt_log (NumberField.dedekindZeta_residue_ne_zero M)).tendsto.comp htM).const_mul _
  have hinv_tend : Tendsto (fun s : ℝ => 1 / (s - 1)) (𝓝[>] 1) atTop := by
    have hsub : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using ((continuous_sub_right (1 : ℝ)).continuousAt (x := (1 : ℝ))).tendsto
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h1.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr hs
    exact (tendsto_inv_nhdsGT_zero.comp hsub).congr fun s => (one_div (s - 1)).symm
  have hdiff_pos : 0 < (dM : ℝ) - (dL : ℝ) := by
    have : (dL : ℝ) < (dM : ℝ) := by exact_mod_cast hdeg
    linarith
  have hdiv_tend : Tendsto (fun s : ℝ =>
      ((dM : ℝ) - (dL : ℝ)) * Real.log (1 / (s - 1)) +
      (dM : ℝ) * Real.log ((s - 1) * (NumberField.dedekindZeta L (s : ℂ)).re) -
      (dL : ℝ) * Real.log ((s - 1) * (NumberField.dedekindZeta M (s : ℂ)).re))
      (𝓝[>] 1) atTop := by
    have h1 : Tendsto (fun s : ℝ => ((dM : ℝ) - (dL : ℝ)) * Real.log (1 / (s - 1)))
        (𝓝[>] 1) atTop :=
      (Real.tendsto_log_atTop.comp hinv_tend).const_mul_atTop hdiff_pos
    have h2 := hlogL_tend.sub hlogM_tend
    simpa [add_sub_assoc] using Filter.Tendsto.atTop_add h1 h2
  have hev_gt : ∀ᶠ s : ℝ in 𝓝[>] 1,
      (dM : ℝ) * C_L + (dL : ℝ) * (dM : ℝ) * (B0 : ℝ) <
        ((dM : ℝ) - (dL : ℝ)) * Real.log (1 / (s - 1)) +
        (dM : ℝ) * Real.log ((s - 1) * (NumberField.dedekindZeta L (s : ℂ)).re) -
        (dL : ℝ) * Real.log ((s - 1) * (NumberField.dedekindZeta M (s : ℂ)).re) :=
    hdiv_tend.eventually (eventually_gt_atTop _)
  have hev_both := hev_gt.and self_mem_nhdsWithin
  obtain ⟨s, hgt, hs⟩ := hev_both.exists
  exact not_lt_of_ge (hbound s hs) hgt

end Bauer

/-! ### Part 5: Kummer-Bauer Theorem on Preassigned Power Characters -/

section KummerBauer

open scoped NumberField

private lemma card_hom_le_of_inj_fin_zmod {q m : ℕ} [Fact q.Prime]
    {G : Type*} [Group G] [Finite G]
    (Φ : G →* (Fin m → Multiplicative (ZMod q))) (hΦ : Function.Injective Φ) :
    Nat.card (G →* Multiplicative (ZMod q)) ≤ q ^ m := by
  classical
  -- Transport via `Multiplicative.toAdd` to an additive subgroup H ≤ (Fin m → ZMod q)
  let toAddPi : (Fin m → Multiplicative (ZMod q)) → (Fin m → ZMod q) :=
    fun f i => Multiplicative.toAdd (f i)
  have htoAdd_mul : ∀ x y, toAddPi (x * y) = toAddPi x + toAddPi y := by
    intro x y; funext i; exact toAdd_mul (x i) (y i)
  have htoAdd_one : toAddPi 1 = 0 := by funext i; exact toAdd_one
  have htoAdd_inj : Function.Injective toAddPi := by
    intro x y h; funext i
    have hi := congrFun h i
    exact Multiplicative.toAdd.injective hi
  let H : Submodule (ZMod q) (Fin m → ZMod q) :=
    { carrier := Set.range (fun g : G => toAddPi (Φ g))
      zero_mem' := ⟨1, by dsimp only; rw [map_one, htoAdd_one]⟩
      add_mem' := by
        rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
        exact ⟨g₁ * g₂, by dsimp only; rw [map_mul, htoAdd_mul]⟩
      smul_mem' := by
        rintro a _ ⟨g, rfl⟩
        refine ⟨g ^ a.val, ?_⟩
        funext i
        have hpow : Φ (g ^ a.val) i = (Φ g i) ^ a.val := by rw [map_pow]; rfl
        change Multiplicative.toAdd (Φ (g ^ a.val) i) = a * Multiplicative.toAdd (Φ g i)
        rw [hpow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val] }
  let eqvGH : G ≃ H :=
    Equiv.ofBijective (fun g => ⟨toAddPi (Φ g), ⟨g, rfl⟩⟩)
      ⟨fun g₁ g₂ h => hΦ (htoAdd_inj (congrArg Subtype.val h)),
       fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩
  have heqv_mul : ∀ g₁ g₂ : G, (eqvGH (g₁ * g₂) : Fin m → ZMod q) =
      (eqvGH g₁ : Fin m → ZMod q) + (eqvGH g₂ : Fin m → ZMod q) := by
    intro g₁ g₂
    change toAddPi (Φ (g₁ * g₂)) = toAddPi (Φ g₁) + toAddPi (Φ g₂)
    rw [map_mul, htoAdd_mul]
  let homEquiv : (G →* Multiplicative (ZMod q)) ≃ (H →ₗ[ZMod q] ZMod q) :=
    { toFun := fun ψ =>
        { toFun := fun x => Multiplicative.toAdd (ψ (eqvGH.symm x))
          map_add' := fun x y => by
            have hmul : eqvGH.symm (x + y) = eqvGH.symm x * eqvGH.symm y := by
              apply eqvGH.injective
              apply Subtype.ext
              rw [Equiv.apply_symm_apply, heqv_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              rfl
            rw [hmul, map_mul, toAdd_mul]
          map_smul' := fun a x => by
            have hpow : eqvGH.symm (a • x) = (eqvGH.symm x) ^ a.val := by
              apply eqvGH.injective
              apply Subtype.ext
              rw [Equiv.apply_symm_apply]
              have hval : (eqvGH ((eqvGH.symm x) ^ a.val) : Fin m → ZMod q) =
                  a.val • (eqvGH (eqvGH.symm x) : Fin m → ZMod q) := by
                induction a.val with
                | zero =>
                  rw [pow_zero, zero_smul]
                  change toAddPi (Φ 1) = 0
                  rw [map_one, htoAdd_one]
                | succ k ih =>
                  rw [pow_succ, heqv_mul, ih, succ_nsmul]
              rw [hval, Equiv.apply_symm_apply]
              funext i
              change a * (x.1 i) = (a.val • x.1) i
              simp [nsmul_eq_mul]
            rw [hpow, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
            rfl }
      invFun := fun L =>
        { toFun := fun g => Multiplicative.ofAdd (L (eqvGH g))
          map_one' := by
            have h1 : eqvGH 1 = 0 := Subtype.ext (by change toAddPi (Φ 1) = 0; rw [map_one, htoAdd_one])
            rw [h1, map_zero, ofAdd_zero]
          map_mul' := fun g₁ g₂ => by
            have hm : eqvGH (g₁ * g₂) = eqvGH g₁ + eqvGH g₂ := Subtype.ext (heqv_mul g₁ g₂)
            rw [hm, map_add, ofAdd_add] }
      left_inv := fun ψ => by ext g; simp
      right_inv := fun L => by ext x; simp }
  rw [Nat.card_congr homEquiv]
  have hdual : Module.finrank (ZMod q) (H →ₗ[ZMod q] ZMod q) = Module.finrank (ZMod q) H := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  have hle : Module.finrank (ZMod q) H ≤ m := by
    calc Module.finrank (ZMod q) H
        ≤ Module.finrank (ZMod q) (Fin m → ZMod q) := Submodule.finrank_le H
      _ = m := by simp
  have hcard_dual : Nat.card (H →ₗ[ZMod q] ZMod q) = q ^ Module.finrank (ZMod q) (H →ₗ[ZMod q] ZMod q) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod q) (V := H →ₗ[ZMod q] ZMod q), Nat.card_zmod]
  rw [hcard_dual, hdual]
  exact Nat.pow_le_pow_right (Fact.out : q.Prime).pos hle

private lemma eq_pow_of_pow_eq_one_of_isPrimitiveRoot {K : Type*} [Field K] {q : ℕ}
    (hq : 0 < q) {ζ : K} (hζ : IsPrimitiveRoot ζ q) {x : K} (hx : x ^ q = 1) :
    ∃ j : Fin q, x = ζ ^ j.1 := by
  classical
  have hsub : (Finset.univ.image (fun j : Fin q => ζ ^ j.1) : Finset K) ⊆
      (Polynomial.X ^ q - Polynomial.C (1 : K)).roots.toFinset := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hq (1 : K)),
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  have hinj : Function.Injective (fun j : Fin q => ζ ^ j.1) := by
    intro j₁ j₂ heq
    exact Fin.ext (hζ.pow_inj j₁.2 j₂.2 heq)
  have hcard_im : (Finset.univ.image (fun j : Fin q => ζ ^ j.1)).card = q := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard_le : (Polynomial.X ^ q - Polynomial.C (1 : K)).roots.toFinset.card ≤ q := by
    have h1 : (Polynomial.X ^ q - Polynomial.C (1 : K)).roots.toFinset.card ≤
        (Polynomial.X ^ q - Polynomial.C (1 : K)).roots.card := Multiset.toFinset_card_le _
    have h2 : (Polynomial.X ^ q - Polynomial.C (1 : K)).roots.card ≤
        (Polynomial.X ^ q - Polynomial.C (1 : K)).natDegree := Polynomial.card_roots' _
    have h3 : (Polynomial.X ^ q - Polynomial.C (1 : K)).natDegree = q :=
      Polynomial.natDegree_X_pow_sub_C
    omega
  have heq_set : Finset.univ.image (fun j : Fin q => ζ ^ j.1) =
      (Polynomial.X ^ q - Polynomial.C (1 : K)).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hxmem : x ∈ (Polynomial.X ^ q - Polynomial.C (1 : K)).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hq (1 : K)),
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, hx, sub_self]
  rw [← heq_set, Finset.mem_image] at hxmem
  obtain ⟨j, _, hj⟩ := hxmem
  exact ⟨j, hj.symm⟩

private lemma exists_root_of_dvd_splits {K L : Type*} [Field K] [Field L] [Algebra K L]
    {f g : Polynomial K} (hf : f ≠ 0) (hsplit : (f.map (algebraMap K L)).Splits)
    (hdvd : g ∣ f) (hdeg : 0 < g.natDegree) :
    ∃ x : L, Polynomial.aeval x g = 0 := by
  have hf_map : f.map (algebraMap K L) ≠ 0 := by
    intro h0
    exact hf ((Polynomial.map_eq_zero (algebraMap K L)).mp h0)
  have hgsplit : (g.map (algebraMap K L)).Splits :=
    Polynomial.Splits.of_dvd hsplit hf_map (Polynomial.map_dvd (algebraMap K L) hdvd)
  have hgdeg : (g.map (algebraMap K L)).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
    exact hdeg.ne'
  have hg0 : g.map (algebraMap K L) ≠ 0 := fun h0 => hgdeg (by rw [h0]; rfl)
  obtain ⟨x, hx⟩ := Polynomial.Splits.exists_eval_eq_zero hgsplit (by
    rw [Polynomial.degree_eq_natDegree hg0]
    exact_mod_cast hgdeg)
  exact ⟨x, by rwa [Polynomial.aeval_def, ← Polynomial.eval_map]⟩

private lemma padicValNat_finset_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [padicValNat.mul hfa hprod, ih hfs]

private lemma kummer_beta_not_mem
    {M : Type*} [Field M] [NumberField M]
    {q m : ℕ} (hq : q.Prime)
    {q₀ : ℕ} (hq₀ : q₀.Prime)
    {r : Fin m → ℕ} (hr_prime : ∀ i, (r i).Prime)
    (hr_inj : Function.Injective r) (hr_ne : ∀ i, r i ≠ q₀)
    {e : Fin m → ℕ}
    {ζ : M} (hζ : IsPrimitiveRoot ζ q)
    {α : Fin m → M} (hα : ∀ i, (α i) ^ q = ((q₀ ^ e i * r i : ℕ) : M))
    {β : M} (hβ : β ^ q = (q₀ : M))
    (F L : IntermediateField ℚ M)
    (hFL : F ≤ L) (hζF : ζ ∈ F)
    (hFdeg : ¬ q ∣ Module.finrank ℚ F)
    (hαL : ∀ i, α i ∈ L)
    [Algebra F L] [IsScalarTower ℚ F L]
    (hFL_alg : ∀ x : F, ((algebraMap F L x : L) : M) = (x : M))
    (hLgen : ∀ σ : L ≃ₐ[F] L, (∀ i, σ ⟨α i, hαL i⟩ = ⟨α i, hαL i⟩) → σ = 1)
    [IsGalois F L] :
    β ∉ L := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have : Finite (L ≃ₐ[F] L) := inferInstance
  intro hβL
  -- Define discrete log on q-th roots of unity in M via ζ
  have hζ_ind : ∀ u : M, u ^ q = 1 → ∃! j : ZMod q, ζ ^ j.val = u := by
    intro u hu
    obtain ⟨j, hj⟩ := eq_pow_of_pow_eq_one_of_isPrimitiveRoot hq.pos hζ hu
    refine ⟨(j.1 : ZMod q), ?_, ?_⟩
    · dsimp only
      rw [ZMod.val_natCast_of_lt j.2]; exact hj.symm
    · intro k hk
      have hval : k.val = j.1 := hζ.pow_inj (ZMod.val_lt k) j.2 (hk.trans hj)
      rw [← ZMod.natCast_zmod_val k, hval]
  let logζ : {u : M // u ^ q = 1} → ZMod q := fun u => (hζ_ind u.1 u.2).choose
  have hlogζ_spec : ∀ u : {u : M // u ^ q = 1}, ζ ^ (logζ u).val = u.1 :=
    fun u => (hζ_ind u.1 u.2).choose_spec.1
  have hlogζ_eq : ∀ (u : {u : M // u ^ q = 1}) (j : ZMod q), ζ ^ j.val = u.1 → logζ u = j :=
    fun u j hj => (hζ_ind u.1 u.2).choose_spec.2 j hj ▸ rfl
  have hζ_pow_mod : ∀ a b : ℕ, a ≡ b [MOD q] → ζ ^ a = ζ ^ b := fun a b hab => by
    rw [← Nat.div_add_mod a q, ← Nat.div_add_mod b q, pow_add, pow_add, pow_mul, pow_mul,
        hζ.pow_eq_one, one_pow, one_pow, one_mul, one_mul, hab]
  have hlogζ_mul : ∀ u v : {u : M // u ^ q = 1},
      logζ ⟨u.1 * v.1, by rw [mul_pow, u.2, v.2, one_mul]⟩ = logζ u + logζ v := by
    intro u v
    apply hlogζ_eq
    have hmod : ((logζ u + logζ v).val) ≡ (logζ u).val + (logζ v).val [MOD q] := by
      have h1 : (((logζ u + logζ v).val : ℕ) : ZMod q) =
          (((logζ u).val + (logζ v).val : ℕ) : ZMod q) := by
        simp [Nat.cast_add]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    rw [hζ_pow_mod _ _ hmod, pow_add, hlogζ_spec u, hlogζ_spec v]
  have hlogζ_zero_iff : ∀ u : {u : M // u ^ q = 1}, logζ u = 0 ↔ u.1 = 1 := by
    intro u
    constructor
    · intro h0
      have := hlogζ_spec u
      rw [h0, ZMod.val_zero, pow_zero] at this
      exact this.symm
    · intro h1
      exact hlogζ_eq u 0 (by rw [ZMod.val_zero, pow_zero, h1])
  -- Helper: any x ∈ L with x ≠ 0 and x ^ q ∈ ℚ induces a character Gal(L/F) →* Multiplicative (ZMod q)
  have hchar_of : ∀ (x : L) (hx0 : x ≠ 0) (hxq : ∃ n : ℕ, (x : M) ^ q = (n : M)),
      ∃ χ : (L ≃ₐ[F] L) →* Multiplicative (ZMod q),
        ∀ σ : L ≃ₐ[F] L, (σ x : M) = ζ ^ (Multiplicative.toAdd (χ σ)).val * (x : M) := by
    intro x hx0 ⟨n, hxn⟩
    have hxM0 : (x : M) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hratio_pow : ∀ σ : L ≃ₐ[F] L, ((σ x : M) / (x : M)) ^ q = 1 := by
      intro σ
      rw [div_pow]
      have hσ_pow : (σ x : M) ^ q = (n : M) := by
        have h1 : (σ x) ^ q = σ (x ^ q) := (map_pow σ x q).symm
        have hxF : x ^ q = algebraMap F L ⟨(n : M), by exact_mod_cast F.natCast_mem n⟩ := by
          apply Subtype.ext
          rw [hFL_alg]
          change (x : M) ^ q = (n : M)
          exact hxn
        rw [hxF, AlgEquiv.commutes] at h1
        have h2 := congrArg Subtype.val h1
        rw [hFL_alg] at h2
        simpa using h2
      rw [hσ_pow, hxn, div_self (by rw [← hxn]; exact pow_ne_zero q hxM0)]
    let χ_fun : (L ≃ₐ[F] L) → Multiplicative (ZMod q) := fun σ =>
      Multiplicative.ofAdd (logζ ⟨(σ x : M) / (x : M), hratio_pow σ⟩)
    have hχ_spec : ∀ σ : L ≃ₐ[F] L, (σ x : M) = ζ ^ (Multiplicative.toAdd (χ_fun σ)).val * (x : M) := by
      intro σ
      simp only [χ_fun, toAdd_ofAdd]
      rw [hlogζ_spec, div_mul_cancel₀ _ hxM0]
    have hσ_fixes_ζpow : ∀ (σ : L ≃ₐ[F] L) (k : ℕ),
        (σ ⟨ζ ^ k, hFL (pow_mem hζF k)⟩ : M) = ζ ^ k := by
      intro σ k
      have hmem : (⟨ζ ^ k, hFL (pow_mem hζF k)⟩ : L) =
          algebraMap F L ⟨ζ ^ k, pow_mem hζF k⟩ := Subtype.ext (hFL_alg ⟨ζ ^ k, pow_mem hζF k⟩).symm
      rw [hmem, AlgEquiv.commutes, hFL_alg]
    let χ : (L ≃ₐ[F] L) →* Multiplicative (ZMod q) :=
      { toFun := χ_fun
        map_one' := by
          change Multiplicative.ofAdd (logζ ⟨((1 : L ≃ₐ[F] L) x : M) / (x : M), _⟩) = 1
          have h1 : ((1 : L ≃ₐ[F] L) x : M) / (x : M) = 1 := by simp [hxM0]
          rw [(hlogζ_zero_iff _).mpr h1, ofAdd_zero]
        map_mul' := fun σ τ => by
          change Multiplicative.ofAdd (logζ ⟨((σ * τ) x : M) / (x : M), _⟩) =
            Multiplicative.ofAdd (logζ ⟨(σ x : M) / (x : M), _⟩) *
            Multiplicative.ofAdd (logζ ⟨(τ x : M) / (x : M), _⟩)
          rw [← ofAdd_add]
          congr 1
          have hprod : ((σ * τ) x : M) / (x : M) =
              ((σ x : M) / (x : M)) * ((τ x : M) / (x : M)) := by
            have hτ : (τ x : M) = ζ ^ (Multiplicative.toAdd (χ_fun τ)).val * (x : M) := hχ_spec τ
            have hτL : τ x = ⟨ζ ^ (Multiplicative.toAdd (χ_fun τ)).val, hFL (pow_mem hζF _)⟩ * x :=
              Subtype.ext hτ
            have hστL : (σ * τ) x = σ (τ x) := rfl
            have hval : (((σ * τ) x : L) : M) =
                ζ ^ (Multiplicative.toAdd (χ_fun τ)).val * (σ x : M) := by
              rw [hστL, hτL, map_mul]
              change (σ ⟨ζ ^ _, _⟩ : M) * (σ x : M) = _
              rw [hσ_fixes_ζpow]
            rw [hval, hτ]
            field_simp [hxM0]
          have hsub : (⟨((σ * τ) x : M) / (x : M), hratio_pow (σ * τ)⟩ : {u : M // u ^ q = 1}) =
              ⟨((σ x : M) / (x : M)) * ((τ x : M) / (x : M)), by
                rw [mul_pow, hratio_pow σ, hratio_pow τ, one_mul]⟩ := Subtype.ext hprod
          exact (congrArg logζ hsub).trans
            (hlogζ_mul ⟨(σ x : M) / (x : M), hratio_pow σ⟩ ⟨(τ x : M) / (x : M), hratio_pow τ⟩) }
    exact ⟨χ, hχ_spec⟩
  -- Characters for β and α i
  have hβ0 : (⟨β, hβL⟩ : L) ≠ 0 := by
    intro h0
    have hval : β = 0 := congrArg Subtype.val h0
    rw [hval, zero_pow hq.ne_zero] at hβ
    exact (Nat.cast_ne_zero.mpr hq₀.ne_zero) hβ.symm
  obtain ⟨χβ, hχβ⟩ := hchar_of ⟨β, hβL⟩ hβ0 ⟨q₀, hβ⟩
  have hα0 : ∀ i : Fin m, (⟨α i, hαL i⟩ : L) ≠ 0 := by
    intro i h0
    have hval : α i = 0 := congrArg Subtype.val h0
    have h := hα i
    rw [hval, zero_pow hq.ne_zero] at h
    have hne : q₀ ^ e i * r i ≠ 0 := mul_ne_zero (pow_ne_zero _ hq₀.ne_zero) (hr_prime i).ne_zero
    exact (Nat.cast_ne_zero.mpr hne) h.symm
  have hχα_ex : ∀ i : Fin m, ∃ χ : (L ≃ₐ[F] L) →* Multiplicative (ZMod q),
      ∀ σ : L ≃ₐ[F] L, (σ ⟨α i, hαL i⟩ : M) = ζ ^ (Multiplicative.toAdd (χ σ)).val * α i :=
    fun i => hchar_of ⟨α i, hαL i⟩ (hα0 i) ⟨q₀ ^ e i * r i, hα i⟩
  let χα : Fin m → ((L ≃ₐ[F] L) →* Multiplicative (ZMod q)) := fun i => (hχα_ex i).choose
  have hχα : ∀ i σ, (σ ⟨α i, hαL i⟩ : M) = ζ ^ (Multiplicative.toAdd (χα i σ)).val * α i :=
    fun i => (hχα_ex i).choose_spec
  -- Embed Gal(L/F) into (Fin m → Multiplicative (ZMod q))
  let Φ : (L ≃ₐ[F] L) →* (Fin m → Multiplicative (ZMod q)) :=
    { toFun := fun σ i => χα i σ
      map_one' := by funext i; exact map_one (χα i)
      map_mul' := fun σ τ => by funext i; exact map_mul (χα i) σ τ }
  have hΦ_inj : Function.Injective Φ := by
    intro σ τ hst
    have h1 : Φ (σ * τ⁻¹) = 1 := by rw [map_mul, map_inv, hst, mul_inv_cancel]
    have hfix : ∀ i : Fin m, (σ * τ⁻¹) ⟨α i, hαL i⟩ = ⟨α i, hαL i⟩ := by
      intro i
      apply Subtype.ext
      have hi : χα i (σ * τ⁻¹) = 1 := congrFun h1 i
      rw [hχα i (σ * τ⁻¹), hi, toAdd_one, ZMod.val_zero, pow_zero, one_mul]
    have heq1 : σ * τ⁻¹ = 1 := hLgen (σ * τ⁻¹) hfix
    exact eq_of_mul_inv_eq_one heq1
  have hcard_le : Nat.card ((L ≃ₐ[F] L) →* Multiplicative (ZMod q)) ≤ q ^ m :=
    card_hom_le_of_inj_fin_zmod Φ hΦ_inj
  -- Construct injection Ψ : (Fin (m + 1) → ZMod q) → ((L ≃ₐ[F] L) →* Multiplicative (ZMod q))
  let Ψ : (Fin (m + 1) → ZMod q) → ((L ≃ₐ[F] L) →* Multiplicative (ZMod q)) := fun v =>
    { toFun := fun σ => (χβ σ) ^ (v 0).val * ∏ i : Fin m, (χα i σ) ^ (v i.succ).val
      map_one' := by simp
      map_mul' := fun σ τ => by
        apply Multiplicative.toAdd.injective
        simp only [map_mul, toAdd_mul, toAdd_prod, toAdd_pow, nsmul_eq_mul, mul_add,
          Finset.sum_add_distrib]
        ring }
  have hΨ_inj : Function.Injective Ψ := by
    intro v w hvw
    let d : Fin (m + 1) → ZMod q := v - w
    have hd_triv : ∀ σ : L ≃ₐ[F] L, Ψ d σ = 1 := by
      intro σ
      have hσ : Ψ v σ = Ψ w σ := congrArg (fun f => f σ) hvw
      have hσ_add : Multiplicative.toAdd (Ψ v σ) = Multiplicative.toAdd (Ψ w σ) :=
        congrArg Multiplicative.toAdd hσ
      apply Multiplicative.toAdd.injective
      rw [toAdd_one]
      have hsub_add : Multiplicative.toAdd (Ψ d σ) =
          Multiplicative.toAdd (Ψ v σ) - Multiplicative.toAdd (Ψ w σ) := by
        simp only [Ψ, d, Pi.sub_apply, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_mul, toAdd_prod,
          toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, sub_mul, Finset.sum_sub_distrib]
        ring
      rw [hsub_add, hσ_add, sub_self]
    -- Form γ = β^(d 0).val * ∏ α_i^(d i.succ).val ∈ L, fixed by all σ ∈ Gal(L/F)
    let γ : L := (⟨β, hβL⟩ : L) ^ (d 0).val * ∏ i : Fin m, (⟨α i, hαL i⟩ : L) ^ (d i.succ).val
    have hγ_fix : ∀ σ : L ≃ₐ[F] L, σ γ = γ := by
      intro σ
      apply Subtype.ext
      have hσγ : (σ γ : M) =
          (ζ ^ (Multiplicative.toAdd (χβ σ)).val * β) ^ (d 0).val *
          ∏ i : Fin m, (ζ ^ (Multiplicative.toAdd (χα i σ)).val * α i) ^ (d i.succ).val := by
        simp only [γ, map_mul, map_pow, map_prod]
        have hcoe : ∀ (x y : L), ((x * y : L) : M) = (x : M) * (y : M) := fun _ _ => rfl
        have hcoe_pow : ∀ (x : L) (k : ℕ), ((x ^ k : L) : M) = (x : M) ^ k := fun _ _ => by simp
        have hcoe_prod : ∀ (f : Fin m → L), ((∏ i, f i : L) : M) = ∏ i, (f i : M) := fun _ => by simp
        rw [hcoe, hcoe_pow, hcoe_prod]
        simp_rw [hcoe_pow, hχβ σ, hχα _ σ]
      rw [hσγ]
      simp_rw [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hexp : ((Multiplicative.toAdd (χβ σ)).val * (d 0).val +
          ∑ i : Fin m, (Multiplicative.toAdd (χα i σ)).val * (d i.succ).val) ≡ 0 [MOD q] := by
        have h0 : Multiplicative.toAdd (Ψ d σ) = 0 := by rw [hd_triv σ, toAdd_one]
        have hcalc : Multiplicative.toAdd (Ψ d σ) =
            ((Multiplicative.toAdd (χβ σ)).val * (d 0).val +
              ∑ i : Fin m, (Multiplicative.toAdd (χα i σ)).val * (d i.succ).val : ℕ) := by
          simp only [Ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_mul, toAdd_prod, toAdd_pow,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun i _ => by ring
        rw [hcalc] at h0
        exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      have hζ1 : ζ ^ ((Multiplicative.toAdd (χβ σ)).val * (d 0).val) *
          ζ ^ (∑ i : Fin m, (Multiplicative.toAdd (χα i σ)).val * (d i.succ).val) = 1 := by
        rw [← pow_add, hζ_pow_mod _ _ hexp, pow_zero]
      have hrearr : ζ ^ ((Multiplicative.toAdd (χβ σ)).val * (d 0).val) * β ^ (d 0).val *
          (ζ ^ (∑ i : Fin m, (Multiplicative.toAdd (χα i σ)).val * (d i.succ).val) *
            ∏ i : Fin m, α i ^ (d i.succ).val) =
          (ζ ^ ((Multiplicative.toAdd (χβ σ)).val * (d 0).val) *
            ζ ^ (∑ i : Fin m, (Multiplicative.toAdd (χα i σ)).val * (d i.succ).val)) *
          (β ^ (d 0).val * ∏ i : Fin m, α i ^ (d i.succ).val) := by ring
      rw [hrearr, hζ1, one_mul]
      simp [γ]
    -- Since IsGalois F L, γ ∈ fixedField ⊤ = ⊥, so γ ∈ F!
    have hγ_mem_fixed : γ ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) :=
      fun ⟨σ, _⟩ => hγ_fix σ
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hγ_mem_fixed
    obtain ⟨γF, hγF⟩ := hγ_mem_fixed
    -- Compute γF ^ q in F and take Algebra.norm ℚ
    let M_nat : ℕ := q₀ ^ (d 0).val * ∏ i : Fin m, (q₀ ^ e i * r i) ^ (d i.succ).val
    have hγF_pow : γF ^ q = (M_nat : F) := by
      have hM : ((γF ^ q : F) : M) = ((M_nat : F) : M) := by
        have h1 : (γF : M) = (γ : M) := by
          have := congrArg Subtype.val hγF
          rwa [hFL_alg] at this
        have h2 : ((γF ^ q : F) : M) = (γ : M) ^ q := by
          change (γF : M) ^ q = _
          rw [h1]
        rw [h2]
        simp only [γ, M_nat]
        push_cast
        rw [mul_pow, ← pow_mul, mul_comm (d 0).val q, pow_mul, hβ,
            ← Finset.prod_pow]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, mul_comm (d i.succ).val q, pow_mul, hα i]
        push_cast
        rfl
      exact Subtype.ext hM
    have hnorm_eq : (Algebra.norm ℚ γF) ^ q = (M_nat : ℚ) ^ Module.finrank ℚ F := by
      rw [← map_pow, hγF_pow]
      have hcast : (M_nat : F) = algebraMap ℚ F (M_nat : ℚ) := by simp
      rw [hcast, Algebra.norm_algebraMap]
    -- Clear rational denominator of Algebra.norm ℚ γF into ℕ
    set z := Algebra.norm ℚ γF
    have hM_pos : 0 < M_nat := by
      refine Nat.mul_pos (pow_pos hq₀.pos _) (Finset.prod_pos fun i _ => ?_)
      exact pow_pos (Nat.mul_pos (pow_pos hq₀.pos _) (hr_prime i).pos) _
    have hz_ne0 : z ≠ 0 := by
      intro h0
      rw [h0, zero_pow hq.ne_zero] at hnorm_eq
      exact (pow_ne_zero _ (Nat.cast_ne_zero.mpr hM_pos.ne')) hnorm_eq.symm
    have hnum_ne0 : z.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz_ne0)
    have hden_ne0 : z.den ≠ 0 := z.den_nz
    have hnat_eq : z.num.natAbs ^ q = z.den ^ q * M_nat ^ Module.finrank ℚ F := by
      have hz_eq : z = (z.num : ℚ) / (z.den : ℚ) := (Rat.num_div_den z).symm
      have hq_rat : ((z.num : ℚ) ^ q) = ((z.den : ℚ) ^ q) * ((M_nat : ℚ) ^ Module.finrank ℚ F) := by
        rw [hz_eq, div_pow] at hnorm_eq
        have hdenq : (z.den : ℚ) ^ q ≠ 0 := pow_ne_zero q (Nat.cast_ne_zero.mpr hden_ne0)
        exact (div_eq_iff hdenq).mp hnorm_eq |> fun h => by linarith
      have hint_eq : (z.num : ℤ) ^ q = ((z.den ^ q * M_nat ^ Module.finrank ℚ F : ℕ) : ℤ) := by
        exact_mod_cast hq_rat
      have habs := congrArg Int.natAbs hint_eq
      rw [Int.natAbs_pow, Int.natAbs_natCast] at habs
      exact habs
    have hcop_F : q.Coprime (Module.finrank ℚ F) := hq.coprime_iff_not_dvd.mpr hFdeg
    -- Show d i.succ = 0 for all i : Fin m via padicValNat (r i)
    have hd_succ : ∀ i : Fin m, d i.succ = 0 := by
      intro i
      have : Fact (r i).Prime := ⟨hr_prime i⟩
      have hval_M : padicValNat (r i) M_nat = (d i.succ).val := by
        have h1 : padicValNat (r i) (q₀ ^ (d 0).val) = 0 := by
          rw [padicValNat.pow,
              padicValNat.eq_zero_of_not_dvd (fun hd => hr_ne i ((Nat.prime_dvd_prime_iff_eq (hr_prime i) hq₀).mp hd)),
              mul_zero]
        have hprod_ne0 : (∏ j : Fin m, (q₀ ^ e j * r j) ^ (d j.succ).val) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ =>
            pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hq₀.ne_zero) (hr_prime j).ne_zero)
        rw [show M_nat = q₀ ^ (d 0).val * ∏ j : Fin m, (q₀ ^ e j * r j) ^ (d j.succ).val from rfl,
            padicValNat.mul (pow_ne_zero _ hq₀.ne_zero) hprod_ne0, h1, zero_add,
            padicValNat_finset_prod Finset.univ _ (fun j _ =>
              pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hq₀.ne_zero) (hr_prime j).ne_zero))]
        rw [Finset.sum_eq_single i]
        · rw [padicValNat.pow,
              padicValNat.mul (pow_ne_zero _ hq₀.ne_zero) (hr_prime i).ne_zero,
              padicValNat.pow,
              padicValNat.eq_zero_of_not_dvd (fun hd => hr_ne i ((Nat.prime_dvd_prime_iff_eq (hr_prime i) hq₀).mp hd)),
              mul_zero, zero_add, padicValNat.self (hr_prime i).one_lt, mul_one]
        · intro j _ hji
          rw [padicValNat.pow,
              padicValNat.mul (pow_ne_zero _ hq₀.ne_zero) (hr_prime j).ne_zero,
              padicValNat.pow,
              padicValNat.eq_zero_of_not_dvd (fun hd => hr_ne i ((Nat.prime_dvd_prime_iff_eq (hr_prime i) hq₀).mp hd)),
              padicValNat.eq_zero_of_not_dvd (fun hd => hji (hr_inj ((Nat.prime_dvd_prime_iff_eq (hr_prime i) (hr_prime j)).mp hd).symm)),
              mul_zero, add_zero, mul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hval_eq := congrArg (padicValNat (r i)) hnat_eq
      rw [padicValNat.pow,
          padicValNat.mul (pow_ne_zero _ hden_ne0) (pow_ne_zero _ hM_pos.ne'),
          padicValNat.pow, padicValNat.pow, hval_M] at hval_eq
      have hdvd : q ∣ Module.finrank ℚ F * (d i.succ).val := by
        have hsub : q * padicValNat (r i) z.num.natAbs - q * padicValNat (r i) z.den =
            Module.finrank ℚ F * (d i.succ).val := by omega
        rw [← hsub, ← Nat.mul_sub]
        exact dvd_mul_right q _
      have hdvd' : q ∣ (d i.succ).val := hcop_F.dvd_of_dvd_mul_left hdvd
      have hval0 : (d i.succ).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd' (ZMod.val_lt _)
      rw [← ZMod.natCast_zmod_val (d i.succ), hval0, Nat.cast_zero]
    -- Now show d 0 = 0 via padicValNat q₀
    have hd0 : d 0 = 0 := by
      have : Fact q₀.Prime := ⟨hq₀⟩
      have hM_simp : M_nat = q₀ ^ (d 0).val := by
        dsimp only [M_nat]
        have hprod1 : (∏ j : Fin m, (q₀ ^ e j * r j) ^ (d j.succ).val) = 1 :=
          Finset.prod_eq_one fun j _ => by rw [hd_succ j, ZMod.val_zero, pow_zero]
        rw [hprod1, mul_one]
      have hval_M : padicValNat q₀ M_nat = (d 0).val := by
        rw [hM_simp, padicValNat.pow, padicValNat.self hq₀.one_lt, mul_one]
      have hval_eq := congrArg (padicValNat q₀) hnat_eq
      rw [padicValNat.pow,
          padicValNat.mul (pow_ne_zero _ hden_ne0) (pow_ne_zero _ hM_pos.ne'),
          padicValNat.pow, padicValNat.pow, hval_M] at hval_eq
      have hdvd : q ∣ Module.finrank ℚ F * (d 0).val := by
        have hsub : q * padicValNat q₀ z.num.natAbs - q * padicValNat q₀ z.den =
            Module.finrank ℚ F * (d 0).val := by omega
        rw [← hsub, ← Nat.mul_sub]
        exact dvd_mul_right q _
      have hdvd' : q ∣ (d 0).val := hcop_F.dvd_of_dvd_mul_left hdvd
      have hval0 : (d 0).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (ZMod.val_lt _)
      rw [← ZMod.natCast_zmod_val (d 0), hval0, Nat.cast_zero]
    funext idx
    refine Fin.cases ?_ ?_ idx
    · exact sub_eq_zero.mp hd0
    · intro i; exact sub_eq_zero.mp (hd_succ i)
  have hfin_hom : Finite ((L ≃ₐ[F] L) →* Multiplicative (ZMod q)) :=
    Finite.of_injective (fun f => (f : (L ≃ₐ[F] L) → Multiplicative (ZMod q))) DFunLike.coe_injective
  have hcard_ge : q ^ (m + 1) ≤ Nat.card ((L ≃ₐ[F] L) →* Multiplicative (ZMod q)) := by
    have hdom : Nat.card (Fin (m + 1) → ZMod q) = q ^ (m + 1) := by
      simp [Nat.card_eq_fintype_card]
    rw [← hdom]
    exact Nat.card_le_card_of_injective Ψ hΨ_inj
  have hlt : q ^ m < q ^ (m + 1) := Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self m)
  omega

private lemma X_pow_sub_C_dvd_of_eval_beta_zero
    {M : Type*} [Field M] [NumberField M]
    {L : IntermediateField ℚ M}
    {q q₀ : ℕ} (hq : q.Prime) (hq₀ : q₀ ≠ 0)
    {ζ : M} (hζ : IsPrimitiveRoot ζ q) (hζL : ζ ∈ L)
    {β : M} (hβ : β ^ q = (q₀ : M)) (hβ_not_mem : β ∉ L)
    (β_int : 𝓞 M) (hβ_int : (β_int : M) = β)
    (iLM : 𝓞 L →+* 𝓞 M) (hiLM : ∀ x : 𝓞 L, ((iLM x : 𝓞 M) : M) = ((x : L) : M))
    (g : Polynomial (𝓞 L)) (hg : Polynomial.eval₂ iLM β_int g = 0) :
    (Polynomial.X ^ q - Polynomial.C (q₀ : 𝓞 L)) ∣ g := by
  -- Step 1: minpoly L β = X ^ q - C (q₀ : L)
  have hβ_int_L : IsIntegral L β := by
    refine ⟨Polynomial.X ^ q - Polynomial.C (q₀ : L), Polynomial.monic_X_pow_sub_C _ hq.ne_zero, ?_⟩
    simp [hβ]
  let f : Polynomial L := minpoly L β
  have hf_monic : f.Monic := minpoly.monic hβ_int_L
  have hf_dvd : f ∣ Polynomial.X ^ q - Polynomial.C (q₀ : L) := by
    refine minpoly.dvd L β ?_
    simp [hβ]
  have hf_deg_pos : 0 < f.natDegree := minpoly.natDegree_pos hβ_int_L
  have hf_deg_le : f.natDegree ≤ q := by
    have hne : (Polynomial.X ^ q - Polynomial.C (q₀ : L)) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero hq.pos _
    calc f.natDegree ≤ (Polynomial.X ^ q - Polynomial.C (q₀ : L)).natDegree :=
          Polynomial.natDegree_le_of_dvd hf_dvd hne
      _ = q := Polynomial.natDegree_X_pow_sub_C
  have hβ_ne0 : β ≠ 0 := by
    intro h0; rw [h0, zero_pow hq.ne_zero] at hβ
    exact (Nat.cast_ne_zero.mpr hq₀) hβ.symm
  -- All roots of X^q - q₀ in M are of the form ζ^j * β
  have hX_split : (Polynomial.X ^ q - Polynomial.C (q₀ : M)) =
      ∏ j : Fin q, (Polynomial.X - Polynomial.C (ζ ^ j.1 * β)) := by
    have hmon1 : (Polynomial.X ^ q - Polynomial.C (q₀ : M)).Monic :=
      Polynomial.monic_X_pow_sub_C _ hq.ne_zero
    have hmon2 : (∏ j : Fin q, (Polynomial.X - Polynomial.C (ζ ^ j.1 * β))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hdeg2 : (∏ j : Fin q, (Polynomial.X - Polynomial.C (ζ ^ j.1 * β))).natDegree = q := by
      rw [Polynomial.natDegree_prod _ _ fun j _ => Polynomial.X_sub_C_ne_zero _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    have hdvd_prod : (∏ j : Fin q, (Polynomial.X - Polynomial.C (ζ ^ j.1 * β))) ∣
        (Polynomial.X ^ q - Polynomial.C (q₀ : M)) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i _ j _ hij
        refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
        refine IsUnit.mk0 _ (sub_ne_zero.mpr fun heq => ?_)
        have := mul_right_cancel₀ hβ_ne0 heq
        exact hij (Fin.ext (hζ.pow_inj i.2 j.2 this))
      · intro j _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_pow,
            ← pow_mul, mul_comm j.1 q, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hβ, sub_self]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon1 hdvd_prod
      (by rw [Polynomial.natDegree_X_pow_sub_C, hdeg2])
  -- Therefore f.map (algebraMap L M) splits and its constant term is ± ζ^s * β^(f.natDegree)
  have hf_map_splits : (f.map (algebraMap L M)).Splits := by
    have hfull : (Polynomial.X ^ q - Polynomial.C (q₀ : M)).Splits := by
      rw [hX_split]
      exact Polynomial.Splits.prod (fun j _ => Polynomial.Splits.X_sub_C _)
    have hdvdM : f.map (algebraMap L M) ∣ Polynomial.X ^ q - Polynomial.C (q₀ : M) := by
      have := Polynomial.map_dvd (algebraMap L M) hf_dvd
      simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using this
    exact Polynomial.Splits.of_dvd hfull (Polynomial.X_pow_sub_C_ne_zero hq.pos _) hdvdM
  have hf_map_eq : f.map (algebraMap L M) =
      ((f.map (algebraMap L M)).roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    have h := Polynomial.Splits.eq_prod_roots hf_map_splits
    have hlc : (f.map (algebraMap L M)).leadingCoeff = 1 :=
      (hf_monic.map (algebraMap L M)).leadingCoeff
    simpa [hlc] using h
  have hroot_form : ∀ r ∈ (f.map (algebraMap L M)).roots, ∃ j : Fin q, r = ζ ^ j.1 * β := by
    intro r hr
    have hroot : Polynomial.IsRoot (f.map (algebraMap L M)) r :=
      (Polynomial.mem_roots (hf_monic.map (algebraMap L M)).ne_zero).mp hr
    have hrootX : Polynomial.IsRoot (Polynomial.X ^ q - Polynomial.C (q₀ : M)) r := by
      have hdvdM : f.map (algebraMap L M) ∣ Polynomial.X ^ q - Polynomial.C (q₀ : M) := by
        have := Polynomial.map_dvd (algebraMap L M) hf_dvd
        simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using this
      obtain ⟨u, hu⟩ := hdvdM
      rw [Polynomial.IsRoot.def, hu, Polynomial.eval_mul, hroot.eq_zero, zero_mul]
    have hrq : (r / β) ^ q = 1 := by
      rw [div_pow]
      have : r ^ q = (q₀ : M) := by
        simpa [Polynomial.IsRoot.def, sub_eq_zero] using hrootX
      rw [this, hβ, div_self (Nat.cast_ne_zero.mpr hq₀)]
    obtain ⟨j, hj⟩ := eq_pow_of_pow_eq_one_of_isPrimitiveRoot hq.pos hζ hrq
    exact ⟨j, by rw [← hj, div_mul_cancel₀ _ hβ_ne0]⟩
  have hprod_roots_form : ∀ s : Multiset M, (∀ r ∈ s, ∃ j : Fin q, r = ζ ^ j.1 * β) →
      ∃ t : ℕ, s.prod = ζ ^ t * β ^ s.card := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | cons a s ih =>
      intro hall
      obtain ⟨j, rfl⟩ := hall a (Multiset.mem_cons_self a s)
      obtain ⟨t, ht⟩ := ih fun r hr => hall r (Multiset.mem_cons_of_mem hr)
      refine ⟨j.1 + t, ?_⟩
      rw [Multiset.prod_cons, Multiset.card_cons, ht, pow_add, pow_succ']
      ring
  obtain ⟨t, ht⟩ := hprod_roots_form (f.map (algebraMap L M)).roots hroot_form
  have hcard_roots : (f.map (algebraMap L M)).roots.card = f.natDegree := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hf_map_splits,
        Polynomial.natDegree_map_eq_of_injective (algebraMap L M).injective]
  have hcoeff0 : ((f.coeff 0 : L) : M) = (-1 : M) ^ f.natDegree * (ζ ^ t * β ^ f.natDegree) := by
    have h0 : Polynomial.eval 0 (f.map (algebraMap L M)) = ((f.coeff 0 : L) : M) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      rfl
    rw [← h0, hf_map_eq, Polynomial.eval_multiset_prod]
    have hmap : Multiset.map (Polynomial.eval 0)
        (Multiset.map (fun r => Polynomial.X - Polynomial.C r) (f.map (algebraMap L M)).roots) =
        Multiset.map (fun r => (-1 : M) * r) (f.map (algebraMap L M)).roots := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun r _ => by simp
    rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.map_id', ht, hcard_roots]
  have hβpow_mem : β ^ f.natDegree ∈ L := by
    have hcoeffL : ((f.coeff 0 : L) : M) ∈ L := (f.coeff 0).2
    have hsign_mem : (-1 : M) ^ f.natDegree ∈ L := pow_mem (neg_mem L.one_mem) _
    have hζt_mem : ζ ^ t ∈ L := pow_mem hζL t
    have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero hq.ne_zero
    have hprod_ne0 : (-1 : M) ^ f.natDegree * ζ ^ t ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hζ_ne0)
    have heq : β ^ f.natDegree = ((f.coeff 0 : L) : M) / ((-1 : M) ^ f.natDegree * ζ ^ t) := by
      rw [hcoeff0]
      field_simp [hprod_ne0]
    rw [heq]
    exact L.div_mem hcoeffL (L.mul_mem hsign_mem hζt_mem)
  have hf_deg_eq : f.natDegree = q := by
    by_contra hne
    have hlt : f.natDegree < q := lt_of_le_of_ne hf_deg_le hne
    have hcop : Nat.Coprime f.natDegree q :=
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hf_deg_pos hlt)).symm
    have hbez : (1 : ℤ) = f.natDegree * Nat.gcdA f.natDegree q + q * Nat.gcdB f.natDegree q := by
      have h := Nat.gcd_eq_gcd_ab f.natDegree q
      rw [hcop.gcd_eq_one] at h
      exact_mod_cast h
    have hβ_eq : β = (β ^ f.natDegree) ^ (Nat.gcdA f.natDegree q) *
        (β ^ q) ^ (Nat.gcdB f.natDegree q) := by
      rw [← zpow_natCast β f.natDegree, ← zpow_natCast β q, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hβ_ne0,
          ← hbez, zpow_one]
    have hβ_in : β ∈ L := by
      rw [hβ_eq]
      exact L.mul_mem (zpow_mem hβpow_mem _) (zpow_mem (by rw [hβ]; exact L.natCast_mem q₀) _)
    exact hβ_not_mem hβ_in
  -- Step 2: Divide g by H = X^q - C q₀ in (𝓞 L)[X]
  let H : Polynomial (𝓞 L) := Polynomial.X ^ q - Polynomial.C (q₀ : 𝓞 L)
  have hH_monic : H.Monic := Polynomial.monic_X_pow_sub_C _ hq.ne_zero
  have hdiv := Polynomial.modByMonic_add_div g H
  set rem := g %ₘ H
  have hrem_zero : rem = 0 := by
    have hrem_eval : Polynomial.eval₂ iLM β_int rem = 0 := by
      have hH_eval : Polynomial.eval₂ iLM β_int H = 0 := by
        apply Subtype.ext
        simp only [H, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C]
        change (β_int : M) ^ q - ((iLM (q₀ : 𝓞 L) : 𝓞 M) : M) = 0
        rw [hβ_int, map_natCast, hβ]
        simp
      have hsum := congrArg (Polynomial.eval₂ iLM β_int) hdiv
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hH_eval, zero_mul, add_zero, hg] at hsum
      exact hsum
    let remL : Polynomial L := rem.map (algebraMap (𝓞 L) L)
    have hremL_aeval : Polynomial.aeval β remL = 0 := by
      have hcomm : (algebraMap L M).comp (algebraMap (𝓞 L) L) =
          (algebraMap (𝓞 M) M).comp iLM := by
        ext x
        exact (hiLM x).symm
      have h1 : Polynomial.aeval β remL = Polynomial.eval₂ ((algebraMap L M).comp (algebraMap (𝓞 L) L)) β rem := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      rw [h1, hcomm, ← hβ_int, ← Polynomial.hom_eval₂ rem iLM (algebraMap (𝓞 M) M) β_int,
          hrem_eval, map_zero]
    have hremL_dvd : f ∣ remL := minpoly.dvd L β hremL_aeval
    have hremL_zero : remL = 0 := by
      by_contra hne
      have hdeg_le : q ≤ remL.natDegree := by
        have h := Polynomial.natDegree_le_of_dvd hremL_dvd hne
        rwa [hf_deg_eq] at h
      have hremL_deg : remL.natDegree = rem.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (𝓞 L) L) rem
      have hrem_lt : rem.degree < H.degree := Polynomial.degree_modByMonic_lt g hH_monic
      have hH_deg : H.degree = (q : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hH_monic.ne_zero, Polynomial.natDegree_X_pow_sub_C]
      have hrem_ne0 : rem ≠ 0 := fun h0 => hne (by simp [remL, h0])
      rw [Polynomial.degree_eq_natDegree hrem_ne0, hH_deg] at hrem_lt
      have hlt : rem.natDegree < q := WithBot.coe_lt_coe.mp hrem_lt
      omega
    exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective (𝓞 L) L)).mp hremL_zero
  rw [hrem_zero, zero_add] at hdiv
  exact ⟨g /ₘ H, hdiv.symm⟩

private lemma exists_nat_mul_mem_ringOfIntegers {L : Type*} [Field L] [NumberField L] (y : L) :
    ∃ (d : ℕ) (c : 𝓞 L), 0 < d ∧ (d : L) * y = (c : L) := by
  let p : Polynomial ℚ := minpoly ℚ y
  have hp_int : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
  have hp_monic : p.Monic := minpoly.monic hp_int
  let n : ℕ := p.natDegree
  let d : ℕ := ∏ k ∈ Finset.range n, (p.coeff k).den
  have hd_pos : 0 < d := Finset.prod_pos fun k _ => (p.coeff k).den_pos
  have hd_dvd : ∀ k < n, (p.coeff k).den ∣ d := fun k hk =>
    Finset.dvd_prod_of_mem (fun j => (p.coeff j).den) (Finset.mem_range.mpr hk)
  let coeffZ : ℕ → ℤ := fun k =>
    if hk : k < n then
      (d ^ (n - k - 1) : ℤ) * ((d / (p.coeff k).den : ℕ) : ℤ) * (p.coeff k).num
    else 0
  have hcoeffZ_cast : ∀ k < n, ((coeffZ k : ℤ) : ℚ) = (d : ℚ) ^ (n - k) * p.coeff k := by
    intro k hk
    simp only [coeffZ, dite_eq_left hk]
    have hmul : (d / (p.coeff k).den) * (p.coeff k).den = d := Nat.div_mul_cancel (hd_dvd k hk)
    have hden_ne0 : ((p.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff k).den_nz
    have hq_eq : p.coeff k = ((p.coeff k).num : ℚ) / ((p.coeff k).den : ℚ) :=
      (Rat.num_div_den (p.coeff k)).symm
    have hexp : n - k = (n - k - 1) + 1 := by omega
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    conv_rhs => rw [hq_eq, hexp, pow_succ]
    have hmulQ : ((d / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) = (d : ℚ) := by
      exact_mod_cast hmul
    rw [← mul_div_assoc, eq_div_iff hden_ne0]
    linear_combination (d : ℚ) ^ (n - k - 1) * ((p.coeff k).num : ℚ) * hmulQ
  let P : Polynomial ℤ := Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (coeffZ k) * Polynomial.X ^ k
  have hP_monic : P.Monic := by
    have hdeg_sum : (∑ k ∈ Finset.range n, Polynomial.C (coeffZ k) * Polynomial.X ^ k).degree <
        (Polynomial.X ^ n : Polynomial ℤ).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    exact (Polynomial.monic_X_pow n).add_of_left hdeg_sum
  have hP_eval : Polynomial.aeval ((d : L) * y) P = 0 := by
    have hp_eval : Polynomial.aeval y p = 0 := minpoly.aeval ℚ y
    have hp_expand : Polynomial.aeval y p =
        y ^ n + ∑ k ∈ Finset.range n, algebraMap ℚ L (p.coeff k) * y ^ k := by
      rw [Polynomial.aeval_eq_sum_range' (n := n + 1) (Nat.lt_succ_self n), Finset.sum_range_succ,
          hp_monic.coeff_natDegree, one_smul, add_comm]
      simp [Algebra.smul_def]
    have hcalc : Polynomial.aeval ((d : L) * y) P = (d : L) ^ n * Polynomial.aeval y p := by
      rw [hp_expand, mul_add, ← mul_pow, Finset.mul_sum]
      simp only [P, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hcastL : (algebraMap ℤ L) (coeffZ k) = (d : L) ^ (n - k) * algebraMap ℚ L (p.coeff k) := by
        have h1 : (algebraMap ℤ L) (coeffZ k) = algebraMap ℚ L ((coeffZ k : ℤ) : ℚ) := by
          simp
        rw [h1, hcoeffZ_cast k hk, map_mul, map_pow, map_natCast]
      rw [hcastL, mul_pow]
      have hpow : (d : L) ^ (n - k) * (d : L) ^ k = (d : L) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk)]
      linear_combination algebraMap ℚ L (p.coeff k) * y ^ k * hpow
    rw [hcalc, hp_eval, mul_zero]
  exact ⟨d, ⟨(d : L) * y, ⟨P, hP_monic, hP_eval⟩⟩, hd_pos, rfl⟩

private lemma exists_denom_mul_mem_eval₂_ringOfIntegers
    {M : Type*} [Field M] [NumberField M]
    (L : IntermediateField ℚ M)
    (β : M) (β_int : 𝓞 M) (hβ_int : (β_int : M) = β)
    (iLM : 𝓞 L →+* 𝓞 M) (hiLM : ∀ x : 𝓞 L, ((iLM x : 𝓞 M) : M) = ((x : L) : M))
    (hgen : Algebra.adjoin L ({β} : Set M) = ⊤) :
    ∃ D : ℕ, 0 < D ∧ ∀ x : 𝓞 M, ∃ g : Polynomial (𝓞 L), Polynomial.eval₂ iLM β_int g = (D : 𝓞 M) * x := by
  classical
  let : NumberField L :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
      to_finiteDimensional := inferInstance }
  have hsingle : ∀ y : M, ∃ (d : ℕ) (g : Polynomial (𝓞 L)), 0 < d ∧
      ((Polynomial.eval₂ iLM β_int g : 𝓞 M) : M) = (d : M) * y := by
    intro y
    have hy : y ∈ Algebra.adjoin L ({β} : Set M) := by rw [hgen]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨f, hf⟩ := hy
    let dk : ℕ → ℕ := fun k => (exists_nat_mul_mem_ringOfIntegers (f.coeff k)).choose
    let ck : ℕ → 𝓞 L := fun k => (exists_nat_mul_mem_ringOfIntegers (f.coeff k)).choose_spec.choose
    have hdk_pos : ∀ k, 0 < dk k := fun k =>
      (exists_nat_mul_mem_ringOfIntegers (f.coeff k)).choose_spec.choose_spec.1
    have hck_eq : ∀ k, (dk k : L) * f.coeff k = (ck k : L) := fun k =>
      (exists_nat_mul_mem_ringOfIntegers (f.coeff k)).choose_spec.choose_spec.2
    let d : ℕ := ∏ k ∈ Finset.range (f.natDegree + 1), dk k
    have hd_pos : 0 < d := Finset.prod_pos fun k _ => hdk_pos k
    let g : Polynomial (𝓞 L) := ∑ k ∈ Finset.range (f.natDegree + 1),
      Polynomial.C (((d / dk k : ℕ) : 𝓞 L) * ck k) * Polynomial.X ^ k
    refine ⟨d, g, hd_pos, ?_⟩
    have hf' : Polynomial.aeval β f = y := hf
    rw [← hf', Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    simp only [g, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X]
    change algebraMap (𝓞 M) M (∑ k ∈ Finset.range (f.natDegree + 1),
      iLM (((d / dk k : ℕ) : 𝓞 L) * ck k) * β_int ^ k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hdiv : (d / dk k) * dk k = d :=
      Nat.div_mul_cancel (Finset.dvd_prod_of_mem dk hk)
    have h1 : algebraMap (𝓞 M) M (iLM (((d / dk k : ℕ) : 𝓞 L) * ck k) * β_int ^ k) =
        (((d / dk k : ℕ) : M) * ((ck k : L) : M)) * β ^ k := by
      rw [map_mul, map_pow]
      change ((iLM (((d / dk k : ℕ) : 𝓞 L) * ck k) : 𝓞 M) : M) * (β_int : M) ^ k = _
      rw [hβ_int, hiLM]
      simp
    rw [h1]
    have hckM : ((ck k : L) : M) = (dk k : M) * ((f.coeff k : L) : M) := by
      have h := congrArg (algebraMap L M) (hck_eq k)
      simpa using h.symm
    rw [hckM]
    have hdM : ((d / dk k : ℕ) : M) * (dk k : M) = (d : M) := by exact_mod_cast hdiv
    change (((d / dk k : ℕ) : M) * ((dk k : M) * ((f.coeff k : L) : M))) * β ^ k =
      (d : M) * (((f.coeff k : L) : M) * β ^ k)
    linear_combination ((f.coeff k : L) : M) * β ^ k * hdM
  let b := NumberField.RingOfIntegers.basis M
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 M)
  let : Fintype ι := inferInstance
  let di : ι → ℕ := fun j => (hsingle (b j : M)).choose
  let gi : ι → Polynomial (𝓞 L) := fun j => (hsingle (b j : M)).choose_spec.choose
  have hdi_pos : ∀ j, 0 < di j := fun j => (hsingle (b j : M)).choose_spec.choose_spec.1
  have hgi_eq : ∀ j, ((Polynomial.eval₂ iLM β_int (gi j) : 𝓞 M) : M) = (di j : M) * (b j : M) :=
    fun j => (hsingle (b j : M)).choose_spec.choose_spec.2
  let D : ℕ := ∏ j : ι, di j
  have hD_pos : 0 < D := Finset.prod_pos fun j _ => hdi_pos j
  refine ⟨D, hD_pos, fun x => ?_⟩
  let g : Polynomial (𝓞 L) :=
    ∑ j : ι, Polynomial.C (((b.repr x j) : 𝓞 L) * ((D / di j : ℕ) : 𝓞 L)) * gi j
  refine ⟨g, ?_⟩
  apply Subtype.ext
  have hx_repr : x = ∑ j : ι, (b.repr x j) • b j := (b.sum_repr x).symm
  have hxM : algebraMap (𝓞 M) M ((D : 𝓞 M) * x) =
      ∑ j : ι, ((b.repr x j : ℤ) : M) * ((D : M) * (b j : M)) := by
    conv_lhs => rw [hx_repr]
    rw [map_mul, map_natCast, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
    change (D : M) * (((b.repr x j : ℤ) : M) * (b j : M)) = _
    ring
  change algebraMap (𝓞 M) M (Polynomial.eval₂ iLM β_int g) = algebraMap (𝓞 M) M ((D : 𝓞 M) * x)
  rw [hxM]
  simp only [g, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdiv : (D / di j) * di j = D :=
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem di (Finset.mem_univ j))
  have hDM : ((D / di j : ℕ) : M) * (di j : M) = (D : M) := by exact_mod_cast hdiv
  have hterm : algebraMap (𝓞 M) M (iLM ((b.repr x j : 𝓞 L) * ((D / di j : ℕ) : 𝓞 L)) *
      Polynomial.eval₂ iLM β_int (gi j)) =
      (((b.repr x j : ℤ) : M) * ((D / di j : ℕ) : M)) * ((di j : M) * (b j : M)) := by
    rw [map_mul]
    change ((iLM ((b.repr x j : 𝓞 L) * ((D / di j : ℕ) : 𝓞 L)) : 𝓞 M) : M) *
      ((Polynomial.eval₂ iLM β_int (gi j) : 𝓞 M) : M) = _
    rw [hiLM, hgi_eq j]
    simp
  rw [hterm]
  linear_combination ((b.repr x j : ℤ) : M) * (b j : M) * hDM

private lemma exists_powerChar_of_dvd {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hdvd : q ∣ p - 1) :
    ∃ χ : (ZMod p)ˣ →* Multiplicative (ZMod q),
      ∀ u : (ZMod p)ˣ, χ u = 1 ↔ ∃ x : (ZMod p)ˣ, x ^ q = u := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  let H := (powMonoidHom (α := (ZMod p)ˣ) q).range
  have hpow_mk : ∀ a b : ℕ, a ≡ b [MOD q] →
      (QuotientGroup.mk (g ^ a) : (ZMod p)ˣ ⧸ H) = QuotientGroup.mk (g ^ b) := by
    intro a b hab
    rw [QuotientGroup.eq]
    have hdiff : (g ^ a)⁻¹ * g ^ b = g ^ ((b : ℤ) - (a : ℤ)) := by
      rw [zpow_sub, zpow_natCast, zpow_natCast, mul_comm]
    rw [hdiff]
    have hq_dvd : (q : ℤ) ∣ (b : ℤ) - (a : ℤ) :=
      Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hab)
    obtain ⟨t, ht⟩ := hq_dvd
    refine ⟨g ^ t, ?_⟩
    change (g ^ t) ^ q = g ^ ((b : ℤ) - (a : ℤ))
    rw [← zpow_natCast (g ^ t) q, ← zpow_mul, mul_comm, ht]
  let toQuot : Multiplicative (ZMod q) →* (ZMod p)ˣ ⧸ H :=
    { toFun := fun z => QuotientGroup.mk (g ^ (Multiplicative.toAdd z).val)
      map_one' := by simp
      map_mul' := fun z₁ z₂ => by
        rw [← QuotientGroup.mk_mul, ← pow_add]
        apply hpow_mk
        have h1 : (((Multiplicative.toAdd (z₁ * z₂)).val : ℕ) : ZMod q) =
            (((Multiplicative.toAdd z₁).val + (Multiplicative.toAdd z₂).val : ℕ) : ZMod q) := by
          simp [toAdd_mul, Nat.cast_add]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1 }
  have hbij : Function.Bijective toQuot := by
    constructor
    · intro z₁ z₂ h
      have hqeq : (QuotientGroup.mk (g ^ (Multiplicative.toAdd z₁).val) : (ZMod p)ˣ ⧸ H) =
          QuotientGroup.mk (g ^ (Multiplicative.toAdd z₂).val) := h
      rw [QuotientGroup.eq] at hqeq
      obtain ⟨x, hx⟩ := hqeq
      change x ^ q = (g ^ (Multiplicative.toAdd z₁).val)⁻¹ * g ^ (Multiplicative.toAdd z₂).val at hx
      obtain ⟨t, rfl⟩ := hg x
      have hzpow : g ^ (t * (q : ℤ)) = g ^ (((Multiplicative.toAdd z₂).val : ℤ) - ((Multiplicative.toAdd z₁).val : ℤ)) := by
        rw [zpow_mul, zpow_natCast, hx, zpow_sub, zpow_natCast, zpow_natCast, mul_comm]
      have hord_dvd : (orderOf g : ℤ) ∣ (((Multiplicative.toAdd z₂).val : ℤ) - ((Multiplicative.toAdd z₁).val : ℤ)) - t * (q : ℤ) := by
        rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, hzpow, mul_inv_cancel]
      have hq_dvd_ord : (q : ℤ) ∣ (orderOf g : ℤ) := by
        rw [hord]; exact_mod_cast hdvd
      have hq_dvd_diff : (q : ℤ) ∣ ((Multiplicative.toAdd z₂).val : ℤ) - ((Multiplicative.toAdd z₁).val : ℤ) := by
        have h1 := dvd_trans hq_dvd_ord hord_dvd
        have h2 : (q : ℤ) ∣ t * (q : ℤ) := dvd_mul_left (q : ℤ) t
        have := dvd_add h1 h2
        simpa using this
      have hmod : (Multiplicative.toAdd z₁).val ≡ (Multiplicative.toAdd z₂).val [MOD q] :=
        Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hq_dvd_diff)
      have hval_eq : (Multiplicative.toAdd z₁).val = (Multiplicative.toAdd z₂).val := by
        have hlt1 := ZMod.val_lt (Multiplicative.toAdd z₁)
        have hlt2 := ZMod.val_lt (Multiplicative.toAdd z₂)
        change (Multiplicative.toAdd z₁).val % q = (Multiplicative.toAdd z₂).val % q at hmod
        rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      apply Multiplicative.toAdd.injective
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd z₁),
          ← ZMod.natCast_zmod_val (Multiplicative.toAdd z₂), hval_eq]
    · intro y
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨t, rfl⟩ := hg u
      refine ⟨Multiplicative.ofAdd (t : ZMod q), ?_⟩
      change (QuotientGroup.mk (g ^ ((t : ZMod q).val)) : (ZMod p)ˣ ⧸ H) = QuotientGroup.mk (g ^ t)
      rw [QuotientGroup.eq]
      have hdiff : (g ^ ((t : ZMod q).val))⁻¹ * g ^ t = g ^ (t - ((t : ZMod q).val : ℤ)) := by
        rw [zpow_sub, zpow_natCast, mul_comm]
      rw [hdiff]
      have hq_dvd : (q : ℤ) ∣ t - ((t : ZMod q).val : ℤ) := by
        have h0 : ((t - ((t : ZMod q).val : ℤ) : ℤ) : ZMod q) = 0 := by
          simp
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      obtain ⟨k, hk⟩ := hq_dvd
      refine ⟨g ^ k, ?_⟩
      change (g ^ k) ^ q = g ^ (t - ((t : ZMod q).val : ℤ))
      rw [← zpow_natCast (g ^ k) q, ← zpow_mul, mul_comm, hk]
  let eqv := MulEquiv.ofBijective toQuot hbij
  let χ : (ZMod p)ˣ →* Multiplicative (ZMod q) := eqv.symm.toMonoidHom.comp (QuotientGroup.mk' H)
  refine ⟨χ, fun u => ?_⟩
  change eqv.symm (QuotientGroup.mk u) = 1 ↔ ∃ x : (ZMod p)ˣ, x ^ q = u
  rw [map_eq_one_iff _ eqv.symm.injective, ← QuotientGroup.mk_one, QuotientGroup.eq, mul_one,
      inv_mem_iff]
  rfl

private lemma subalgebra_inv_mem_of_isIntegral {L M : Type*} [Field L] [Field M] [Algebra L M]
    [Algebra.IsIntegral L M] (A : Subalgebra L M) {y : M} (hy : y ∈ A) : y⁻¹ ∈ A := by
  by_cases hy0 : y = 0
  · rw [hy0, inv_zero]; exact A.zero_mem
  · have hy_int : IsIntegral L y := Algebra.IsIntegral.isIntegral y
    let f := minpoly L y
    have hf_eval : Polynomial.aeval y f = 0 := minpoly.aeval L y
    have hc0 : f.coeff 0 ≠ 0 := by
      intro h0
      have hX_dvd : Polynomial.X ∣ f := Polynomial.X_dvd_iff.mpr h0
      obtain ⟨g, hg⟩ := hX_dvd
      have hirr := minpoly.irreducible hy_int
      rcases hirr.isUnit_or_isUnit hg with hXu | hgu
      · exact Polynomial.not_isUnit_X hXu
      · have hy_zero : y = 0 := by
          have h1 := hf_eval
          rw [hg, map_mul, Polynomial.aeval_X] at h1
          have hg0 : Polynomial.aeval y g ≠ 0 := by
            obtain ⟨c, hc_unit, hc⟩ := Polynomial.isUnit_iff.mp hgu
            rw [← hc, Polynomial.aeval_C]
            exact (map_ne_zero (algebraMap L M)).mpr hc_unit.ne_zero
          exact (mul_eq_zero.mp h1).resolve_right hg0
        exact hy0 hy_zero
    have hsum0 : algebraMap L M (f.coeff 0) +
        y * (∑ k ∈ Finset.range f.natDegree, algebraMap L M (f.coeff (k + 1)) * y ^ k) = 0 := by
      have hexp : Polynomial.aeval y f =
          algebraMap L M (f.coeff 0) +
          ∑ k ∈ Finset.range f.natDegree, algebraMap L M (f.coeff (k + 1)) * y ^ (k + 1) := by
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', pow_zero, add_comm]
        simp only [Algebra.smul_def, mul_one]
      rw [← hf_eval, hexp, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
    have hinv_eq : y⁻¹ = -(algebraMap L M (f.coeff 0)⁻¹) *
        (∑ k ∈ Finset.range f.natDegree, algebraMap L M (f.coeff (k + 1)) * y ^ k) := by
      have hc0M : algebraMap L M (f.coeff 0) ≠ 0 := (map_ne_zero _).mpr hc0
      rw [map_inv₀]
      apply mul_left_cancel₀ hy0
      rw [mul_inv_cancel₀ hy0]
      have h1 : y * (∑ k ∈ Finset.range f.natDegree, algebraMap L M (f.coeff (k + 1)) * y ^ k) =
          -algebraMap L M (f.coeff 0) := eq_neg_of_add_eq_zero_right hsum0
      calc (1 : M) = -(algebraMap L M (f.coeff 0))⁻¹ * (-algebraMap L M (f.coeff 0)) := by
            rw [neg_mul_neg, inv_mul_cancel₀ hc0M]
        _ = -(algebraMap L M (f.coeff 0))⁻¹ *
            (y * ∑ k ∈ Finset.range f.natDegree, algebraMap L M (f.coeff (k + 1)) * y ^ k) := by
            rw [h1]
        _ = y * (-(algebraMap L M (f.coeff 0))⁻¹ *
            ∑ k ∈ Finset.range f.natDegree, algebraMap L M (f.coeff (k + 1)) * y ^ k) := by ring
    rw [hinv_eq]
    refine A.mul_mem (A.neg_mem (A.algebraMap_mem _)) ?_
    refine A.sum_mem fun k _ => A.mul_mem (A.algebraMap_mem _) (A.pow_mem hy k)

private lemma exists_powerChar_of_kummer_fields
    {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    (L : IntermediateField ℚ M) [NumberField L] [IsGalois ℚ L]
    {q m : ℕ} (hq : q.Prime) (q₀ : ℕ) (hq₀ : q₀.Prime)
    (r : Fin m → ℕ) (c : Fin m → ZMod q) (N : ℕ)
    (ζ : M) (hζ : IsPrimitiveRoot ζ q)
    (hζ_root : Polynomial.aeval ζ (Polynomial.cyclotomic q ℚ) = 0)
    (hζL : ζ ∈ L)
    (α : Fin m → M) (hα : ∀ i, α i ^ q = ((q₀ ^ (-c i).val * r i : ℕ) : M))
    (hαL : ∀ i, α i ∈ L)
    (β : M) (hβ : β ^ q = (q₀ : M)) (hβ_not_mem : β ∉ L)
    (hdeg : Module.finrank ℚ L < Module.finrank ℚ M)
    (hgen_M : Algebra.adjoin L ({β} : Set M) = ⊤) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧
      ∃ χ : (ZMod p)ˣ →* Multiplicative (ZMod q),
        (∀ u : (ZMod p)ˣ, χ u = 1 ↔ ∃ x : (ZMod p)ˣ, x ^ q = u) ∧
        (∀ u : (ZMod p)ˣ, (u : ZMod p) = q₀ → χ u = Multiplicative.ofAdd 1) ∧
        (∀ i : Fin m, ∀ u : (ZMod p)ˣ, (u : ZMod p) = r i →
          χ u = Multiplicative.ofAdd (c i)) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let e : Fin m → ℕ := fun i => (-c i).val
  let a : Fin m → ℕ := fun i => q₀ ^ e i * r i
  -- Integral elements and canonical inclusion iLM : 𝓞 L →+* 𝓞 M
  let β_int : 𝓞 M := ⟨β, ⟨Polynomial.X ^ q - Polynomial.C (q₀ : ℤ),
    Polynomial.monic_X_pow_sub_C _ hq.ne_zero, by simp [hβ]⟩⟩
  let ζ_int : 𝓞 L := ⟨⟨ζ, hζL⟩, ⟨Polynomial.X ^ q - Polynomial.C (1 : ℤ),
    Polynomial.monic_X_pow_sub_C _ hq.ne_zero, by
      apply Subtype.ext; simp [hζ.pow_eq_one]⟩⟩
  let α_int : Fin m → 𝓞 L := fun i => ⟨⟨α i, hαL i⟩, ⟨Polynomial.X ^ q - Polynomial.C (a i : ℤ),
    Polynomial.monic_X_pow_sub_C _ hq.ne_zero, by
      apply Subtype.ext
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      have hsub : ((⟨α i, hαL i⟩ ^ q - (algebraMap ℤ L) (a i : ℤ) : L) : M) =
          (α i) ^ q - (a i : M) := by
        simp
      rw [hsub]
      exact sub_eq_zero.mpr (hα i)⟩⟩
  let iLM : 𝓞 L →+* 𝓞 M :=
    { toFun := fun x => ⟨(x.1 : M), IsIntegral.map (IsScalarTower.toAlgHom ℚ L M) x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨D, hD_pos, hD⟩ := exists_denom_mul_mem_eval₂_ringOfIntegers L β β_int rfl iLM (fun _ => rfl) hgen_M
  -- Apply Bauer's Theorem: (splitCompletelyPrimes L \ splitCompletelyPrimes M) is infinite!
  have hinf := infinite_splitCompletelyPrimes_diff L M hdeg
  let S_bad : ℕ := max N (max q (max q₀ (max (NumberField.discr M).natAbs D)))
  obtain ⟨p, ⟨hpL, hpNotM⟩, hp_gt⟩ := hinf.exists_gt S_bad
  have hp : p.Prime := hpL.1
  have : Fact p.Prime := ⟨hp⟩
  have hpN : N < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hpq : q < p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hp_gt
  have hpq₀ : q₀ < p := lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hp_gt
  have hpDiscM : (NumberField.discr M).natAbs < p :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hp_gt
  have hpD : D < p :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hp_gt
  -- Step A: Obtain ring hom φ : 𝓞 L →+* ZMod p from p ∈ splitCompletelyPrimes L
  have hcard_pos : 0 < Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = p} := by
    change 0 < idealNormCount L p
    rw [hpL.2]
    exact Module.finrank_pos
  have hnonempty : Nonempty {I : Ideal (𝓞 L) // Ideal.absNorm I = p} :=
    Nat.card_pos_iff.mp hcard_pos |>.1
  obtain ⟨⟨𝔭, h𝔭_norm⟩⟩ := hnonempty
  have h𝔭_prime : 𝔭.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [h𝔭_norm]; exact hp)
  have hp_mem_𝔭 : (p : 𝓞 L) ∈ 𝔭 := by rw [← h𝔭_norm]; exact Ideal.absNorm_mem 𝔭
  have hchar_quot : CharP (𝓞 L ⧸ 𝔭) p := by
    have hring_p : ((p : ℕ) : 𝓞 L ⧸ 𝔭) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]
      exact hp_mem_𝔭
    have hring_char : ringChar (𝓞 L ⧸ 𝔭) = p := by
      have hdvd : ringChar (𝓞 L ⧸ 𝔭) ∣ p := ringChar.dvd hring_p
      have hne1 : ringChar (𝓞 L ⧸ 𝔭) ≠ 1 := by
        intro h1
        have h01 : (1 : 𝓞 L ⧸ 𝔭) = 0 := by
          have := ringChar.spec (𝓞 L ⧸ 𝔭) 1
          rw [h1] at this
          simpa using this.mpr dvd_rfl
        have : Nontrivial (𝓞 L ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.mpr h𝔭_prime.ne_top
        exact one_ne_zero h01
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
    rw [← hring_char]
    exact ringChar.charP _
  let toQuot : ZMod p →+* 𝓞 L ⧸ 𝔭 := ZMod.castHom dvd_rfl (𝓞 L ⧸ 𝔭)
  have htoQuot_bij : Function.Bijective toQuot := by
    have hcard_q : Nat.card (𝓞 L ⧸ 𝔭) = p := h𝔭_norm
    have hfin_q : Finite (𝓞 L ⧸ 𝔭) := Nat.finite_of_card_ne_zero (by rw [hcard_q]; exact hp.ne_zero)
    let : Fintype (𝓞 L ⧸ 𝔭) := Fintype.ofFinite _
    have hcard_eq : Fintype.card (ZMod p) = Fintype.card (𝓞 L ⧸ 𝔭) := by
      rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard_q]
    exact (Fintype.bijective_iff_injective_and_card toQuot).mpr ⟨toQuot.injective, hcard_eq⟩
  let eQuot : ZMod p ≃+* 𝓞 L ⧸ 𝔭 := RingEquiv.ofBijective toQuot htoQuot_bij
  let φ : 𝓞 L →+* ZMod p := eQuot.symm.toRingHom.comp (Ideal.Quotient.mk 𝔭)
  -- From φ(ζ_int), deduce q ∣ p - 1
  have hq_dvd_pm1 : q ∣ p - 1 := by
    have hζ_pow1 : φ ζ_int ^ q = 1 := by
      rw [← map_pow]
      have h1 : ζ_int ^ q = 1 := by
        apply Subtype.ext; apply Subtype.ext
        change ζ ^ q = 1
        exact hζ.pow_eq_one
      rw [h1, map_one]
    have hζ_sum0 : ∑ j ∈ Finset.range q, φ ζ_int ^ j = 0 := by
      have hsum_int : ∑ j ∈ Finset.range q, ζ_int ^ j = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        have hroot_sum : ∑ j ∈ Finset.range q, ζ ^ j = 0 := by
          have h1 := hζ_root
          rw [Polynomial.cyclotomic_prime ℚ q] at h1
          simpa [Polynomial.aeval_def, Polynomial.eval₂_finsetSum] using h1
        change algebraMap L M (algebraMap (𝓞 L) L (∑ j ∈ Finset.range q, ζ_int ^ j)) = 0
        rw [map_sum, map_sum]
        have hterm : ∀ j : ℕ, algebraMap L M (algebraMap (𝓞 L) L (ζ_int ^ j)) = ζ ^ j := fun j => by
          rw [map_pow, map_pow]; rfl
        simp_rw [hterm]
        exact hroot_sum
      have := congrArg φ hsum_int
      simpa [map_sum, map_pow] using this
    have hζ_ne1 : φ ζ_int ≠ 1 := by
      intro h1
      rw [h1] at hζ_sum0
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hζ_sum0
      exact natCast_ne_zero_of_pos_lt hq.pos hpq hζ_sum0
    have hζ_ne0 : φ ζ_int ≠ 0 := by
      intro h0; rw [h0, zero_pow hq.ne_zero] at hζ_pow1; exact zero_ne_one hζ_pow1
    let uζ : (ZMod p)ˣ := Units.mk0 (φ ζ_int) hζ_ne0
    have huζ_pow : uζ ^ q = 1 := by apply Units.ext; simpa [uζ] using hζ_pow1
    have huζ_ne1 : uζ ≠ 1 := fun h => hζ_ne1 (congrArg Units.val h)
    have hord_dvd : orderOf uζ ∣ q := orderOf_dvd_of_pow_eq_one huζ_pow
    have hord_ne1 : orderOf uζ ≠ 1 := by
      intro h1; exact huζ_ne1 (orderOf_eq_one_iff.mp h1)
    have hord_eq : orderOf uζ = q := (hq.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
    have hdvd_card : orderOf uζ ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rwa [hord_eq, ZMod.card_units] at hdvd_card
  -- From φ(α_int i), every a i is a q-th power in ZMod p
  have ha_pow : ∀ i : Fin m, (φ (α_int i)) ^ q = (a i : ZMod p) := by
    intro i
    rw [← map_pow]
    have h1 : (α_int i) ^ q = (a i : 𝓞 L) := by
      apply Subtype.ext; apply Subtype.ext
      change (α i) ^ q = (a i : M)
      exact hα i
    rw [h1, map_natCast]
  -- Step B: Prove q₀ is NOT a q-th power in ZMod p (else p ∈ splitCompletelyPrimes M!)
  have hq₀_not_pow : ∀ u : ZMod p, u ^ q ≠ (q₀ : ZMod p) := by
    intro u hu
    have heval_uniq : ∀ g₁ g₂ : Polynomial (𝓞 L),
        Polynomial.eval₂ iLM β_int g₁ = Polynomial.eval₂ iLM β_int g₂ →
        Polynomial.eval₂ φ u g₁ = Polynomial.eval₂ φ u g₂ := by
      intro g₁ g₂ heq
      have hdiff0 : Polynomial.eval₂ iLM β_int (g₁ - g₂) = 0 := by
        rw [Polynomial.eval₂_sub, heq, sub_self]
      have hdvd := X_pow_sub_C_dvd_of_eval_beta_zero hq hq₀.ne_zero hζ hζL hβ hβ_not_mem
        β_int rfl iLM (fun _ => rfl) (g₁ - g₂) hdiff0
      obtain ⟨k, hk⟩ := hdvd
      have h0 : Polynomial.eval₂ φ u (g₁ - g₂) = 0 := by
        rw [hk, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
            Polynomial.eval₂_X, Polynomial.eval₂_C, map_natCast, hu, sub_self, zero_mul]
      rw [Polynomial.eval₂_sub] at h0
      exact sub_eq_zero.mp h0
    have hD_ne0 : (D : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hD_pos hpD
    let ψ : 𝓞 M →+* ZMod p :=
      { toFun := fun x => (D : ZMod p)⁻¹ * Polynomial.eval₂ φ u (hD x).choose
        map_one' := by
          have hg1 : Polynomial.eval₂ iLM β_int (Polynomial.C (D : 𝓞 L)) = (D : 𝓞 M) * 1 := by
            simp
          have heq := heval_uniq (hD 1).choose (Polynomial.C (D : 𝓞 L))
            ((hD 1).choose_spec.trans hg1.symm)
          rw [heq, Polynomial.eval₂_C, map_natCast, inv_mul_cancel₀ hD_ne0]
        map_zero' := by
          have hg0 : Polynomial.eval₂ iLM β_int 0 = (D : 𝓞 M) * 0 := by simp
          have heq := heval_uniq (hD 0).choose 0 ((hD 0).choose_spec.trans hg0.symm)
          rw [heq, Polynomial.eval₂_zero, mul_zero]
        map_add' := fun x y => by
          have hgadd : Polynomial.eval₂ iLM β_int ((hD x).choose + (hD y).choose) =
              (D : 𝓞 M) * (x + y) := by
            rw [Polynomial.eval₂_add, (hD x).choose_spec, (hD y).choose_spec, mul_add]
          have heq := heval_uniq (hD (x + y)).choose ((hD x).choose + (hD y).choose)
            ((hD (x + y)).choose_spec.trans hgadd.symm)
          rw [heq, Polynomial.eval₂_add, mul_add]
        map_mul' := fun x y => by
          have h1 : Polynomial.eval₂ iLM β_int (Polynomial.C (D : 𝓞 L) * (hD (x * y)).choose) =
              (D : 𝓞 M) * ((D : 𝓞 M) * (x * y)) := by
            rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_natCast, (hD (x * y)).choose_spec]
          have h2 : Polynomial.eval₂ iLM β_int ((hD x).choose * (hD y).choose) =
              (D : 𝓞 M) * ((D : 𝓞 M) * (x * y)) := by
            rw [Polynomial.eval₂_mul, (hD x).choose_spec, (hD y).choose_spec]
            ring
          have heq := heval_uniq (Polynomial.C (D : 𝓞 L) * (hD (x * y)).choose)
            ((hD x).choose * (hD y).choose) (h1.trans h2.symm)
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_natCast, Polynomial.eval₂_mul] at heq
          have h3 : Polynomial.eval₂ φ u (hD (x * y)).choose =
              (D : ZMod p)⁻¹ * (Polynomial.eval₂ φ u (hD x).choose * Polynomial.eval₂ φ u (hD y).choose) := by
            rw [← heq, inv_mul_cancel_left₀ hD_ne0]
          rw [h3]
          ring }
    -- ψ : 𝓞 M →+* ZMod p is surjective, so ker ψ is a prime ideal of 𝓞 M with absNorm = p!
    have hψ_surj : Function.Surjective ψ := by
      intro z
      refine ⟨(z.val : 𝓞 M), ?_⟩
      rw [map_natCast, ZMod.natCast_zmod_val]
    let 𝔓 : Ideal (𝓞 M) := RingHom.ker ψ
    let eM : 𝓞 M ⧸ 𝔓 ≃+* ZMod p := RingHom.quotientKerEquivOfSurjective hψ_surj
    have h𝔓_norm : Ideal.absNorm 𝔓 = p := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr eM.toEquiv, Nat.card_zmod]
    have h𝔓_prime : 𝔓.IsPrime :=
      Ideal.isPrime_of_irreducible_absNorm (by rw [h𝔓_norm]; exact hp)
    have h𝔓_lies : 𝔓.LiesOver (Ideal.span {(p : ℤ)}) := by
      refine (Ideal.liesOver_span_iff h𝔓_prime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr ?_
      change ψ (algebraMap ℤ (𝓞 M) (p : ℤ)) = 0
      rw [map_natCast, map_natCast, ZMod.natCast_self]
    obtain ⟨hfundM, _, habsM, hunramM⟩ := galois_prime_params M hp
    obtain ⟨hif1M, _⟩ := idealNormCount_prime_eq_iff M hp
    have hndvd_disc : ¬ ((p : ℤ) ∣ NumberField.discr M) := by
      intro hdvd
      have hdvd_nat : p ∣ (NumberField.discr M).natAbs := Int.natCast_dvd.mp hdvd
      have hpos_disc : 0 < (NumberField.discr M).natAbs :=
        Int.natAbs_pos.mpr (NumberField.discr_ne_zero M)
      exact (Nat.not_dvd_of_pos_of_lt hpos_disc hpDiscM) hdvd_nat
    have heM : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 M) = 1 := hunramM hndvd_disc
    have hfM : (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 M) = 1 := by
      have hpow_eq : p ^ (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 M) = p ^ 1 := by
        conv_rhs => rw [pow_one, ← h𝔓_norm]
        exact (habsM 𝔓 h𝔓_prime h𝔓_lies).symm
      exact Nat.pow_right_injective hp.two_le hpow_eq
    have hgM : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 M)).ncard = Module.finrank ℚ M := by
      rw [heM, hfM, mul_one, mul_one] at hfundM; exact hfundM
    exact hpNotM ⟨hp, by rw [hif1M hfM, hgM]⟩
  -- Step C: Construct χ : (ZMod p)ˣ →* Multiplicative (ZMod q) and rescale so χ(q₀) = ofAdd 1
  obtain ⟨χ₀, hχ₀⟩ := exists_powerChar_of_dvd (p := p) (q := q) hq_dvd_pm1
  have hq₀0 : (q₀ : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hq₀.pos hpq₀
  let uq₀ : (ZMod p)ˣ := Units.mk0 (q₀ : ZMod p) hq₀0
  have hd0_ne0 : Multiplicative.toAdd (χ₀ uq₀) ≠ 0 := by
    intro h0
    have h1 : χ₀ uq₀ = 1 := Multiplicative.toAdd.injective (by simpa using h0)
    obtain ⟨x, hx⟩ := (hχ₀ uq₀).mp h1
    exact hq₀_not_pow (x : ZMod p) (by
      have := congrArg Units.val hx
      simpa [uq₀, Units.val_pow_eq_pow_val] using this)
  set d₀ : ZMod q := Multiplicative.toAdd (χ₀ uq₀)
  let χ : (ZMod p)ˣ →* Multiplicative (ZMod q) :=
    { toFun := fun u => Multiplicative.ofAdd (d₀⁻¹ * Multiplicative.toAdd (χ₀ u))
      map_one' := by simp
      map_mul' := fun u v => by
        rw [χ₀.map_mul, toAdd_mul, mul_add, ofAdd_add] }
  refine ⟨p, hpN, hp, χ, ?_, ?_, ?_⟩
  · intro u
    rw [← hχ₀ u]
    change Multiplicative.ofAdd (d₀⁻¹ * Multiplicative.toAdd (χ₀ u)) = 1 ↔ χ₀ u = 1
    constructor
    · intro h
      have hmul0 : d₀⁻¹ * Multiplicative.toAdd (χ₀ u) = 0 := by
        have := congrArg Multiplicative.toAdd h
        simpa using this
      have h0 : Multiplicative.toAdd (χ₀ u) = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero hd0_ne0)
      exact Multiplicative.toAdd.injective (by simpa using h0)
    · intro h
      rw [h, toAdd_one, mul_zero, ofAdd_zero]
  · intro u hu
    have hu_eq : u = uq₀ := Units.ext hu
    rw [hu_eq]
    change Multiplicative.ofAdd (d₀⁻¹ * d₀) = Multiplicative.ofAdd 1
    rw [inv_mul_cancel₀ hd0_ne0]
  · intro i u hu
    have hri0 : (r i : ZMod p) ≠ 0 := by rw [← hu]; exact u.ne_zero
    have hu_eq : u = Units.mk0 (r i : ZMod p) hri0 := Units.ext hu
    rw [hu_eq]
    let uri : (ZMod p)ˣ := Units.mk0 (r i : ZMod p) hri0
    have hai0 : (a i : ZMod p) ≠ 0 := by
      have ha_eq : (a i : ZMod p) = (q₀ : ZMod p) ^ e i * (r i : ZMod p) := by
        simp [a]
      rw [ha_eq]
      exact mul_ne_zero (pow_ne_zero _ hq₀0) hri0
    let uai : (ZMod p)ˣ := Units.mk0 (a i : ZMod p) hai0
    have huai_eq : uai = uq₀ ^ e i * uri := by
      apply Units.ext
      simp [uai, uq₀, uri, a]
    have hx_ne0 : φ (α_int i) ≠ 0 := by
      intro h0
      have h := ha_pow i
      rw [h0, zero_pow hq.ne_zero] at h
      exact hai0 h.symm
    have huai_pow : ∃ x : (ZMod p)ˣ, x ^ q = uai := by
      refine ⟨Units.mk0 (φ (α_int i)) hx_ne0, ?_⟩
      apply Units.ext
      simpa [uai, Units.val_pow_eq_pow_val] using ha_pow i
    have hχ_ai : χ uai = 1 := by
      have h1 : χ₀ uai = 1 := (hχ₀ uai).mpr huai_pow
      change Multiplicative.ofAdd (d₀⁻¹ * Multiplicative.toAdd (χ₀ uai)) = 1
      rw [h1, toAdd_one, mul_zero, ofAdd_zero]
    have hχ_q₀ : χ uq₀ = Multiplicative.ofAdd 1 := by
      change Multiplicative.ofAdd (d₀⁻¹ * d₀) = Multiplicative.ofAdd 1
      rw [inv_mul_cancel₀ hd0_ne0]
    rw [huai_eq, map_mul, map_pow, hχ_q₀] at hχ_ai
    have hsum0 := congrArg Multiplicative.toAdd hχ_ai
    simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one,
      e, ZMod.natCast_zmod_val] at hsum0
    have huri_val : Multiplicative.toAdd (χ uri) = c i := by
      linear_combination hsum0
    exact Multiplicative.toAdd.injective (by simpa [uri] using huri_val)

private theorem exists_prime_gt_powerChar
    {q : ℕ} (hq : q.Prime) (m : ℕ)
    (q₀ : ℕ) (hq₀ : q₀.Prime)
    (r : Fin m → ℕ) (hr_prime : ∀ i, (r i).Prime)
    (hr_inj : Function.Injective r) (hr_ne : ∀ i, r i ≠ q₀)
    (c : Fin m → ZMod q) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧
      ∃ χ : (ZMod p)ˣ →* Multiplicative (ZMod q),
        (∀ u : (ZMod p)ˣ, χ u = 1 ↔ ∃ x : (ZMod p)ˣ, x ^ q = u) ∧
        (∀ u : (ZMod p)ˣ, (u : ZMod p) = q₀ → χ u = Multiplicative.ofAdd 1) ∧
        (∀ i : Fin m, ∀ u : (ZMod p)ˣ, (u : ZMod p) = r i →
          χ u = Multiplicative.ofAdd (c i)) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let e : Fin m → ℕ := fun i => (-c i).val
  let a : Fin m → ℕ := fun i => q₀ ^ e i * r i
  let P_L : Polynomial ℚ :=
    (Polynomial.X ^ q - Polynomial.C (1 : ℚ)) *
    ∏ i : Fin m, (Polynomial.X ^ q - Polynomial.C (a i : ℚ))
  let P_M : Polynomial ℚ := P_L * (Polynomial.X ^ q - Polynomial.C (q₀ : ℚ))
  have hP_M_monic : P_M.Monic := by
    refine Polynomial.Monic.mul (Polynomial.Monic.mul (Polynomial.monic_X_pow_sub_C _ hq.ne_zero) ?_)
      (Polynomial.monic_X_pow_sub_C _ hq.ne_zero)
    exact Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_pow_sub_C _ hq.ne_zero
  have hP_M_ne0 : P_M ≠ 0 := hP_M_monic.ne_zero
  let M := Polynomial.SplittingField P_M
  let : NumberField M :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ M).injective
      to_finiteDimensional := inferInstance }
  have : Normal ℚ M := Polynomial.SplittingField.instNormal P_M
  have : IsGalois ℚ M := ⟨⟩
  have hsplit : (P_M.map (algebraMap ℚ M)).Splits := Polynomial.SplittingField.splits P_M
  -- Find primitive q-th root of unity ζ in M
  have hcyc_dvd : Polynomial.cyclotomic q ℚ ∣ P_M := by
    have h1 : Polynomial.cyclotomic q ℚ ∣ Polynomial.X ^ q - Polynomial.C (1 : ℚ) := by
      simpa using Polynomial.cyclotomic.dvd_X_pow_sub_one q ℚ
    exact h1.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hcyc_deg : 0 < (Polynomial.cyclotomic q ℚ).natDegree := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hq]
    have := hq.two_le; omega
  obtain ⟨ζ, hζ_root⟩ := exists_root_of_dvd_splits hP_M_ne0 hsplit hcyc_dvd hcyc_deg
  have hζ : IsPrimitiveRoot ζ q := by
    have hr : Polynomial.IsRoot (Polynomial.cyclotomic q M) ζ := by
      rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic q (algebraMap ℚ M),
          Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hζ_root
    exact (Polynomial.isRoot_cyclotomic_iff_charZero (n := q) hq.pos).mp hr
  -- Find roots α i of X^q - a i and β of X^q - q₀ in M
  have hα_ex : ∀ i : Fin m, ∃ x : M, x ^ q = (a i : M) := by
    intro i
    have hdvd : (Polynomial.X ^ q - Polynomial.C (a i : ℚ)) ∣ P_M := by
      dsimp only [P_M, P_L]
      exact ((Finset.dvd_prod_of_mem (fun j => Polynomial.X ^ q - Polynomial.C (a j : ℚ))
        (Finset.mem_univ i)).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
    obtain ⟨x, hx⟩ := exists_root_of_dvd_splits hP_M_ne0 hsplit hdvd
      (by rw [Polynomial.natDegree_X_pow_sub_C]; exact hq.pos)
    refine ⟨x, ?_⟩
    simpa [sub_eq_zero] using hx
  let α : Fin m → M := fun i => (hα_ex i).choose
  have hα : ∀ i, (α i) ^ q = (a i : M) := fun i => (hα_ex i).choose_spec
  have hβ_ex : ∃ x : M, x ^ q = (q₀ : M) := by
    obtain ⟨x, hx⟩ := exists_root_of_dvd_splits hP_M_ne0 hsplit (dvd_mul_left _ _)
      (by rw [Polynomial.natDegree_X_pow_sub_C]; exact hq.pos)
    exact ⟨x, by simpa [sub_eq_zero] using hx⟩
  obtain ⟨β, hβ⟩ := hβ_ex
  -- Define intermediate fields F = ℚ(ζ) ≤ L = ℚ(ζ, α₁, ..., αₘ) ≤ M
  let F : IntermediateField ℚ M := IntermediateField.adjoin ℚ ({ζ} : Set M)
  let L : IntermediateField ℚ M := IntermediateField.adjoin ℚ ({ζ} ∪ Set.range α)
  have hζF : ζ ∈ F := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)
  have hζL : ζ ∈ L := IntermediateField.subset_adjoin ℚ _ (Or.inl (Set.mem_singleton ζ))
  have hαL : ∀ i, α i ∈ L := fun i =>
    IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)
  have hFL : F ≤ L := IntermediateField.adjoin_le_iff.mpr (by
    intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact hζL)
  let : NumberField L :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
      to_finiteDimensional := inferInstance }
  -- Prove ¬ q ∣ finrank ℚ F
  have hFdeg : ¬ q ∣ Module.finrank ℚ F := by
    have hζ_int : IsIntegral ℚ ζ := Algebra.IsIntegral.isIntegral ζ
    have hdvd : minpoly ℚ ζ ∣ Polynomial.cyclotomic q ℚ := minpoly.dvd ℚ ζ hζ_root
    have hdeg_le : (minpoly ℚ ζ).natDegree ≤ q - 1 := by
      have h1 := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.cyclotomic_ne_zero q ℚ)
      rwa [Polynomial.natDegree_cyclotomic, Nat.totient_prime hq] at h1
    have hfin_eq : Module.finrank ℚ F = (minpoly ℚ ζ).natDegree :=
      IntermediateField.adjoin.finrank hζ_int
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    have hlt : Module.finrank ℚ F < q := by
      have := hq.two_le; omega
    exact Nat.not_dvd_of_pos_of_lt hpos hlt
  -- Prove Normal ℚ L (hence IsGalois ℚ L) and Normal F L (hence IsGalois F L)
  have hmap_L : ∀ σ : M ≃ₐ[ℚ] M, L.map σ.toAlgHom ≤ L := by
    intro σ
    rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      change σ ζ ∈ L
      have hpow : (σ ζ) ^ q = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
      obtain ⟨j, hj⟩ := eq_pow_of_pow_eq_one_of_isPrimitiveRoot hq.pos hζ hpow
      rw [hj]; exact pow_mem hζL j.1
    · change σ (α i) ∈ L
      have hαi_ne0 : α i ≠ 0 := by
        intro h0; have h := hα i; rw [h0, zero_pow hq.ne_zero] at h
        have ha0 : a i ≠ 0 := mul_ne_zero (pow_ne_zero _ hq₀.ne_zero) (hr_prime i).ne_zero
        exact (Nat.cast_ne_zero.mpr ha0) h.symm
      have hpow : (σ (α i) / α i) ^ q = 1 := by
        rw [div_pow, ← map_pow, hα i, map_natCast, div_self (by
          have ha0 : a i ≠ 0 := mul_ne_zero (pow_ne_zero _ hq₀.ne_zero) (hr_prime i).ne_zero
          exact Nat.cast_ne_zero.mpr ha0)]
      obtain ⟨j, hj⟩ := eq_pow_of_pow_eq_one_of_isPrimitiveRoot hq.pos hζ hpow
      have heq : σ (α i) = ζ ^ j.1 * α i := by rw [← hj, div_mul_cancel₀ _ hαi_ne0]
      rw [heq]; exact L.mul_mem (pow_mem hζL j.1) (hαL i)
  have : Normal ℚ L := IntermediateField.normal_iff_forall_map_le'.mpr hmap_L
  have : IsGalois ℚ L := ⟨⟩
  let : Algebra F L := RingHom.toAlgebra (IntermediateField.inclusion hFL).toRingHom
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Normal F L := Normal.tower_top_of_normal ℚ F L
  have : IsGalois F L := ⟨⟩
  have hLgen : ∀ σ : L ≃ₐ[F] L, (∀ i, σ ⟨α i, hαL i⟩ = ⟨α i, hαL i⟩) → σ = 1 := by
    intro σ hσ
    let E : IntermediateField ℚ M :=
      { carrier := {x : M | ∃ hx : x ∈ L, σ ⟨x, hx⟩ = ⟨x, hx⟩}
        mul_mem' := fun {x y} ⟨hx, hσx⟩ ⟨hy, hσy⟩ =>
          ⟨L.mul_mem hx hy, by
            have hmul : (⟨x * y, L.mul_mem hx hy⟩ : L) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
            rw [hmul, map_mul, hσx, hσy]⟩
        one_mem' := ⟨L.one_mem, map_one σ⟩
        add_mem' := fun {x y} ⟨hx, hσx⟩ ⟨hy, hσy⟩ =>
          ⟨L.add_mem hx hy, by
            have hadd : (⟨x + y, L.add_mem hx hy⟩ : L) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
            rw [hadd, map_add, hσx, hσy]⟩
        zero_mem' := ⟨L.zero_mem, map_zero σ⟩
        algebraMap_mem' := fun r =>
          ⟨L.algebraMap_mem r, by
            have hr : (⟨algebraMap ℚ M r, L.algebraMap_mem r⟩ : L) =
                algebraMap F L (algebraMap ℚ F r) := rfl
            rw [hr, AlgEquiv.commutes]⟩
        inv_mem' := fun {x} ⟨hx, hσx⟩ =>
          ⟨L.inv_mem hx, by
            have hinv : (⟨x⁻¹, L.inv_mem hx⟩ : L) = (⟨x, hx⟩ : L)⁻¹ := rfl
            rw [hinv, map_inv₀, hσx]⟩ }
    have hLE : L ≤ E := IntermediateField.adjoin_le_iff.mpr (by
      rintro y (hy | ⟨i, rfl⟩)
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]
        refine ⟨hζL, ?_⟩
        have hmem : (⟨ζ, hζL⟩ : L) = algebraMap F L ⟨ζ, hζF⟩ := rfl
        rw [hmem, AlgEquiv.commutes]
      · exact ⟨hαL i, hσ i⟩)
    exact AlgEquiv.ext fun x => by
      obtain ⟨_, hx⟩ := hLE x.2
      exact hx
  -- Kummer's non-membership lemma: β ∉ L, hence finrank ℚ L < finrank ℚ M
  have hβ_not_mem : β ∉ L :=
    kummer_beta_not_mem hq hq₀ hr_prime hr_inj hr_ne hζ hα hβ F L hFL hζF hFdeg hαL (fun _ => rfl) hLgen
  have hdeg : Module.finrank ℚ L < Module.finrank ℚ M := by
    have hne : L ≠ ⊤ := fun htop => hβ_not_mem (by rw [htop]; trivial)
    have hlt : L.toSubmodule < (⊤ : Submodule ℚ M) :=
      lt_of_le_of_ne le_top fun h => hne (by ext x; exact SetLike.ext_iff.mp h x)
    calc Module.finrank ℚ L = Module.finrank ℚ L.toSubmodule := rfl
      _ < Module.finrank ℚ (⊤ : Submodule ℚ M) := Submodule.finrank_lt_finrank_of_lt hlt
      _ = Module.finrank ℚ M := finrank_top ℚ M
  -- Show Algebra.adjoin L {β} = ⊤ in M
  have hgen_M : Algebra.adjoin L ({β} : Set M) = ⊤ := by
    let K_sub : IntermediateField ℚ M := IntermediateField.adjoin ℚ (({ζ} ∪ Set.range α) ∪ {β})
    have hK_top : K_sub = ⊤ := by
      have hroots_in : ∀ x ∈ P_M.rootSet M, x ∈ K_sub := by
        intro x hx
        rw [Polynomial.mem_rootSet_of_ne hP_M_ne0] at hx
        simp only [P_M, P_L, map_mul, map_prod, map_sub, map_pow, Polynomial.aeval_X,
          Polynomial.aeval_C, mul_eq_zero] at hx
        have hζK : ζ ∈ K_sub :=
          IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inl (Set.mem_singleton ζ)))
        have hαK : ∀ i, α i ∈ K_sub := fun i =>
          IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inr ⟨i, rfl⟩))
        have hβK : β ∈ K_sub :=
          IntermediateField.subset_adjoin ℚ _ (Or.inr (Set.mem_singleton β))
        rcases hx with (h1 | h2) | h3
        · have hx1 : x ^ q = 1 := sub_eq_zero.mp (by simpa using h1)
          obtain ⟨j, hj⟩ := eq_pow_of_pow_eq_one_of_isPrimitiveRoot hq.pos hζ hx1
          rw [hj]; exact pow_mem hζK j.1
        · rw [Finset.prod_eq_zero_iff] at h2
          obtain ⟨i, _, hi⟩ := h2
          have hxi : x ^ q = (a i : M) := sub_eq_zero.mp (by simpa using hi)
          have hαi_ne0 : α i ≠ 0 := by
            intro h0; have h := hα i; rw [h0, zero_pow hq.ne_zero] at h
            have ha0 : a i ≠ 0 := mul_ne_zero (pow_ne_zero _ hq₀.ne_zero) (hr_prime i).ne_zero
            exact (Nat.cast_ne_zero.mpr ha0) h.symm
          have hratio : (x / α i) ^ q = 1 := by
            rw [div_pow, hxi, hα i, div_self (by
              have ha0 : a i ≠ 0 := mul_ne_zero (pow_ne_zero _ hq₀.ne_zero) (hr_prime i).ne_zero
              exact Nat.cast_ne_zero.mpr ha0)]
          obtain ⟨j, hj⟩ := eq_pow_of_pow_eq_one_of_isPrimitiveRoot hq.pos hζ hratio
          have heq : x = ζ ^ j.1 * α i := by rw [← hj, div_mul_cancel₀ _ hαi_ne0]
          rw [heq]; exact K_sub.mul_mem (pow_mem hζK j.1) (hαK i)
        · have hx0 : x ^ q = (q₀ : M) := sub_eq_zero.mp (by simpa using h3)
          have hβ_ne0 : β ≠ 0 := by
            intro h0; rw [h0, zero_pow hq.ne_zero] at hβ
            exact (Nat.cast_ne_zero.mpr hq₀.ne_zero) hβ.symm
          have hratio : (x / β) ^ q = 1 := by
            rw [div_pow, hx0, hβ, div_self (Nat.cast_ne_zero.mpr hq₀.ne_zero)]
          obtain ⟨j, hj⟩ := eq_pow_of_pow_eq_one_of_isPrimitiveRoot hq.pos hζ hratio
          have heq : x = ζ ^ j.1 * β := by rw [← hj, div_mul_cancel₀ _ hβ_ne0]
          rw [heq]; exact K_sub.mul_mem (pow_mem hζK j.1) hβK
      have htop_adjoin : Algebra.adjoin ℚ (P_M.rootSet M) = ⊤ :=
        Polynomial.IsSplittingField.adjoin_rootSet M P_M
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin ℚ (P_M.rootSet M) := by rw [htop_adjoin]; trivial
      have hsub : Algebra.adjoin ℚ (P_M.rootSet M) ≤ K_sub.toSubalgebra :=
        Algebra.adjoin_le hroots_in
      exact hsub hx
    rw [eq_top_iff]
    intro x _
    have hxK : x ∈ K_sub := by rw [hK_top]; trivial
    -- Show Algebra.adjoin L {β} is closed under inv (since every element of M is integral over L)
    let A : Subalgebra L M := Algebra.adjoin L ({β} : Set M)
    let E : IntermediateField ℚ M :=
      { A.restrictScalars ℚ with
        inv_mem' := fun _ hy => subalgebra_inv_mem_of_isIntegral A hy }
    have hK_le_E : K_sub ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ((hy | ⟨i, rfl⟩) | hy)
      · rw [Set.mem_singleton_iff] at hy; rw [hy]
        exact A.algebraMap_mem ⟨ζ, hζL⟩
      · exact A.algebraMap_mem ⟨α i, hαL i⟩
      · rw [Set.mem_singleton_iff] at hy; rw [hy]
        exact Algebra.subset_adjoin (Set.mem_singleton β)
    exact hK_le_E hxK
  exact exists_powerChar_of_kummer_fields L hq q₀ hq₀ r c N ζ hζ hζ_root hζL α hα hαL β hβ hβ_not_mem hdeg hgen_M

end KummerBauer

/-! ### Part 4: `erdos_436.variants.ge_four` (Graham 1964) -/

private lemma isPowerResidue_iff_powerChar_eq_one {q p a : ℕ} [Fact p.Prime] (hq : 0 < q)
    (χ : (ZMod p)ˣ →* Multiplicative (ZMod q))
    (hχ : ∀ u : (ZMod p)ˣ, χ u = 1 ↔ ∃ x : (ZMod p)ˣ, x ^ q = u)
    (ha0 : (a : ZMod p) ≠ 0) :
    IsPowerResidue q p a ↔ χ (Units.mk0 (a : ZMod p) ha0) = 1 := by
  constructor
  · rintro ⟨_, x, hx⟩
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow hq.ne'] at hx
      exact ha0 hx.symm
    refine (hχ _).mpr ⟨Units.mk0 x hx0, ?_⟩
    apply Units.ext
    simpa [Units.val_pow_eq_pow_val] using hx
  · intro h1
    obtain ⟨x, hx⟩ := (hχ _).mp h1
    refine ⟨ha0, (x : ZMod p), ?_⟩
    have := congrArg Units.val hx
    simpa [Units.val_pow_eq_pow_val] using this

private lemma erdos_436_ge_four_prime {q : ℕ} (hq : q.Prime) : runLimsup q 4 = ⊤ := by
  have : Fact q.Prime := ⟨hq⟩
  refine runLimsup_eq_top_of_forall_frequently fun B N => ?_
  let S : Finset ℕ := (Finset.range (B + 4)).filter (fun t => t.Prime ∧ t ≠ 2)
  let eS := S.orderEmbOfFin rfl
  let r : Fin S.card → ℕ := fun i => eS i
  have hr_prime : ∀ i, (r i).Prime := fun i =>
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2.1
  have hr_ne : ∀ i, r i ≠ 2 := fun i =>
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2.2
  have hr_inj : Function.Injective r := eS.injective
  obtain ⟨p, hp_gt, hp, χ, hχ_ker, hχ_two, hχ_r⟩ :=
    exists_prime_gt_powerChar hq S.card 2 Nat.prime_two r hr_prime hr_inj hr_ne
      (fun _ => 0) (max N (B + 4))
  have : Fact p.Prime := ⟨hp⟩
  have hpN : N < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hpB : B + 4 < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  have hχ_odd : ∀ u : ℕ, 1 ≤ u → u ≤ B + 3 → u % 2 = 1 →
      ∀ hu0 : (u : ZMod p) ≠ 0, χ (Units.mk0 (u : ZMod p) hu0) = 1 := by
    intro u
    induction u using Nat.strongRecOn with
    | ind u ih =>
      intro hu1 huB huodd hu0
      by_cases h1 : u = 1
      · subst h1
        have hu_eq : Units.mk0 ((1 : ℕ) : ZMod p) hu0 = 1 := Units.ext (by simp)
        rw [hu_eq, map_one]
      · let t := u.minFac
        have ht_prime : t.Prime := Nat.minFac_prime h1
        have ht_dvd : t ∣ u := Nat.minFac_dvd u
        have ht_le : t ≤ u := Nat.le_of_dvd (by omega) ht_dvd
        have ht_ne2 : t ≠ 2 := by
          intro h2
          rw [h2] at ht_dvd
          omega
        have ht_mem : t ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht_prime, ht_ne2⟩
        have ht_range : t ∈ Set.range eS := by
          rw [Finset.range_orderEmbOfFin S rfl]
          exact ht_mem
        obtain ⟨i, hi⟩ := ht_range
        let v := u / t
        have huv : t * v = u := Nat.mul_div_cancel' ht_dvd
        have hv_lt : v < u := Nat.div_lt_self (by omega) ht_prime.one_lt
        have hv1 : 1 ≤ v := Nat.div_pos ht_le ht_prime.pos
        have hvB : v ≤ B + 3 := le_trans hv_lt.le huB
        have hv_odd : v % 2 = 1 := by
          by_contra hne
          have h2v : 2 ∣ v := Nat.dvd_of_mod_eq_zero (by omega)
          have h2u : 2 ∣ u := by rw [← huv]; exact dvd_mul_of_dvd_right h2v t
          omega
        have ht0 : (t : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt ht_prime.pos (by omega)
        have hv0 : (v : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
        have hmul_u : Units.mk0 (u : ZMod p) hu0 =
            Units.mk0 (t : ZMod p) ht0 * Units.mk0 (v : ZMod p) hv0 := by
          apply Units.ext
          simp only [Units.val_mul, Units.val_mk0, ← Nat.cast_mul, huv]
        rw [hmul_u, map_mul, hχ_r i _ (by simp [r, hi]), ofAdd_zero, one_mul]
        exact ih v hv_lt hv1 hvB hv_odd hv0
  have hnot_mod4 : ∀ a : ℕ, 1 ≤ a → a ≤ B + 3 → a % 4 = 2 → ¬ IsPowerResidue q p a := by
    intro a ha1 haB hamod hres
    have ha0 : (a : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
    have h1 : χ (Units.mk0 (a : ZMod p) ha0) = 1 :=
      (isPowerResidue_iff_powerChar_eq_one hq.pos χ hχ_ker ha0).mp hres
    let v := a / 2
    have hav : 2 * v = a := by omega
    have hv1 : 1 ≤ v := by omega
    have hvB : v ≤ B + 3 := by omega
    have hv_odd : v % 2 = 1 := by omega
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by norm_num) (by omega)
    have hv0 : (v : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
    have hmul_a : Units.mk0 (a : ZMod p) ha0 =
        Units.mk0 ((2 : ℕ) : ZMod p) h20 * Units.mk0 (v : ZMod p) hv0 := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_mk0, ← Nat.cast_mul, hav]
    rw [hmul_a, map_mul, hχ_two _ (by simp), hχ_odd v hv1 hvB hv_odd hv0, mul_one] at h1
    have h10 : (1 : ZMod q) = 0 := by
      have := congrArg Multiplicative.toAdd h1
      simp only [toAdd_ofAdd, toAdd_one] at this
      exact this
    exact one_ne_zero h10
  refine ⟨p, hpN, hp, le_r_of_no_run fun n hn1 hnB hrun => ?_⟩
  let i : ℕ := (6 - n % 4) % 4
  have hi4 : i < 4 := Nat.mod_lt _ (by norm_num)
  have hmod : (n + i) % 4 = 2 := by
    dsimp only [i]
    omega
  exact hnot_mod4 (n + i) (by omega) (by omega) hmod (hrun i hi4)

private lemma erdos_436_ge_four_proof : ∀ k ≥ 2, ∀ l ≥ 4, runLimsup k l = ⊤ := by
  intro k hk l hl
  let q := k.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have htop : runLimsup q 4 = ⊤ := erdos_436_ge_four_prime hq
  have hle : runLimsup q 4 ≤ runLimsup k l :=
    (runLimsup_mono_dvd_left (Nat.minFac_dvd k)).trans (runLimsup_mono_right hl)
  exact eq_top_iff.mpr (htop ▸ hle)

/-- Graham [Gr64g] proved $\Lambda(k, l) = \infty$ for all $k \geq 2$ and $l \geq 4$. -/
theorem erdos_436.variants.ge_four : ∀ k ≥ 2, ∀ l ≥ 4, runLimsup k l = ⊤ :=
  erdos_436_ge_four_proof

/-! ### Part 5: `erdos_436.variants.three_two` (Dunton 1965) -/

private lemma zmod3_eq_two_of_ne_zero_ne_one {x : ZMod 3} (h0 : x ≠ 0) (h1 : x ≠ 1) : x = 2 := by
  fin_cases x
  · exact (h0 rfl).elim
  · exact (h1 rfl).elim
  · rfl

private lemma zmod3_eq_one_of_ne_zero_ne_two {x : ZMod 3} (h0 : x ≠ 0) (h2 : x ≠ 2) : x = 1 := by
  fin_cases x
  · exact (h0 rfl).elim
  · rfl
  · exact (h2 rfl).elim

private lemma erdos_436_three_two_le : runLimsup 3 2 ≤ 77 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine runLimsup_le_of_eventually ⟨79, fun p hp hp79 => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  by_cases h3 : 3 ∣ p - 1
  · by_cases hrun : ∃ n, 1 ≤ n ∧ n ≤ 76 ∧ IsPowerResidue 3 p n ∧ IsPowerResidue 3 p (n + 1)
    · obtain ⟨n, hn1, hn76, hr0, hr1⟩ := hrun
      have hrle : r 3 2 p ≤ n := r_le_of_run hn1 fun i hi => by
        interval_cases i
        · simpa using hr0
        · exact hr1
      exact hrle.trans (by exact_mod_cast (by omega : n ≤ 77))
    · push Not at hrun
      obtain ⟨χ₀, hχ₀⟩ := exists_powerChar_of_dvd (p := p) (q := 3) h3
      let f₀ : ℕ → ZMod 3 := fun a =>
        if ha : (a : ZMod p) ≠ 0 then Multiplicative.toAdd (χ₀ (Units.mk0 (a : ZMod p) ha)) else 0
      have hf₀_res : ∀ a : ℕ, 0 < a → a < p → (IsPowerResidue 3 p a ↔ f₀ a = 0) := by
        intro a ha0 hap
        have hne : (a : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt ha0 hap
        rw [isPowerResidue_iff_powerChar_eq_one (by norm_num : 0 < 3) χ₀ hχ₀ hne]
        simp only [f₀, dite_eq_left hne]
        constructor
        · intro h1; rw [h1, toAdd_one]
        · intro h0; exact Multiplicative.toAdd.injective (by simpa using h0)
      have hf₀_mul : ∀ a b : ℕ, 0 < a → 0 < b → a * b < p → f₀ (a * b) = f₀ a + f₀ b := by
        intro a b ha0 hb0 habp
        have ha : (a : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt ha0 (by nlinarith)
        have hb : (b : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hb0 (by nlinarith)
        have hab : ((a * b : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (Nat.mul_pos ha0 hb0) habp
        simp only [f₀, dite_eq_left ha, dite_eq_left hb, dite_eq_left hab]
        have hu : Units.mk0 ((a * b : ℕ) : ZMod p) hab =
            Units.mk0 (a : ZMod p) ha * Units.mk0 (b : ZMod p) hb := by
          apply Units.ext; simp
        rw [hu, map_mul, toAdd_mul]
      have hf₀_one : f₀ 1 = 0 := by
        have h1 : ((1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by norm_num) (by omega)
        simp only [f₀, dite_eq_left h1]
        have hu : Units.mk0 ((1 : ℕ) : ZMod p) h1 = 1 := Units.ext (by simp)
        rw [hu, map_one, toAdd_one]
      have hf₀_two_ne0 : f₀ 2 ≠ 0 := by
        intro h2
        exact hrun 1 le_rfl (by norm_num) ((hf₀_res 1 (by norm_num) (by omega)).mpr hf₀_one)
          ((hf₀_res 2 (by norm_num) (by omega)).mpr h2)
      let f : ℕ → ZMod 3 := fun a => (f₀ 2)⁻¹ * f₀ a
      have hf_res : ∀ a : ℕ, 0 < a → a < p → (IsPowerResidue 3 p a ↔ f a = 0) := by
        intro a ha0 hap
        rw [hf₀_res a ha0 hap]
        constructor
        · intro h; simp [f, h]
        · intro h
          exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hf₀_two_ne0)
      have hf_mul : ∀ a b : ℕ, 0 < a → 0 < b → a * b < p → f (a * b) = f a + f b := by
        intro a b ha0 hb0 habp
        simp only [f, hf₀_mul a b ha0 hb0 habp, mul_add]
      have hpair_next : ∀ n : ℕ, 1 ≤ n → n ≤ 76 → f n = 0 → f (n + 1) ≠ 0 := by
        intro n hn1 hn76 hfn hfn1
        exact hrun n hn1 hn76
          ((hf_res n (by omega) (by omega)).mpr hfn)
          ((hf_res (n + 1) (by omega) (by omega)).mpr hfn1)
      have hpair_prev : ∀ n : ℕ, 1 ≤ n → n ≤ 76 → f (n + 1) = 0 → f n ≠ 0 := by
        intro n hn1 hn76 hfn1 hfn
        exact hrun n hn1 hn76
          ((hf_res n (by omega) (by omega)).mpr hfn)
          ((hf_res (n + 1) (by omega) (by omega)).mpr hfn1)
      have hf2 : f 2 = 1 := inv_mul_cancel₀ hf₀_two_ne0
      have hf4 : f 4 = 2 := by
        have h := hf_mul 2 2 (by norm_num) (by norm_num) (by omega)
        rw [hf2] at h; exact h.trans rfl
      have hf8 : f 8 = 0 := by
        have h := hf_mul 2 4 (by norm_num) (by norm_num) (by omega)
        rw [hf2, hf4] at h; exact h.trans rfl
      have hf7_ne0 : f 7 ≠ 0 := hpair_prev 7 (by norm_num) (by norm_num) hf8
      have hf9_ne0 : f 9 ≠ 0 := hpair_next 8 (by norm_num) (by norm_num) hf8
      have hf3_ne0 : f 3 ≠ 0 := by
        intro h3z
        have h := hf_mul 3 3 (by norm_num) (by norm_num) (by omega)
        rw [h3z, add_zero] at h
        exact hf9_ne0 h
      have hf27 : f 27 = 0 := by
        have h9 := hf_mul 3 3 (by norm_num) (by norm_num) (by omega)
        have h27 := hf_mul 3 9 (by norm_num) (by norm_num) (by omega)
        rw [h9] at h27
        have h3x : f 3 + (f 3 + f 3) = 0 := by
          have : f 3 + (f 3 + f 3) = (3 : ZMod 3) * f 3 := by ring
          rw [this]
          change (0 : ZMod 3) * f 3 = 0
          exact zero_mul _
        exact h27.trans h3x
      have hf28_ne0 : f 28 ≠ 0 := hpair_next 27 (by norm_num) (by norm_num) hf27
      have hf7 : f 7 = 2 := by
        refine zmod3_eq_two_of_ne_zero_ne_one hf7_ne0 fun h71 => hf28_ne0 ?_
        have h := hf_mul 4 7 (by norm_num) (by norm_num) (by omega)
        rw [hf4, h71] at h
        exact h.trans rfl
      have hf64 : f 64 = 0 := by
        have h := hf_mul 8 8 (by norm_num) (by norm_num) (by omega)
        rw [hf8, add_zero] at h; exact h
      have hf63_ne0 : f 63 ≠ 0 := hpair_prev 63 (by norm_num) (by norm_num) hf64
      have hf3 : f 3 = 1 := by
        refine zmod3_eq_one_of_ne_zero_ne_two hf3_ne0 fun h32 => hf63_ne0 ?_
        have h9 := hf_mul 3 3 (by norm_num) (by norm_num) (by omega)
        have h63 := hf_mul 9 7 (by norm_num) (by norm_num) (by omega)
        rw [h9, h32, hf7] at h63
        exact h63.trans rfl
      have hf12 : f 12 = 0 := by
        have h := hf_mul 4 3 (by norm_num) (by norm_num) (by omega)
        rw [hf4, hf3] at h; exact h.trans rfl
      have hf11_ne0 : f 11 ≠ 0 := hpair_prev 11 (by norm_num) (by norm_num) hf12
      have hf13_ne0 : f 13 ≠ 0 := hpair_next 12 (by norm_num) (by norm_num) hf12
      have hf21 : f 21 = 0 := by
        have h := hf_mul 3 7 (by norm_num) (by norm_num) (by omega)
        rw [hf3, hf7] at h; exact h.trans rfl
      have hf22_ne0 : f 22 ≠ 0 := hpair_next 21 (by norm_num) (by norm_num) hf21
      have hf11 : f 11 = 1 := by
        refine zmod3_eq_one_of_ne_zero_ne_two hf11_ne0 fun h112 => hf22_ne0 ?_
        have h := hf_mul 2 11 (by norm_num) (by norm_num) (by omega)
        rw [hf2, h112] at h; exact h.trans rfl
      have hf26_ne0 : f 26 ≠ 0 := hpair_prev 26 (by norm_num) (by norm_num) hf27
      have hf13 : f 13 = 1 := by
        refine zmod3_eq_one_of_ne_zero_ne_two hf13_ne0 fun h132 => hf26_ne0 ?_
        have h := hf_mul 2 13 (by norm_num) (by norm_num) (by omega)
        rw [hf2, h132] at h; exact h.trans rfl
      have hf77 : f 77 = 0 := by
        have h := hf_mul 7 11 (by norm_num) (by norm_num) (by omega)
        rw [hf7, hf11] at h; exact h.trans rfl
      have hf78 : f 78 = 0 := by
        have h6 := hf_mul 2 3 (by norm_num) (by norm_num) (by omega)
        have h78 := hf_mul 6 13 (by norm_num) (by norm_num) (by omega)
        rw [h6, hf2, hf3, hf13] at h78
        exact h78.trans rfl
      refine r_le_of_run (by norm_num : 1 ≤ 77) fun i hi => ?_
      interval_cases i
      · exact (hf_res 77 (by norm_num) (by omega)).mpr hf77
      · exact (hf_res 78 (by norm_num) (by omega)).mpr hf78
  · -- When ¬ 3 ∣ p - 1, cubing is bijective on (ZMod p)ˣ, so 1 and 2 are both cubic residues
    have hcop : Nat.Coprime 3 (p - 1) := Nat.prime_three.coprime_iff_not_dvd.mpr h3
    have hinj : Function.Injective (fun x : (ZMod p)ˣ => x ^ 3) := by
      intro x y hxy
      dsimp only at hxy
      have hpow : (x * y⁻¹) ^ 3 = 1 := by
        rw [mul_pow, inv_pow, hxy, mul_inv_cancel]
      have hd1 : orderOf (x * y⁻¹) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow
      have hd2 : orderOf (x * y⁻¹) ∣ p - 1 := by
        have := orderOf_dvd_card (x := x * y⁻¹)
        rwa [ZMod.card_units] at this
      have hd_gcd : orderOf (x * y⁻¹) ∣ Nat.gcd 3 (p - 1) := Nat.dvd_gcd hd1 hd2
      rw [hcop.gcd_eq_one] at hd_gcd
      have h1 : x * y⁻¹ = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd_gcd)
      exact mul_inv_eq_one.mp h1
    have hsurj : Function.Surjective (fun x : (ZMod p)ˣ => x ^ 3) :=
      Finite.injective_iff_surjective.mp hinj
    have hall : ∀ a : ℕ, 0 < a → a < p → IsPowerResidue 3 p a := by
      intro a ha0 hap
      have hne : (a : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt ha0 hap
      obtain ⟨x, hx⟩ := hsurj (Units.mk0 (a : ZMod p) hne)
      refine ⟨hne, (x : ZMod p), ?_⟩
      have := congrArg Units.val hx
      simpa [Units.val_pow_eq_pow_val] using this
    have hr1 : r 3 2 p ≤ 1 := r_le_of_run le_rfl fun i hi => hall (1 + i) (by omega) (by omega)
    exact hr1.trans (by exact_mod_cast (by norm_num : 1 ≤ 77))

private def duntonPrimeValNat (q : ℕ) : ℕ :=
  if q = 5 then 0 else if q = 7 ∨ q = 19 then 2 else 1

private def duntonPrimeVal (q : ℕ) : ZMod 3 :=
  (duntonPrimeValNat q : ZMod 3)

private def duntonPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private lemma duntonPrimes_prime : ∀ q ∈ duntonPrimes, q.Prime := by
  intro q hq
  simp only [duntonPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def duntonCerts : List (ℕ × List ℕ) :=
  [(2, [2]), (4, [2, 2]), (6, [2, 3]), (7, [7]), (9, [3, 3]), (11, [11]), (13, [13]),
   (15, [3, 5]), (17, [17]), (19, [19]), (20, [2, 2, 5]), (22, [2, 11]), (24, [2, 2, 2, 3]),
   (26, [2, 13]), (28, [2, 2, 7]), (30, [2, 3, 5]), (32, [2, 2, 2, 2, 2]), (34, [2, 17]),
   (36, [2, 2, 3, 3]), (37, [37]), (39, [3, 13]), (41, [41]), (43, [43]), (45, [3, 3, 5]),
   (47, [47]), (49, [7, 7]), (51, [3, 17]), (53, [53]), (55, [5, 11]), (56, [2, 2, 2, 7]),
   (58, [2, 29]), (59, [59]), (61, [61]), (63, [3, 3, 7]), (65, [5, 13]), (67, [67]),
   (69, [3, 23]), (71, [71]), (73, [73]), (75, [3, 5, 5]), (76, [2, 2, 19])]

private def duntonCertValid (entry : ℕ × List ℕ) : Bool :=
  (entry.2.prod == entry.1) && (entry.2.prod ≤ 77) &&
    ((entry.2.map duntonPrimeValNat).sum % 3 != 0) &&
    entry.2.all (fun q => q ∈ duntonPrimes)

private lemma duntonCerts_valid : duntonCerts.all duntonCertValid = true := rfl

private inductive IsPairChain : ℕ → ℕ → List ℕ → Prop
  | single {lo hi a : ℕ} (hlo : lo ≤ a) (hstep : a ≤ lo + 1) (hhi : hi ≤ a) :
      IsPairChain lo hi [a]
  | cons {lo hi a b : ℕ} {rest : List ℕ} (hlo : lo ≤ a) (hstep : a ≤ lo + 1)
      (htail : IsPairChain (a + 1) hi (b :: rest)) :
      IsPairChain lo hi (a :: b :: rest)

private def isPairChainBool : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => false
  | lo, hi, [a] => decide (lo ≤ a) && decide (a ≤ lo + 1) && decide (hi ≤ a)
  | lo, hi, a :: b :: rest =>
    decide (lo ≤ a) && decide (a ≤ lo + 1) && isPairChainBool (a + 1) hi (b :: rest)

private lemma isPairChain_of_bool :
    ∀ (L : List ℕ) (lo hi : ℕ), isPairChainBool lo hi L = true → IsPairChain lo hi L
  | [], _, _, h => by simp [isPairChainBool] at h
  | [a], lo, hi, h => by
    simp only [isPairChainBool, Bool.and_eq_true, decide_eq_true_eq] at h
    exact IsPairChain.single h.1.1 h.1.2 h.2
  | a :: b :: rest, lo, hi, h => by
    simp only [isPairChainBool, Bool.and_eq_true, decide_eq_true_eq] at h
    exact IsPairChain.cons h.1.1 h.1.2 (isPairChain_of_bool (b :: rest) (a + 1) hi h.2)

private lemma IsPairChain.hits {P : ℕ → Prop} {lo hi : ℕ} {L : List ℕ}
    (hc : IsPairChain lo hi L) (hP : ∀ m ∈ L, P m) :
    ∀ n, lo ≤ n → n ≤ hi → P n ∨ P (n + 1) := by
  induction hc with
  | @single lo hi a hlo hstep hhi =>
    intro n hnlo hnhi
    have hPa : P a := hP a (List.mem_cons_self ..)
    have hcases : n = a ∨ n + 1 = a := by omega
    rcases hcases with rfl | h
    · exact Or.inl hPa
    · exact Or.inr (h ▸ hPa)
  | @cons lo hi a b rest hlo hstep htail ih =>
    intro n hnlo hnhi
    have hPa : P a := hP a (List.mem_cons_self ..)
    by_cases hna : n = a
    · exact Or.inl (hna ▸ hPa)
    · by_cases hna1 : n + 1 = a
      · exact Or.inr (hna1 ▸ hPa)
      · exact ih (fun m hm => hP m (List.mem_cons_of_mem a hm)) n (by omega) hnhi

private lemma duntonCerts_chain : IsPairChain 1 76 (duntonCerts.map Prod.fst) :=
  isPairChain_of_bool _ 1 76 rfl

private lemma eval_list_prod_dunton {f : ℕ → ZMod 3}
    (hf1 : f 1 = 0)
    (hfmul : ∀ a b, 0 < a → 0 < b → a * b ≤ 77 → f (a * b) = f a + f b)
    (hfprime : ∀ q, q.Prime → q ≤ 77 → f q = duntonPrimeVal q) :
    ∀ L : List ℕ, (∀ q ∈ L, q.Prime) → L.prod ≤ 77 →
      f L.prod = ((L.map duntonPrimeValNat).sum : ZMod 3)
  | [], _, _ => by simpa using hf1
  | q :: L, hL, hprod => by
    have hq : q.Prime := hL q (List.mem_cons_self ..)
    have hL' : ∀ r ∈ L, r.Prime := fun r hr => hL r (List.mem_cons_of_mem q hr)
    have hLpos : 0 < L.prod := List.prod_pos fun r hr => (hL' r hr).pos
    have hprod' : q * L.prod ≤ 77 := by simpa [List.prod_cons] using hprod
    have hq_le : q ≤ 77 := le_trans (Nat.le_mul_of_pos_right q hLpos) hprod'
    have hL_le : L.prod ≤ 77 := le_trans (Nat.le_mul_of_pos_left L.prod hq.pos) hprod'
    rw [List.prod_cons, hfmul q L.prod hq.pos hLpos hprod', hfprime q hq hq_le,
        eval_list_prod_dunton hf1 hfmul hfprime L hL' hL_le,
        List.map_cons, List.sum_cons, Nat.cast_add, duntonPrimeVal]

private lemma erdos_436_three_two_ge : ((77 : ℕ) : ℕ∞) ≤ runLimsup 3 2 := by
  refine le_runLimsup_of_frequently (B := 77) fun N => ?_
  let S : Finset ℕ := (Finset.range 78).filter (fun t => t.Prime ∧ t ≠ 2)
  let eS := S.orderEmbOfFin rfl
  let r : Fin S.card → ℕ := fun i => eS i
  have hr_prime : ∀ i, (r i).Prime := fun i =>
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2.1
  have hr_ne : ∀ i, r i ≠ 2 := fun i =>
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2.2
  have hr_inj : Function.Injective r := eS.injective
  obtain ⟨p, hp_gt, hp, χ, hχ_ker, hχ_two, hχ_r⟩ :=
    exists_prime_gt_powerChar Nat.prime_three S.card 2 Nat.prime_two r hr_prime hr_inj hr_ne
      (fun i => duntonPrimeVal (r i)) (max N 78)
  have : Fact p.Prime := ⟨hp⟩
  have hpN : N < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp78 : 78 < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  let f : ℕ → ZMod 3 := fun a =>
    if ha : (a : ZMod p) ≠ 0 then Multiplicative.toAdd (χ (Units.mk0 (a : ZMod p) ha)) else 0
  have hf_res : ∀ a : ℕ, 0 < a → a ≤ 77 → (IsPowerResidue 3 p a ↔ f a = 0) := by
    intro a ha0 ha77
    have hne : (a : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt ha0 (by omega)
    rw [isPowerResidue_iff_powerChar_eq_one (by norm_num : 0 < 3) χ hχ_ker hne]
    simp only [f, dite_eq_left hne]
    constructor
    · intro h1; rw [h1, toAdd_one]
    · intro h0; exact Multiplicative.toAdd.injective (by simpa using h0)
  have hf1 : f 1 = 0 := by
    have h1 : ((1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by norm_num) (by omega)
    simp only [f, dite_eq_left h1]
    have hu : Units.mk0 ((1 : ℕ) : ZMod p) h1 = 1 := Units.ext (by simp)
    rw [hu, map_one, toAdd_one]
  have hfmul : ∀ a b, 0 < a → 0 < b → a * b ≤ 77 → f (a * b) = f a + f b := by
    intro a b ha0 hb0 hab77
    have ha : (a : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt ha0 (by nlinarith)
    have hb : (b : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hb0 (by nlinarith)
    have hab : ((a * b : ℕ) : ZMod p) ≠ 0 :=
      natCast_ne_zero_of_pos_lt (Nat.mul_pos ha0 hb0) (by omega)
    simp only [f, dite_eq_left ha, dite_eq_left hb, dite_eq_left hab]
    have hu : Units.mk0 ((a * b : ℕ) : ZMod p) hab =
        Units.mk0 (a : ZMod p) ha * Units.mk0 (b : ZMod p) hb := by
      apply Units.ext; simp
    rw [hu, map_mul, toAdd_mul]
  have hfprime : ∀ q, q.Prime → q ≤ 77 → f q = duntonPrimeVal q := by
    intro q hq hq77
    have hq0 : (q : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hq.pos (by omega)
    simp only [f, dite_eq_left hq0]
    by_cases h2 : q = 2
    · subst h2
      rw [hχ_two _ (by simp), toAdd_ofAdd]
      decide
    · have hmem : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, h2⟩
      have hrange : q ∈ Set.range eS := by
        rw [Finset.range_orderEmbOfFin S rfl]; exact hmem
      obtain ⟨i, hi⟩ := hrange
      rw [hχ_r i _ (by simp [r, hi]), toAdd_ofAdd]
      simp [r, hi]
  have hhit : ∀ m ∈ duntonCerts.map Prod.fst, f m ≠ 0 := by
    intro m hm
    rw [List.mem_map] at hm
    obtain ⟨⟨m', L⟩, hmem, rfl⟩ := hm
    have hval : duntonCertValid (m', L) = true := List.all_eq_true.mp duntonCerts_valid _ hmem
    simp only [duntonCertValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      bne_iff_ne, ne_eq, List.all_eq_true] at hval
    obtain ⟨⟨⟨hprod_eq, hprod_le⟩, hmod_ne0⟩, hL_mem⟩ := hval
    have hL_prime : ∀ q ∈ L, q.Prime := fun q hq => duntonPrimes_prime q (hL_mem q hq)
    rw [← hprod_eq, eval_list_prod_dunton hf1 hfmul hfprime L hL_prime hprod_le]
    intro h0
    have hdvd : 3 ∣ (L.map duntonPrimeValNat).sum := (ZMod.natCast_eq_zero_iff _ 3).mp h0
    exact hmod_ne0 (Nat.dvd_iff_mod_eq_zero.mp hdvd)
  have hno_pair : ∀ n, 1 ≤ n → n ≤ 76 → f n ≠ 0 ∨ f (n + 1) ≠ 0 :=
    duntonCerts_chain.hits hhit
  refine ⟨p, hpN, hp, le_r_of_no_run fun n hn1 hn77 hrun => ?_⟩
  have h0 : f n = 0 := (hf_res n (by omega) (by omega)).mp (by simpa using hrun 0 (by norm_num))
  have h1 : f (n + 1) = 0 := (hf_res (n + 1) (by omega) (by omega)).mp (hrun 1 (by norm_num))
  rcases hno_pair n hn1 (by omega) with h | h
  · exact h h0
  · exact h h1

/-- Dunton [Du65] proved $\Lambda(3, 2) = 77$. -/
theorem erdos_436.variants.three_two : runLimsup 3 2 = 77 :=
  le_antisymm erdos_436_three_two_le erdos_436_three_two_ge

end Erdos436
