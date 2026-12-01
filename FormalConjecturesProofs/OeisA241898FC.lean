module

public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Tactic.Ring

/-!
# Proof of `OeisA241898.conjecture_2`

Every natural number `n` is a sum of four squares of natural numbers none of which equals `7`.

## Proof Overview
1. By Lagrange's four-square theorem (`Nat.sum_four_squares`), write `n = a^2 + b^2 + c^2 + d^2`.
2. If none of `a, b, c, d` is `7`, we are done. Otherwise, by permuting coordinates, it suffices
   to show that for all `b c d : ℤ`, `49 + b^2 + c^2 + d^2` is a sum of four integer squares
   none of which equals `±7`.
3. By negating and sorting `b, c, d` according to their residues mod `7`, we reduce to
   `0 ≤ b % 7 ≤ c % 7 ≤ d % 7 ≤ 3` (20 residue classes mod `7`).
4. For every `(b, c, d) mod 49` in these 20 classes EXCEPT the single 1-parameter family
   `b ≡ 0 (mod 49)`, `c ≡ 1 (mod 7)`, `d ≡ -5 * c (mod 49)`, an explicit Householder reflection
   with `‖v‖^2 ∈ {7, 14}` maps `(7, b, c, d)` to an integer quadruple whose coordinates are
   guaranteed to avoid `±7` purely by their residues mod `7` (or mod `49` when untouched).
5. For the remaining family `b = 49 * B`, `-d = 5 * c + 49 * D`, `c ≡ 1 (mod 7)`, three explicit
   orthogonal integer linear maps of denominator `49` cover all `49` residue pairs
   `(B % 7, D % 7)` with all four output coordinates nonzero mod `7`.
-/

@[expose] public section


namespace OeisA241898

section Helpers

private def Escapes (b c d : ℤ) : Prop :=
  ∃ x y z w : ℤ,
    x.natAbs ≠ 7 ∧ y.natAbs ≠ 7 ∧ z.natAbs ≠ 7 ∧ w.natAbs ≠ 7 ∧
    x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 49 + b ^ 2 + c ^ 2 + d ^ 2

private lemma escapes_of_sq_eq {b c d b' c' d' : ℤ}
    (hsq : b' ^ 2 + c' ^ 2 + d' ^ 2 = b ^ 2 + c ^ 2 + d ^ 2)
    (h : Escapes b' c' d') : Escapes b c d := by
  rcases h with ⟨x, y, z, w, hx, hy, hz, hw, heq⟩
  exact ⟨x, y, z, w, hx, hy, hz, hw, by linarith⟩

private lemma natAbs_ne_seven_of_mod_seven {x : ℤ} (h : x % 7 ≠ 0) : x.natAbs ≠ 7 := by
  omega

private lemma natAbs_ne_seven_of_mod_49 {x : ℤ} (h : x % 49 = 0) : x.natAbs ≠ 7 := by
  omega

/-! ### Part 1: The single exceptional mod-49 family -/

private def badCheckPair (b7 d7 : ℕ) : Bool :=
  let f1 :=
    (b7 + 5 * d7) % 7 != 0 &&
    (6 * b7 + 2 * d7) % 7 != 0 &&
    (5 + 6 * b7 + 2 * d7) % 7 != 0 &&
    (6 + 2 * b7 + 3 * d7) % 7 != 0
  let f2 :=
    (1 + b7 + 5 * d7) % 7 != 0 &&
    (6 + 6 * b7 + 2 * d7) % 7 != 0 &&
    (4 + 6 * b7 + 2 * d7) % 7 != 0 &&
    (1 + 2 * b7 + 3 * d7) % 7 != 0
  let f3 :=
    (1 + 2 * b7 + 3 * d7) % 7 != 0 &&
    (b7 + 5 * d7) % 7 != 0 &&
    (4 + 3 * b7 + d7) % 7 != 0
  f1 || f2 || f3

private lemma badCheckPair_all :
    (List.range 7).all (fun b7 => (List.range 7).all (fun d7 => badCheckPair b7 d7)) = true := by
  decide

private lemma escape_bad_family (B c D : ℤ) (hc : c % 7 = 1) :
    Escapes (49 * B) c (5 * c + 49 * D) := by
  have hB0 : 0 ≤ B % 7 := Int.emod_nonneg B (by decide)
  have hB7 : B % 7 < 7 := Int.emod_lt_of_pos B (by decide)
  have hD0 : 0 ≤ D % 7 := Int.emod_nonneg D (by decide)
  have hD7 : D % 7 < 7 := Int.emod_lt_of_pos D (by decide)
  set b7 : ℕ := (B % 7).toNat
  set d7 : ℕ := (D % 7).toNat
  have hb7_lt : b7 < 7 := by omega
  have hd7_lt : d7 < 7 := by omega
  have hb7_eq : (b7 : ℤ) = B % 7 := by omega
  have hd7_eq : (d7 : ℤ) = D % 7 := by omega
  have hcheck : badCheckPair b7 d7 = true := by
    have h1 := List.all_eq_true.mp badCheckPair_all b7 (List.mem_range.mpr hb7_lt)
    exact List.all_eq_true.mp h1 d7 (List.mem_range.mpr hd7_lt)
  simp only [badCheckPair, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hcheck
  rcases hcheck with (⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨h1, h2⟩, h3⟩
  · refine ⟨-4 + 4 * c + B + 40 * D, 4 + 3 * c - 8 * B + 23 * D,
      4 + c + 20 * B + 16 * D, -1 + 44 * B - 4 * D, ?_, ?_, ?_, ?_, by ring⟩
    · exact natAbs_ne_seven_of_mod_seven (by omega)
    · exact natAbs_ne_seven_of_mod_seven (by omega)
    · exact natAbs_ne_seven_of_mod_seven (by omega)
    · exact natAbs_ne_seven_of_mod_seven (by omega)
  · refine ⟨4 + 4 * c + B + 40 * D, -4 + 3 * c - 8 * B + 23 * D,
      -4 + c + 20 * B + 16 * D, 1 + 44 * B - 4 * D, ?_, ?_, ?_, ?_, by ring⟩
    · exact natAbs_ne_seven_of_mod_seven (by omega)
    · exact natAbs_ne_seven_of_mod_seven (by omega)
    · exact natAbs_ne_seven_of_mod_seven (by omega)
    · exact natAbs_ne_seven_of_mod_seven (by omega)
  · refine ⟨4 * c - 21 * B + 42 * D, -2 + 3 * c + 30 * B + 24 * D,
      6 + c - 6 * B + 5 * D, -3 - 32 * B - 6 * D, ?_, ?_, ?_, ?_, by ring⟩
    · exact natAbs_ne_seven_of_mod_seven (by omega)
    · exact natAbs_ne_seven_of_mod_seven (by omega)
    · exact natAbs_ne_seven_of_mod_seven (by omega)
    · exact natAbs_ne_seven_of_mod_seven (by omega)

/-! ### Part 2: Householder reflections with `‖v‖^2 ∈ {7, 14}` -/

/-- A Householder reflection vector `(v0, v1, v2, v3)` encoded purely in `ℕ` via
`v_i = v_ip - 3` (`v_ip ∈ [0, 6]`), with `is14 = false` for `‖v‖^2 = 7` and `true` for `14`. -/
private structure Refl where
  v0 : ℕ
  v1p : ℕ
  v2p : ℕ
  v3p : ℕ
  is14 : Bool

private def sqShift3 (p : ℕ) : ℕ :=
  if p ≥ 3 then (p - 3) * (p - 3) else (3 - p) * (3 - p)

private def Refl.valid (r : Refl) : Bool :=
  r.v0 ≤ 3 && r.v1p ≤ 6 && r.v2p ≤ 6 && r.v3p ≤ 6 &&
  r.v0 * r.v0 + sqShift3 r.v1p + sqShift3 r.v2p + sqShift3 r.v3p == (if r.is14 then 14 else 7)

private def reflT7 (r : Refl) (s7 : ℕ) : ℕ :=
  if r.is14 then (r.v0 + s7) % 7 else (2 * (r.v0 + s7)) % 7

/-- Pure `ℕ` mod-49-periodic certificate that applying reflection `r` to `(7, b, c, d)`
with `(b % 49, c % 49, d % 49) = (b0, c0, d0)` yields four integer coordinates none of which
can equal `±7`. -/
private def evalRefl (r : Refl) (b0 c0 d0 : ℕ) : Bool :=
  let u := b0 * (r.v1p + 46) + c0 * (r.v2p + 46) + d0 * (r.v3p + 46)
  if u % 7 != 0 then false
  else
    let t7 := reflT7 r ((u / 7) % 7)
    let c0ok := (49 - t7 * r.v0) % 7 != 0
    let c1ok := (b0 + t7 * (10 - r.v1p)) % 7 != 0 || (r.v1p == 3 && b0 == 0)
    let c2ok := (c0 + t7 * (10 - r.v2p)) % 7 != 0 || (r.v2p == 3 && c0 == 0)
    let c3ok := (d0 + t7 * (10 - r.v3p)) % 7 != 0 || (r.v3p == 3 && d0 == 0)
    c0ok && c1ok && c2ok && c3ok

private lemma sqShift3_eq (p : ℕ) (hp : p ≤ 6) :
    ((sqShift3 p : ℕ) : ℤ) = ((p : ℤ) - 3) ^ 2 := by
  unfold sqShift3
  split_ifs with h
  · have : ((p - 3 : ℕ) : ℤ) = (p : ℤ) - 3 := by omega
    push_cast
    rw [this]; ring
  · have : ((3 - p : ℕ) : ℤ) = 3 - (p : ℤ) := by omega
    push_cast
    rw [this]; ring

private lemma refl_norm_eq (r : Refl) (hv : r.valid = true) :
    ((r.v0 : ℤ)) ^ 2 + ((r.v1p : ℤ) - 3) ^ 2 + ((r.v2p : ℤ) - 3) ^ 2 + ((r.v3p : ℤ) - 3) ^ 2 =
      if r.is14 then 14 else 7 := by
  simp only [Refl.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, hsum⟩
  have hcast : (((r.v0 * r.v0 + sqShift3 r.v1p + sqShift3 r.v2p + sqShift3 r.v3p : ℕ) : ℤ)) =
      ((if r.is14 then (14 : ℕ) else 7 : ℕ) : ℤ) := by exact_mod_cast hsum
  push_cast at hcast
  rw [sqShift3_eq r.v1p h1, sqShift3_eq r.v2p h2, sqShift3_eq r.v3p h3] at hcast
  cases h14 : r.is14 <;> simp only [h14, Bool.false_eq_true, ↓reduceIte] at hcast ⊢ <;> linarith

private lemma evalRefl_sound (r : Refl) (hv : r.valid = true) (b c d : ℤ)
    (heval : evalRefl r (b % 49).toNat (c % 49).toNat (d % 49).toNat = true) :
    Escapes b c d := by
  have hnorm := refl_norm_eq r hv
  simp only [Refl.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨hv0, hv1p⟩, hv2p⟩, hv3p⟩, _⟩
  set v0 : ℤ := (r.v0 : ℤ)
  set v1 : ℤ := (r.v1p : ℤ) - 3
  set v2 : ℤ := (r.v2p : ℤ) - 3
  set v3 : ℤ := (r.v3p : ℤ) - 3
  set b0 : ℕ := (b % 49).toNat
  set c0 : ℕ := (c % 49).toNat
  set d0 : ℕ := (d % 49).toNat
  set qb : ℤ := b / 49
  set qc : ℤ := c / 49
  set qd : ℤ := d / 49
  have hb0_eq : (b0 : ℤ) = b % 49 := by
    have := Int.emod_nonneg b (by decide : (49 : ℤ) ≠ 0)
    omega
  have hc0_eq : (c0 : ℤ) = c % 49 := by
    have := Int.emod_nonneg c (by decide : (49 : ℤ) ≠ 0)
    omega
  have hd0_eq : (d0 : ℤ) = d % 49 := by
    have := Int.emod_nonneg d (by decide : (49 : ℤ) ≠ 0)
    omega
  have hb_split : b = 49 * qb + (b0 : ℤ) := by omega
  have hc_split : c = 49 * qc + (c0 : ℤ) := by omega
  have hd_split : d = 49 * qd + (d0 : ℤ) := by omega
  set u : ℕ := b0 * (r.v1p + 46) + c0 * (r.v2p + 46) + d0 * (r.v3p + 46)
  have hu_mod : u % 7 = 0 := by
    by_contra hne
    have htrue : (u % 7 != 0) = true := by simp [hne]
    simp only [evalRefl] at heval
    change (if u % 7 != 0 then false else _) = true at heval
    rw [htrue] at heval
    simp at heval
  have hfalse : (u % 7 != 0) = false := by simp [hu_mod]
  simp only [evalRefl] at heval
  change (if u % 7 != 0 then false else _) = true at heval
  rw [hfalse] at heval
  simp only [Bool.false_eq_true, ↓reduceIte] at heval
  -- Relate `b * v1 + c * v2 + d * v3` to `u`
  set K : ℤ := qb * v1 + qc * v2 + qd * v3 - ((b0 : ℤ) + (c0 : ℤ) + (d0 : ℤ))
  have hdot_u : b * v1 + c * v2 + d * v3 = (u : ℤ) + 49 * K := by
    have hu_cast : (u : ℤ) = (b0 : ℤ) * (v1 + 49) + (c0 : ℤ) * (v2 + 49) + (d0 : ℤ) * (v3 + 49) := by
      simp only [u, v1, v2, v3]
      push_cast
      ring
    rw [hb_split, hc_split, hd_split, hu_cast]
    simp only [K]
    ring
  set s : ℤ := (b * v1 + c * v2 + d * v3) / 7
  have hdiv7 : b * v1 + c * v2 + d * v3 = 7 * s := by omega
  set s7 : ℕ := (u / 7) % 7
  have hs_mod : s % 7 = (s7 : ℤ) := by omega
  set t : ℤ := if r.is14 then v0 + s else 2 * (v0 + s)
  set t7 : ℕ := reflT7 r s7
  have ht_mod : t % 7 = (t7 : ℤ) := by
    cases h14 : r.is14 <;> simp only [t, t7, reflT7, h14, Bool.false_eq_true, ↓reduceIte] <;> omega
  have ht7_lt : t7 < 7 := by
    cases h14 : r.is14 <;> simp only [t7, reflT7, h14, Bool.false_eq_true, ↓reduceIte] <;> omega
  set qt : ℤ := t / 7
  have ht_split : t = 7 * qt + (t7 : ℤ) := by omega
  have hsq_id : (7 - t * v0) ^ 2 + (b - t * v1) ^ 2 + (c - t * v2) ^ 2 + (d - t * v3) ^ 2 =
      49 + b ^ 2 + c ^ 2 + d ^ 2 := by
    cases h14 : r.is14
    · simp only [h14, Bool.false_eq_true, ↓reduceIte] at hnorm
      have ht_eq : t = 2 * (v0 + s) := by simp [t, h14]
      have key : (7 - t * v0) ^ 2 + (b - t * v1) ^ 2 + (c - t * v2) ^ 2 + (d - t * v3) ^ 2 -
          (49 + b ^ 2 + c ^ 2 + d ^ 2) =
          t ^ 2 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 - 7) -
          2 * t * ((b * v1 + c * v2 + d * v3) - 7 * s) +
          7 * t * (t - 2 * (v0 + s)) := by ring
      rw [hnorm, hdiv7, ht_eq] at key
      simp only [sub_self, mul_zero, add_zero] at key
      rw [ht_eq]
      linarith
    · simp only [h14, ↓reduceIte] at hnorm
      have ht_eq : t = v0 + s := by simp [t, h14]
      have key : (7 - t * v0) ^ 2 + (b - t * v1) ^ 2 + (c - t * v2) ^ 2 + (d - t * v3) ^ 2 -
          (49 + b ^ 2 + c ^ 2 + d ^ 2) =
          t ^ 2 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 - 14) -
          2 * t * ((b * v1 + c * v2 + d * v3) - 7 * s) +
          14 * t * (t - (v0 + s)) := by ring
      rw [hnorm, hdiv7, ht_eq] at key
      simp only [sub_self, mul_zero, add_zero] at key
      rw [ht_eq]
      linarith
  -- Extract the four coordinate conditions from `heval`
  change ((49 - t7 * r.v0) % 7 != 0 &&
    ((b0 + t7 * (10 - r.v1p)) % 7 != 0 || (r.v1p == 3 && b0 == 0)) &&
    ((c0 + t7 * (10 - r.v2p)) % 7 != 0 || (r.v2p == 3 && c0 == 0)) &&
    ((d0 + t7 * (10 - r.v3p)) % 7 != 0 || (r.v3p == 3 && d0 == 0))) = true at heval
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at heval
  rcases heval with ⟨⟨⟨hc0ok, hc1ok⟩, hc2ok⟩, hc3ok⟩
  refine ⟨7 - t * v0, b - t * v1, c - t * v2, d - t * v3, ?_, ?_, ?_, ?_, hsq_id⟩
  · -- Coordinate 0: `(49 - t7 * r.v0) % 7 ≠ 0`
    apply natAbs_ne_seven_of_mod_seven
    have hle : t7 * r.v0 ≤ 49 := by nlinarith
    set M0 : ℤ := qt * v0 + 6
    have hrel : 7 - t * v0 = ((49 - t7 * r.v0 : ℕ) : ℤ) - 7 * M0 := by
      have hsub : ((49 - t7 * r.v0 : ℕ) : ℤ) = 49 - (t7 : ℤ) * v0 := by
        rw [Nat.cast_sub hle]; push_cast; rfl
      rw [hsub, ht_split]; simp only [M0]; ring
    omega
  · -- Coordinate 1
    rcases hc1ok with hmod | ⟨hv1_3, hb0_0⟩
    · apply natAbs_ne_seven_of_mod_seven
      set M1 : ℤ := 7 * qb - qt * v1 - (t7 : ℤ)
      have hrel : b - t * v1 = ((b0 + t7 * (10 - r.v1p) : ℕ) : ℤ) + 7 * M1 := by
        have hsub : ((10 - r.v1p : ℕ) : ℤ) = 7 - v1 := by
          have : r.v1p ≤ 10 := by omega
          rw [Nat.cast_sub this]; simp [v1]; ring
        push_cast
        rw [hsub, hb_split, ht_split]; simp only [M1]; ring
      omega
    · apply natAbs_ne_seven_of_mod_49
      have hv1_0 : v1 = 0 := by simp [v1, hv1_3]
      rw [hv1_0]
      omega
  · -- Coordinate 2
    rcases hc2ok with hmod | ⟨hv2_3, hc0_0⟩
    · apply natAbs_ne_seven_of_mod_seven
      set M2 : ℤ := 7 * qc - qt * v2 - (t7 : ℤ)
      have hrel : c - t * v2 = ((c0 + t7 * (10 - r.v2p) : ℕ) : ℤ) + 7 * M2 := by
        have hsub : ((10 - r.v2p : ℕ) : ℤ) = 7 - v2 := by
          have : r.v2p ≤ 10 := by omega
          rw [Nat.cast_sub this]; simp [v2]; ring
        push_cast
        rw [hsub, hc_split, ht_split]; simp only [M2]; ring
      omega
    · apply natAbs_ne_seven_of_mod_49
      have hv2_0 : v2 = 0 := by simp [v2, hv2_3]
      rw [hv2_0]
      omega
  · -- Coordinate 3
    rcases hc3ok with hmod | ⟨hv3_3, hd0_0⟩
    · apply natAbs_ne_seven_of_mod_seven
      set M3 : ℤ := 7 * qd - qt * v3 - (t7 : ℤ)
      have hrel : d - t * v3 = ((d0 + t7 * (10 - r.v3p) : ℕ) : ℤ) + 7 * M3 := by
        have hsub : ((10 - r.v3p : ℕ) : ℤ) = 7 - v3 := by
          have : r.v3p ≤ 10 := by omega
          rw [Nat.cast_sub this]; simp [v3]; ring
        push_cast
        rw [hsub, hd_split, ht_split]; simp only [M3]; ring
      omega
    · apply natAbs_ne_seven_of_mod_49
      have hv3_0 : v3 = 0 := by simp [v3, hv3_3]
      rw [hv3_0]
      omega

/-! ### Part 3: Reflection table for all 20 sorted mod-7 classes `(0 ≤ r1 ≤ r2 ≤ r3 ≤ 3)` -/

/-- Helper constructor taking signed `v1, v2, v3 ∈ [-3, 3]` shifted by `+3`. -/
private def mkR (v0 : ℕ) (v1 v2 v3 : ℤ) (is14 : Bool) : Refl :=
  ⟨v0, (v1 + 3).toNat, (v2 + 3).toNat, (v3 + 3).toNat, is14⟩

private def classRefls (r1 r2 r3 : ℕ) : List Refl :=
  match r1, r2, r3 with
  | 0, 0, 0 => [mkR 1 (-2) (-1) (-1) false, mkR 1 2 1 1 false]
  | 0, 0, 1 => [mkR 1 (-3) (-2) 0 true, mkR 1 3 2 0 true]
  | 0, 0, 2 => [mkR 1 (-3) (-2) 0 true, mkR 1 3 2 0 true]
  | 0, 0, 3 => [mkR 1 (-3) (-2) 0 true, mkR 1 3 2 0 true]
  | 0, 1, 1 => [mkR 1 (-2) (-1) 1 false, mkR 1 2 1 (-1) false]
  | 0, 1, 2 => [mkR 1 (-1) (-2) 1 false, mkR 1 1 2 (-1) false,
                mkR 1 (-1) 2 (-1) false, mkR 1 1 (-2) 1 false]
  | 0, 1, 3 => [mkR 1 (-1) (-1) (-2) false, mkR 1 1 1 2 false,
                mkR 1 (-1) 1 2 false, mkR 1 1 (-1) (-2) false, mkR 1 0 2 (-3) true]
  | 0, 2, 2 => [mkR 1 (-2) (-1) 1 false, mkR 1 2 1 (-1) false,
                mkR 1 (-2) 1 (-1) false, mkR 2 (-1) 1 (-1) false]
  | 0, 2, 3 => [mkR 1 (-1) (-2) (-1) false, mkR 1 1 2 1 false,
                mkR 1 (-1) 2 1 false, mkR 1 1 (-2) (-1) false, mkR 1 0 3 (-2) true]
  | 0, 3, 3 => [mkR 1 (-2) (-1) 1 false, mkR 1 (-2) 1 (-1) false,
                mkR 2 1 (-1) 1 false, mkR 1 2 1 (-1) false, mkR 2 (-1) 1 (-1) false]
  | 1, 1, 1 => [mkR 1 (-1) 2 (-1) false, mkR 1 1 (-2) 1 false,
                mkR 1 (-2) 1 1 false, mkR 1 (-1) (-1) 2 false, mkR 1 1 1 (-2) false]
  | 1, 1, 2 => [mkR 2 (-1) (-1) 1 false, mkR 2 1 1 (-1) false,
                mkR 1 (-3) 0 (-2) true, mkR 1 3 0 2 true, mkR 1 0 3 2 true]
  | 1, 1, 3 => [mkR 1 (-2) (-1) 1 false, mkR 1 (-1) (-2) 1 false,
                mkR 1 0 2 (-3) true, mkR 1 2 0 (-3) true]
  | 1, 2, 2 => [mkR 1 (-1) (-2) (-1) false, mkR 1 1 2 1 false]
  | 1, 2, 3 => [mkR 1 (-3) (-2) 0 true, mkR 1 3 2 0 true,
                mkR 1 0 3 (-2) true, mkR 2 (-1) (-1) 1 false]
  | 1, 3, 3 => [mkR 1 2 0 (-3) true, mkR 1 (-2) 0 3 true,
                mkR 2 (-1) (-1) (-1) false, mkR 1 (-2) 3 0 true]
  | 2, 2, 2 => [mkR 1 (-2) 1 1 false, mkR 1 2 (-1) (-1) false,
                mkR 1 (-1) (-1) 2 false, mkR 1 1 (-2) 1 false]
  | 2, 2, 3 => [mkR 2 (-1) (-1) (-1) false, mkR 2 1 1 1 false,
                mkR 1 0 3 (-2) true, mkR 1 3 0 (-2) true]
  | 2, 3, 3 => [mkR 1 (-1) 1 2 false, mkR 1 1 (-1) (-2) false,
                mkR 1 (-1) 2 1 false, mkR 1 1 (-2) (-1) false, mkR 1 (-3) 0 2 true]
  | 3, 3, 3 => [mkR 1 (-2) 1 1 false, mkR 1 2 (-1) (-1) false,
                mkR 1 (-1) (-1) 2 false, mkR 1 1 1 (-2) false, mkR 1 1 (-2) 1 false]
  | _, _, _ => []

private def checkClass (r1 r2 r3 : ℕ) : Bool :=
  let rs := classRefls r1 r2 r3
  rs.all (fun r => r.valid) &&
  (List.range 7).all (fun bq =>
    (List.range 7).all (fun cq =>
      (List.range 7).all (fun dq =>
        let b0 := r1 + 7 * bq
        let c0 := r2 + 7 * cq
        let d0 := r3 + 7 * dq
        (b0 == 0 && r2 == 1 && (d0 + 5 * c0) % 49 == 0) ||
        rs.any (fun r => evalRefl r b0 c0 d0))))

private def checkAllClasses : Bool :=
  (List.range 4).all (fun r1 =>
    (List.range 4).all (fun r2 =>
      (List.range 4).all (fun r3 =>
        !(r1 ≤ r2 && r2 ≤ r3) || checkClass r1 r2 r3)))

private lemma checkAllClasses_true : checkAllClasses = true := by
  decide +kernel

private lemma escape_normalized (b c d : ℤ)
    (hb0 : 0 ≤ b % 7) (hbc : b % 7 ≤ c % 7) (hcd : c % 7 ≤ d % 7) (hd3 : d % 7 ≤ 3) :
    Escapes b c d := by
  set r1 : ℕ := (b % 7).toNat
  set r2 : ℕ := (c % 7).toNat
  set r3 : ℕ := (d % 7).toNat
  set b0 : ℕ := (b % 49).toNat
  set c0 : ℕ := (c % 49).toNat
  set d0 : ℕ := (d % 49).toNat
  set bq : ℕ := b0 / 7
  set cq : ℕ := c0 / 7
  set dq : ℕ := d0 / 7
  have hr1 : r1 < 4 := by omega
  have hr2 : r2 < 4 := by omega
  have hr3 : r3 < 4 := by omega
  have hord : r1 ≤ r2 ∧ r2 ≤ r3 := by omega
  have hbq : bq < 7 := by omega
  have hcq : cq < 7 := by omega
  have hdq : dq < 7 := by omega
  have hb0_def : b0 = r1 + 7 * bq := by omega
  have hc0_def : c0 = r2 + 7 * cq := by omega
  have hd0_def : d0 = r3 + 7 * dq := by omega
  have hcls : checkClass r1 r2 r3 = true := by
    have h1 := List.all_eq_true.mp checkAllClasses_true r1 (List.mem_range.mpr hr1)
    have h2 := List.all_eq_true.mp h1 r2 (List.mem_range.mpr hr2)
    have h3 := List.all_eq_true.mp h2 r3 (List.mem_range.mpr hr3)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at h3
    rcases h3 with (h | h) | h
    · exact absurd hord.1 h
    · exact absurd hord.2 h
    · exact h
  simp only [checkClass, Bool.and_eq_true] at hcls
  rcases hcls with ⟨hvalid_all, hpts_all⟩
  have hpt1 := List.all_eq_true.mp hpts_all bq (List.mem_range.mpr hbq)
  have hpt2 := List.all_eq_true.mp hpt1 cq (List.mem_range.mpr hcq)
  have hpt3 := List.all_eq_true.mp hpt2 dq (List.mem_range.mpr hdq)
  rw [← hb0_def, ← hc0_def, ← hd0_def] at hpt3
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hpt3
  rcases hpt3 with ⟨⟨hb0_zero, hr2_one⟩, hbad_mod⟩ | ⟨r, hr_mem, hr_eval⟩
  · -- Exceptional family: `b % 49 = 0`, `c % 7 = 1`, `(d + 5 * c) % 49 = 0`
    have hb49 : b % 49 = 0 := by omega
    have hc7 : c % 7 = 1 := by omega
    have hd49 : (-d - 5 * c) % 49 = 0 := by omega
    set B : ℤ := b / 49
    set D : ℤ := (-d - 5 * c) / 49
    have hB : b = 49 * B := by omega
    have hD : -d = 5 * c + 49 * D := by omega
    apply escapes_of_sq_eq (b' := 49 * B) (c' := c) (d' := 5 * c + 49 * D)
    · rw [← hB, ← hD]; ring
    · exact escape_bad_family B c D hc7
  · -- Reflection succeeds!
    have hr_valid : r.valid = true := List.all_eq_true.mp hvalid_all r hr_mem
    exact evalRefl_sound r hr_valid b c d hr_eval

/-! ### Part 4: Normalization and main theorem -/

private def normSign (x : ℤ) : ℤ :=
  if x % 7 ≤ 3 then x else -x

private lemma normSign_sq (x : ℤ) : (normSign x) ^ 2 = x ^ 2 := by
  unfold normSign
  split_ifs <;> ring

private lemma normSign_mod (x : ℤ) : 0 ≤ (normSign x) % 7 ∧ (normSign x) % 7 ≤ 3 := by
  unfold normSign
  split_ifs <;> omega

private lemma escape_seven (b c d : ℤ) : Escapes b c d := by
  set b1 := normSign b
  set c1 := normSign c
  set d1 := normSign d
  have hb1 := normSign_mod b
  have hc1 := normSign_mod c
  have hd1 := normSign_mod d
  have hsq1 : b1 ^ 2 + c1 ^ 2 + d1 ^ 2 = b ^ 2 + c ^ 2 + d ^ 2 := by
    simp only [b1, c1, d1, normSign_sq]
  apply escapes_of_sq_eq hsq1
  -- Sort `(b1, c1, d1)` by `% 7` using three comparisons
  by_cases h1 : b1 % 7 ≤ c1 % 7
  · by_cases h2 : c1 % 7 ≤ d1 % 7
    · exact escape_normalized b1 c1 d1 hb1.1 h1 h2 hd1.2
    · by_cases h3 : b1 % 7 ≤ d1 % 7
      · exact escapes_of_sq_eq (b' := b1) (c' := d1) (d' := c1) (by ring)
          (escape_normalized b1 d1 c1 hb1.1 h3 (by omega) hc1.2)
      · exact escapes_of_sq_eq (b' := d1) (c' := b1) (d' := c1) (by ring)
          (escape_normalized d1 b1 c1 hd1.1 (by omega) h1 hc1.2)
  · by_cases h2 : b1 % 7 ≤ d1 % 7
    · exact escapes_of_sq_eq (b' := c1) (c' := b1) (d' := d1) (by ring)
        (escape_normalized c1 b1 d1 hc1.1 (by omega) h2 hd1.2)
    · by_cases h3 : c1 % 7 ≤ d1 % 7
      · exact escapes_of_sq_eq (b' := c1) (c' := d1) (d' := b1) (by ring)
          (escape_normalized c1 d1 b1 hc1.1 h3 (by omega) hb1.2)
      · exact escapes_of_sq_eq (b' := d1) (c' := c1) (d' := b1) (by ring)
          (escape_normalized d1 c1 b1 hd1.1 (by omega) (by omega) hb1.2)

private lemma nat_of_escapes {n : ℕ} {b c d : ℤ}
    (hn : 49 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ)) :
    ∃ a' b' c' d' : ℕ,
      a' ≠ 7 ∧ b' ≠ 7 ∧ c' ≠ 7 ∧ d' ≠ 7 ∧ a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 = n := by
  rcases escape_seven b c d with ⟨x, y, z, w, hx, hy, hz, hw, heq⟩
  refine ⟨x.natAbs, y.natAbs, z.natAbs, w.natAbs, hx, hy, hz, hw, ?_⟩
  have hcast : ((x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 + w.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
    push_cast
    rw [sq_abs, sq_abs, sq_abs, sq_abs, heq, hn]
  exact Int.ofNat.inj hcast

end Helpers

theorem conjecture_2 :
    ∀ n : ℕ, ∃ a b c d : ℕ,
      a ≠ 7 ∧ b ≠ 7 ∧ c ≠ 7 ∧ d ≠ 7 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  intro n
  rcases Nat.sum_four_squares n with ⟨a, b, c, d, hsum⟩
  by_cases ha : a = 7
  · exact nat_of_escapes (b := b) (c := c) (d := d) (by
      subst ha
      have h : ((7 ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hsum
      push_cast at h
      linarith)
  by_cases hb : b = 7
  · exact nat_of_escapes (b := a) (c := c) (d := d) (by
      subst hb
      have h : ((a ^ 2 + 7 ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hsum
      push_cast at h
      linarith)
  by_cases hc : c = 7
  · exact nat_of_escapes (b := a) (c := b) (d := d) (by
      subst hc
      have h : ((a ^ 2 + b ^ 2 + 7 ^ 2 + d ^ 2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hsum
      push_cast at h
      linarith)
  by_cases hd : d = 7
  · exact nat_of_escapes (b := a) (c := b) (d := c) (by
      subst hd
      have h : ((a ^ 2 + b ^ 2 + c ^ 2 + 7 ^ 2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hsum
      push_cast at h
      linarith)
  exact ⟨a, b, c, d, ha, hb, hc, hd, hsum⟩

end OeisA241898
