module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Digits.Div
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace MinimalPrime

/-- Prime $p$ is minimal in base $b \ge 2$ when no prime $q \neq p$ has `Nat.digits b q` as a
sublist of `Nat.digits b p`. -/
def IsMinimalPrimeInBase (b p : ℕ) : Prop :=
  2 ≤ b ∧ p.Prime ∧ ¬∃ q : ℕ, q.Prime ∧ q ≠ p ∧ (Nat.digits b q).Sublist (Nat.digits b p)

section Helpers

/-! ### 1. Fast Pratt primality via `lucas_primality` and structural modular exponentiation -/

private def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := modPowAux fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma modPowAux_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    modPowAux fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have h0 : e = 0 := by simp at he; omega
    subst h0
    simp [modPowAux]
  | succ fuel ih =>
    by_cases h0 : e = 0
    · subst h0
      simp [modPowAux]
    · have he2 : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      have ih' := ih (e / 2) he2
      simp only [modPowAux, h0, ↓reduceIte, ih']
      have hsq : a ^ (e / 2) % m * (a ^ (e / 2) % m) % m = a ^ (e / 2 + e / 2) % m := by
        rw [← Nat.mul_mod, ← pow_add]
      rw [hsq]
      split_ifs with h2
      · congr 1
        congr 1
        omega
      · rw [Nat.mod_mul_mod, ← pow_succ]
        congr 1
        congr 1
        omega

private lemma zmod_pow_eq_one_of_modPow {p a e fuel : ℕ} (he : e < 2 ^ fuel)
    (h : modPowAux fuel a e p = 1) : (a : ZMod p) ^ e = 1 := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← modPowAux_eq fuel a e p he, h, Nat.cast_one]

private lemma zmod_pow_ne_one_of_modPow {p a e fuel : ℕ} (hp : 1 < p) (he : e < 2 ^ fuel)
    (h : modPowAux fuel a e p ≠ 1) : (a : ZMod p) ^ e ≠ 1 := by
  intro h1
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at h1
  rw [← modPowAux_eq fuel a e p he, Nat.mod_eq_of_lt hp] at h1
  exact h h1

private lemma prime_dvd_list_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ (facs : List (ℕ × ℕ)), (∀ x ∈ facs, x.1.Prime) →
      q ∣ (facs.map fun x => x.1 ^ x.2).prod → ∃ x ∈ facs, q = x.1
  | [], _, hdvd => absurd hdvd hq.not_dvd_one
  | hd :: tl, hfacs, hdvd => by
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqhd : q ∣ hd.1 := hq.dvd_of_dvd_pow h1
      have hhd : hd.1.Prime := hfacs hd (by simp)
      exact ⟨hd, by simp, (Nat.prime_dvd_prime_iff_eq hq hhd).mp hqhd⟩
    · obtain ⟨x, hx, heq⟩ :=
        prime_dvd_list_prod_pow hq tl (fun y hy => hfacs y (by simp [hy])) h2
      exact ⟨x, by simp [hx], heq⟩

private lemma prime_of_lucas (p a fuel : ℕ) (facs : List (ℕ × ℕ))
    (hp : 1 < p) (hfuel : p - 1 < 2 ^ fuel)
    (hprod : p - 1 = (facs.map fun x => x.1 ^ x.2).prod)
    (hfacs : ∀ x ∈ facs, x.1.Prime)
    (hpow : modPowAux fuel a (p - 1) p = 1)
    (hdiv : facs.all (fun x => decide (modPowAux fuel a ((p - 1) / x.1) p ≠ 1)) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p) (zmod_pow_eq_one_of_modPow hfuel hpow)
  intro q hq hqdvd
  rw [hprod] at hqdvd
  obtain ⟨x, hxmem, rfl⟩ := prime_dvd_list_prod_pow hq facs hfacs hqdvd
  have hx := of_decide_eq_true (List.all_eq_true.mp hdiv x hxmem)
  have hlt : (p - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
  exact zmod_pow_ne_one_of_modPow hp hlt hx

/-! ### 2. Primality proofs for the 26 base-10 minimal primes (and Pratt subprimes) -/

private lemma prime_6469 : (6469 : ℕ).Prime :=
  prime_of_lucas 6469 2 14 [(2, 2), (3, 1), (7, 2), (11, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    rfl rfl

private lemma prime_6949 : (6949 : ℕ).Prime :=
  prime_of_lucas 6949 2 14 [(2, 2), (3, 2), (193, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    rfl rfl

private lemma prime_9001 : (9001 : ℕ).Prime :=
  prime_of_lucas 9001 7 14 [(2, 3), (3, 2), (5, 3)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    rfl rfl

private lemma prime_9049 : (9049 : ℕ).Prime :=
  prime_of_lucas 9049 7 14 [(2, 3), (3, 1), (13, 1), (29, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    rfl rfl

private lemma prime_9649 : (9649 : ℕ).Prime :=
  prime_of_lucas 9649 7 14 [(2, 4), (3, 2), (67, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    rfl rfl

private lemma prime_9949 : (9949 : ℕ).Prime :=
  prime_of_lucas 9949 2 14 [(2, 2), (3, 1), (829, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    rfl rfl

private lemma prime_60649 : (60649 : ℕ).Prime :=
  prime_of_lucas 60649 11 16 [(2, 3), (3, 1), (7, 1), (19, 2)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    rfl rfl

private lemma prime_666649 : (666649 : ℕ).Prime :=
  prime_of_lucas 666649 17 20 [(2, 3), (3, 2), (47, 1), (197, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    rfl rfl

private lemma prime_78889 : (78889 : ℕ).Prime :=
  prime_of_lucas 78889 11 17 [(2, 3), (3, 1), (19, 1), (173, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    rfl rfl

private lemma prime_946669 : (946669 : ℕ).Prime :=
  prime_of_lucas 946669 2 20 [(2, 2), (3, 1), (78889, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_78889)
    rfl rfl

private lemma prime_138889 : (138889 : ℕ).Prime :=
  prime_of_lucas 138889 38 18 [(2, 3), (3, 3), (643, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    rfl rfl

private lemma prime_60000049 : (60000049 : ℕ).Prime :=
  prime_of_lucas 60000049 17 26 [(2, 4), (3, 3), (138889, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_138889)
    rfl rfl

private lemma prime_22541 : (22541 : ℕ).Prime :=
  prime_of_lucas 22541 3 15 [(2, 2), (5, 1), (7, 2), (23, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    rfl rfl

private lemma prime_66000049 : (66000049 : ℕ).Prime :=
  prime_of_lucas 66000049 13 27 [(2, 4), (3, 1), (61, 1), (22541, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact prime_22541)
    rfl rfl

private lemma prime_1387501 : (1387501 : ℕ).Prime :=
  prime_of_lucas 1387501 2 21 [(2, 2), (3, 1), (5, 5), (37, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    rfl rfl

private lemma prime_66600049 : (66600049 : ℕ).Prime :=
  prime_of_lucas 66600049 7 27 [(2, 4), (3, 1), (1387501, 1)]
    (by omega) (by norm_num) (by rfl)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_1387501)
    rfl rfl

/-! ### 3. Verified base-10 digit lists and proper-sublist compositeness checker -/

private lemma digits_ten_eq {p : ℕ} {ds : List ℕ}
    (hof : Nat.ofDigits 10 ds = p)
    (hlt : ds.all (fun d => decide (d < 10)) = true)
    (hlast : ∀ h : ds ≠ [], ds.getLast h ≠ 0) :
    Nat.digits 10 p = ds := by
  rw [← hof]
  exact Nat.digits_ofDigits 10 (by omega) ds
    (fun d hd => of_decide_eq_true (List.all_eq_true.mp hlt d hd)) hlast

private def smallDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 41, 61, 79, 257]

private lemma smallDivisors_gt_one : ∀ d ∈ smallDivisors, 1 < d := by
  decide

private def isNonPrimeCheck (n : ℕ) : Bool :=
  decide (n < 2) || smallDivisors.any (fun d => decide (d < n) && decide (n % d = 0))

private lemma not_prime_of_isNonPrimeCheck {n : ℕ} (h : isNonPrimeCheck n = true) :
    ¬ n.Prime := by
  intro hp
  simp only [isNonPrimeCheck, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true] at h
  rcases h with hlt | ⟨d, hdmem, hdlt, hdmod⟩
  · exact absurd hp.two_le (by omega)
  · have hd1 : 1 < d := smallDivisors_gt_one d hdmem
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hdmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private lemma not_prime_of_digits_check {p : ℕ} {ds : List ℕ}
    (hds : Nat.digits 10 p = ds) (hchk : isNonPrimeCheck (Nat.ofDigits 10 ds) = true) :
    ¬ p.Prime := by
  have hp : p = Nat.ofDigits 10 ds := by rw [← hds, Nat.ofDigits_digits]
  rw [hp]
  exact not_prime_of_isNonPrimeCheck hchk

private def allSublistsNonPrime : List ℕ → ℕ → ℕ → Bool → Bool
  | [], acc, _, dropped => !dropped || isNonPrimeCheck acc
  | d :: ds, acc, pow10, dropped =>
    allSublistsNonPrime ds acc pow10 true &&
    allSublistsNonPrime ds (acc + d * pow10) (pow10 * 10) dropped

private lemma allSublistsNonPrime_sound :
    ∀ (ds : List ℕ) (acc pow10 : ℕ) (dropped : Bool),
      allSublistsNonPrime ds acc pow10 dropped = true →
      ∀ (l : List ℕ), l.Sublist ds → (dropped = true ∨ l ≠ ds) →
      ¬ (acc + pow10 * Nat.ofDigits 10 l).Prime
  | [], acc, pow10, dropped, h, l, hsub, hprop => by
    have hl : l = [] := List.sublist_nil.mp hsub
    subst hl
    have hd : dropped = true := hprop.resolve_right (fun h => h rfl)
    subst hd
    simp only [allSublistsNonPrime, Bool.not_true, Bool.false_or] at h
    simp only [Nat.ofDigits_nil, mul_zero, add_zero]
    exact not_prime_of_isNonPrimeCheck h
  | d :: ds, acc, pow10, dropped, h, l, hsub, hprop => by
    simp only [allSublistsNonPrime, Bool.and_eq_true] at h
    cases hsub with
    | cons _ hsub' =>
      exact allSublistsNonPrime_sound ds acc pow10 true h.1 l hsub' (Or.inl rfl)
    | cons_cons _ hsub' =>
      rename_i l'
      have hprop' : dropped = true ∨ l' ≠ ds := by
        rcases hprop with hd | hne
        · exact Or.inl hd
        · exact Or.inr (fun heq => hne (heq ▸ rfl))
      have hnp := allSublistsNonPrime_sound ds (acc + d * pow10) (pow10 * 10) dropped h.2 l'
        hsub' hprop'
      have harith :
          acc + pow10 * Nat.ofDigits 10 (d :: l') =
          acc + d * pow10 + pow10 * 10 * Nat.ofDigits 10 l' := by
        rw [Nat.ofDigits_cons]
        ring
      rwa [harith]

private lemma isMinimalPrime_of_check {p : ℕ} (hp : p.Prime)
    {ds : List ℕ} (hds : Nat.digits 10 p = ds)
    (hchk : allSublistsNonPrime ds 0 1 false = true) :
    IsMinimalPrimeInBase 10 p := by
  refine ⟨by omega, hp, ?_⟩
  rintro ⟨q, hq, hne, hsub⟩
  rw [hds] at hsub
  have hlne : Nat.digits 10 q ≠ ds := by
    intro heq
    rw [← hds] at heq
    exact hne (Nat.digits_inj_iff.mp heq)
  have hnp := allSublistsNonPrime_sound ds 0 1 false hchk (Nat.digits 10 q) hsub (Or.inr hlne)
  simp only [zero_add, one_mul, Nat.ofDigits_digits] at hnp
  exact hnp hq

/-! ### 4. Digit lists and minimality of all 26 base-10 minimal primes -/

private lemma digits_2 : Nat.digits 10 2 = [2] := digits_ten_eq rfl rfl (by simp)
private lemma digits_3 : Nat.digits 10 3 = [3] := digits_ten_eq rfl rfl (by simp)
private lemma digits_5 : Nat.digits 10 5 = [5] := digits_ten_eq rfl rfl (by simp)
private lemma digits_7 : Nat.digits 10 7 = [7] := digits_ten_eq rfl rfl (by simp)
private lemma digits_11 : Nat.digits 10 11 = [1, 1] := digits_ten_eq rfl rfl (by simp)
private lemma digits_19 : Nat.digits 10 19 = [9, 1] := digits_ten_eq rfl rfl (by simp)
private lemma digits_41 : Nat.digits 10 41 = [1, 4] := digits_ten_eq rfl rfl (by simp)
private lemma digits_61 : Nat.digits 10 61 = [1, 6] := digits_ten_eq rfl rfl (by simp)
private lemma digits_89 : Nat.digits 10 89 = [9, 8] := digits_ten_eq rfl rfl (by simp)
private lemma digits_409 : Nat.digits 10 409 = [9, 0, 4] := digits_ten_eq rfl rfl (by simp)
private lemma digits_449 : Nat.digits 10 449 = [9, 4, 4] := digits_ten_eq rfl rfl (by simp)
private lemma digits_499 : Nat.digits 10 499 = [9, 9, 4] := digits_ten_eq rfl rfl (by simp)
private lemma digits_881 : Nat.digits 10 881 = [1, 8, 8] := digits_ten_eq rfl rfl (by simp)
private lemma digits_991 : Nat.digits 10 991 = [1, 9, 9] := digits_ten_eq rfl rfl (by simp)
private lemma digits_6469 : Nat.digits 10 6469 = [9, 6, 4, 6] := digits_ten_eq rfl rfl (by simp)
private lemma digits_6949 : Nat.digits 10 6949 = [9, 4, 9, 6] := digits_ten_eq rfl rfl (by simp)
private lemma digits_9001 : Nat.digits 10 9001 = [1, 0, 0, 9] := digits_ten_eq rfl rfl (by simp)
private lemma digits_9049 : Nat.digits 10 9049 = [9, 4, 0, 9] := digits_ten_eq rfl rfl (by simp)
private lemma digits_9649 : Nat.digits 10 9649 = [9, 4, 6, 9] := digits_ten_eq rfl rfl (by simp)
private lemma digits_9949 : Nat.digits 10 9949 = [9, 4, 9, 9] := digits_ten_eq rfl rfl (by simp)
private lemma digits_60649 : Nat.digits 10 60649 = [9, 4, 6, 0, 6] :=
  digits_ten_eq rfl rfl (by simp)
private lemma digits_666649 : Nat.digits 10 666649 = [9, 4, 6, 6, 6, 6] :=
  digits_ten_eq rfl rfl (by simp)
private lemma digits_946669 : Nat.digits 10 946669 = [9, 6, 6, 6, 4, 9] :=
  digits_ten_eq rfl rfl (by simp)
private lemma digits_60000049 : Nat.digits 10 60000049 = [9, 4, 0, 0, 0, 0, 0, 6] :=
  digits_ten_eq rfl rfl (by simp)
private lemma digits_66000049 : Nat.digits 10 66000049 = [9, 4, 0, 0, 0, 0, 6, 6] :=
  digits_ten_eq rfl rfl (by simp)
private lemma digits_66600049 : Nat.digits 10 66600049 = [9, 4, 0, 0, 0, 6, 6, 6] :=
  digits_ten_eq rfl rfl (by simp)

private def M26 : Set ℕ :=
  {2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001, 9049, 9649,
    9949, 60649, 666649, 946669, 60000049, 66000049, 66600049}

private lemma mem_M26_imp_minimal {p : ℕ} (hp : p ∈ M26) : IsMinimalPrimeInBase 10 p := by
  simp only [M26, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_2 rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_3 rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_5 rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_7 rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_11 rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_19 rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_41 rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_61 rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_89 rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_409 rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_449 rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_499 rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_881 rfl
  · exact isMinimalPrime_of_check (by norm_num) digits_991 rfl
  · exact isMinimalPrime_of_check prime_6469 digits_6469 rfl
  · exact isMinimalPrime_of_check prime_6949 digits_6949 rfl
  · exact isMinimalPrime_of_check prime_9001 digits_9001 rfl
  · exact isMinimalPrime_of_check prime_9049 digits_9049 rfl
  · exact isMinimalPrime_of_check prime_9649 digits_9649 rfl
  · exact isMinimalPrime_of_check prime_9949 digits_9949 rfl
  · exact isMinimalPrime_of_check prime_60649 digits_60649 rfl
  · exact isMinimalPrime_of_check prime_666649 digits_666649 rfl
  · exact isMinimalPrime_of_check prime_946669 digits_946669 rfl
  · exact isMinimalPrime_of_check prime_60000049 digits_60000049 rfl
  · exact isMinimalPrime_of_check prime_66000049 digits_66000049 rfl
  · exact isMinimalPrime_of_check prime_66600049 digits_66600049 rfl

/-! ### 5. Combinatorial helpers for the classification direction -/

private lemma not_digits_sublist {p q : ℕ} (hp : IsMinimalPrimeInBase 10 p)
    (hnot : p ∉ M26) (hq : q ∈ M26) {ds : List ℕ} (hds : Nat.digits 10 q = ds) :
    ¬ ds.Sublist (Nat.digits 10 p) := by
  intro hsub
  exact hp.2.2 ⟨q, (mem_M26_imp_minimal hq).2.1, fun h => hnot (h ▸ hq), hds.symm ▸ hsub⟩

private lemma sublist_replicate_of_le {a : ℕ} :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → (List.replicate k₁ a).Sublist (List.replicate k₂ a)
  | 0, _, _ => List.nil_sublist _
  | _ + 1, 0, h => by omega
  | k₁ + 1, k₂ + 1, h =>
    (sublist_replicate_of_le (by omega : k₁ ≤ k₂)).cons_cons a

private lemma sum_filter_ne_zero :
    ∀ l : List ℕ, (l.filter (fun x => decide (x ≠ 0))).sum = l.sum
  | [] => rfl
  | x :: xs => by
    rw [List.filter_cons]
    by_cases hx : x = 0
    · subst hx
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.sum_cons, zero_add]
      exact sum_filter_ne_zero xs
    · simp only [ne_eq, hx, not_false_eq_true, decide_true, ↓reduceIte, List.sum_cons]
      rw [sum_filter_ne_zero xs]

private lemma eq_replicate_zero_append_singleton {c : ℕ} :
    ∀ (l : List ℕ) (hl : l ≠ []), l.getLast hl ≠ 0 →
      l.filter (fun x => decide (x ≠ 0)) = [c] →
      ∃ k : ℕ, l = List.replicate k 0 ++ [c]
  | [], hl, _, _ => absurd rfl hl
  | [x], _, hlast, hfilt => by
    simp only [List.getLast_singleton] at hlast
    simp [hlast] at hfilt
    exact ⟨0, by simp [hfilt]⟩
  | x :: y :: t, _, hlast, hfilt => by
    have hlast' : (y :: t).getLast (List.cons_ne_nil y t) ≠ 0 := by
      simpa using hlast
    rw [List.filter_cons] at hfilt
    by_cases hx : x = 0
    · subst hx
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hfilt
      obtain ⟨k, hk⟩ :=
        eq_replicate_zero_append_singleton (y :: t) (List.cons_ne_nil y t) hlast' hfilt
      exact ⟨k + 1, by rw [List.replicate_succ, List.cons_append, ← hk]⟩
    · simp only [ne_eq, hx, not_false_eq_true, decide_true, ↓reduceIte] at hfilt
      have hnil : (y :: t).filter (fun z => decide (z ≠ 0)) = [] := (List.cons.inj hfilt).2
      have hmem : (y :: t).getLast (List.cons_ne_nil y t) ∈
          (y :: t).filter (fun z => decide (z ≠ 0)) :=
        List.mem_filter.mpr ⟨List.getLast_mem (List.cons_ne_nil y t), by simp [hlast']⟩
      rw [hnil] at hmem
      exact absurd hmem (by simp)

private lemma ofDigits_rep6_four_mod_seven (k : ℕ) :
    Nat.ofDigits 10 (List.replicate k 6 ++ [4]) % 7 = 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons]
    omega

private lemma zero_six_list_structure :
    ∀ (l : List ℕ), (∀ x ∈ l, x = 0 ∨ x = 6) →
      (hl : l ≠ []) → l.getLast hl = 6 → ¬ [6, 0, 6].Sublist l →
      ∃ z s : ℕ, 1 ≤ s ∧ l = List.replicate z 0 ++ List.replicate s 6
  | [], _, hl, _, _ => absurd rfl hl
  | [x], _, _, hlast, _ => by
    simp only [List.getLast_singleton] at hlast
    subst hlast
    exact ⟨0, 1, le_rfl, rfl⟩
  | x :: y :: t, hall, _, hlast, hno => by
    have hlast' : (y :: t).getLast (List.cons_ne_nil y t) = 6 := by
      simpa using hlast
    have hall' : ∀ w ∈ y :: t, w = 0 ∨ w = 6 := fun w hw => hall w (by simp [hw])
    rcases hall x (by simp) with rfl | rfl
    · have hno' : ¬ [6, 0, 6].Sublist (y :: t) := fun h => hno (h.cons 0)
      obtain ⟨z, s, hs, heq⟩ :=
        zero_six_list_structure (y :: t) hall' (List.cons_ne_nil y t) hlast' hno'
      exact ⟨z + 1, s, hs, by rw [List.replicate_succ, List.cons_append, ← heq]⟩
    · have hno0 : 0 ∉ y :: t := by
        intro h0
        obtain ⟨u, v, huv⟩ := List.append_of_mem h0
        have hvne : v ≠ [] := by
          intro hvnil
          subst hvnil
          have h1 : (y :: t).getLast (List.cons_ne_nil y t) = (u ++ [0]).getLast (by simp) :=
            List.getLast_congr (List.cons_ne_nil y t) (by simp) huv
          rw [hlast', List.getLast_append_singleton] at h1
          omega
        have hvlast : v.getLast hvne = 6 := by
          have h1 : (y :: t).getLast (List.cons_ne_nil y t) = (u ++ 0 :: v).getLast (by simp) :=
            List.getLast_congr (List.cons_ne_nil y t) (by simp) huv
          rw [hlast', List.getLast_append_of_ne_nil _ (List.cons_ne_nil 0 v),
            List.getLast_cons hvne] at h1
          exact h1.symm
        have h6v : 6 ∈ v := hvlast ▸ List.getLast_mem hvne
        have hsub06 : [0, 6].Sublist (0 :: v) :=
          (List.singleton_sublist.mpr h6v).cons_cons 0
        have hsubyt : [0, 6].Sublist (y :: t) := by
          rw [huv]
          exact hsub06.trans (List.sublist_append_right u (0 :: v))
        exact hno (hsubyt.cons_cons 6)
      have hall6 : ∀ w ∈ 6 :: y :: t, w = 6 := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · rfl
        · exact (hall' w hw').resolve_left (fun h => hno0 (h ▸ hw'))
      refine ⟨0, (6 :: y :: t).length, by simp, ?_⟩
      simpa using List.eq_replicate_iff.mpr ⟨rfl, hall6⟩

private lemma three_dvd_sum_of_forall {l : List ℕ} (h : ∀ x ∈ l, 3 ∣ x) : 3 ∣ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons]
    exact dvd_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-! ### 6. Main classification theorem: every base-10 minimal prime lies in `M26` -/

private lemma minimal_imp_mem_M26 {p : ℕ} (hp : IsMinimalPrimeInBase 10 p) : p ∈ M26 := by
  by_contra hnot
  have hp_prime : p.Prime := hp.2.1
  have hp_ne0 : p ≠ 0 := hp_prime.ne_zero
  set d := Nat.digits 10 p with hd_def
  have hd_ne : d ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp_ne0
  have hd_lt : ∀ x ∈ d, x < 10 := fun x hx => Nat.digits_lt_base (by omega) hx
  have hd_last : d.getLast hd_ne ≠ 0 := Nat.getLast_digit_ne_zero 10 hp_ne0
  have h_no2 : 2 ∉ d := fun h =>
    not_digits_sublist hp hnot (by simp [M26]) digits_2 (List.singleton_sublist.mpr h)
  have h_no3 : 3 ∉ d := fun h =>
    not_digits_sublist hp hnot (by simp [M26]) digits_3 (List.singleton_sublist.mpr h)
  have h_no5 : 5 ∉ d := fun h =>
    not_digits_sublist hp hnot (by simp [M26]) digits_5 (List.singleton_sublist.mpr h)
  have h_no7 : 7 ∉ d := fun h =>
    not_digits_sublist hp hnot (by simp [M26]) digits_7 (List.singleton_sublist.mpr h)
  have hd_vals : ∀ x ∈ d, x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9 := by
    intro x hx
    have hlt := hd_lt x hx
    have h2 : x ≠ 2 := fun h => h_no2 (h ▸ hx)
    have h3 : x ≠ 3 := fun h => h_no3 (h ▸ hx)
    have h5 : x ≠ 5 := fun h => h_no5 (h ▸ hx)
    have h7 : x ≠ 7 := fun h => h_no7 (h ▸ hx)
    omega
  have h3_not_dvd : ¬ 3 ∣ d.sum := by
    intro h3
    have h3p : 3 ∣ p := (Nat.three_dvd_iff p).mpr h3
    have h3eq : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp_prime).mp h3p
    exact hnot (h3eq ▸ by simp [M26])
  have h7_not_dvd : ¬ 7 ∣ p := by
    intro h7p
    have h7eq : 7 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp_prime).mp h7p
    exact hnot (h7eq ▸ by simp [M26])
  have hcons : d = (p % 10) :: Nat.digits 10 (p / 10) :=
    Nat.digits_eq_cons_digits_div (by omega) hp_ne0
  set a := p % 10
  set rest := Nat.digits 10 (p / 10)
  have ha_mem : a ∈ d := by rw [hcons]; simp
  have ha_cases : a = 1 ∨ a = 9 := by
    rcases hd_vals a ha_mem with h | h | h | h | h | h
    · exfalso
      have h2p : 2 ∣ p := by omega
      have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2p
      exact hnot (h2eq ▸ by simp [M26])
    · exact Or.inl h
    · exfalso
      have h2p : 2 ∣ p := by omega
      have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2p
      exact hnot (h2eq ▸ by simp [M26])
    · exfalso
      have h2p : 2 ∣ p := by omega
      have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2p
      exact hnot (h2eq ▸ by simp [M26])
    · exfalso
      have h2p : 2 ∣ p := by omega
      have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2p
      exact hnot (h2eq ▸ by simp [M26])
    · exact Or.inr h
  have hrest_ne : rest ≠ [] := by
    intro hnil
    rw [hnil] at hcons
    rcases ha_cases with ha1 | ha9
    · rw [ha1] at hcons
      exact not_prime_of_digits_check hcons rfl hp_prime
    · rw [ha9] at hcons
      exact not_prime_of_digits_check hcons rfl hp_prime
  have hrest_last : rest.getLast hrest_ne ≠ 0 := by
    have : d.getLast hd_ne = rest.getLast hrest_ne := by
      simp [hcons, List.getLast_cons hrest_ne]
    rw [← this]
    exact hd_last
  have hrest_vals : ∀ x ∈ rest, x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9 :=
    fun x hx => hd_vals x (by rw [hcons]; simp [hx])
  -- Main case split on the ones digit `a ∈ {1, 9}`
  rcases ha_cases with ha1 | ha9
  · -- Case 1: ones digit is `1`, so `d = 1 :: rest`
    rw [ha1] at hcons
    have hno1 : 1 ∉ rest := fun h =>
      not_digits_sublist hp hnot (by simp [M26]) digits_11
        (by rw [← hd_def, hcons]; exact (List.singleton_sublist.mpr h).cons_cons 1)
    have hno4 : 4 ∉ rest := fun h =>
      not_digits_sublist hp hnot (by simp [M26]) digits_41
        (by rw [← hd_def, hcons]; exact (List.singleton_sublist.mpr h).cons_cons 1)
    have hno6 : 6 ∉ rest := fun h =>
      not_digits_sublist hp hnot (by simp [M26]) digits_61
        (by rw [← hd_def, hcons]; exact (List.singleton_sublist.mpr h).cons_cons 1)
    have hrest_089 : ∀ x ∈ rest, x = 0 ∨ x = 8 ∨ x = 9 := by
      intro x hx
      rcases hrest_vals x hx with h | h | h | h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ hx) hno1
      · exact absurd (h ▸ hx) hno4
      · exact absurd (h ▸ hx) hno6
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hno88 : ¬ [8, 8].Sublist rest := fun h =>
      not_digits_sublist hp hnot (by simp [M26]) digits_881
        (by rw [← hd_def, hcons]; exact h.cons_cons 1)
    have hno99 : ¬ [9, 9].Sublist rest := fun h =>
      not_digits_sublist hp hnot (by simp [M26]) digits_991
        (by rw [← hd_def, hcons]; exact h.cons_cons 1)
    have hno98 : ¬ [9, 8].Sublist rest := fun h =>
      not_digits_sublist hp hnot (by simp [M26]) digits_89
        (by rw [← hd_def, hcons]; exact h.cons 1)
    set nz := rest.filter (fun x => decide (x ≠ 0))
    have hnz_sub : nz.Sublist rest := List.filter_sublist
    have hnz_89 : ∀ x ∈ nz, x = 8 ∨ x = 9 := by
      intro x hx
      rcases List.mem_filter.mp hx with ⟨hxr, hx0⟩
      simp only [ne_eq, decide_eq_true_eq] at hx0
      exact (hrest_089 x hxr).resolve_left hx0
    have hnz_ne : nz ≠ [] := by
      intro hnil
      have hmem : rest.getLast hrest_ne ∈ nz :=
        List.mem_filter.mpr ⟨List.getLast_mem hrest_ne, by simp [hrest_last]⟩
      rw [hnil] at hmem
      exact absurd hmem (by simp)
    have hnz_cases : nz = [8] ∨ nz = [8, 9] ∨ nz = [9] := by
      match hnz_eq : nz with
      | [] => exact absurd rfl hnz_ne
      | [x] =>
        rcases hnz_89 x (by simp) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      | [x, y] =>
        rcases hnz_89 x (by simp) with rfl | rfl <;>
        rcases hnz_89 y (by simp) with rfl | rfl
        · exact absurd hnz_sub hno88
        · exact Or.inr (Or.inl rfl)
        · exact absurd hnz_sub hno98
        · exact absurd hnz_sub hno99
      | x :: y :: z :: t =>
        have hxy : [x, y].Sublist rest :=
          ((List.nil_sublist (z :: t)).cons_cons y |>.cons_cons x).trans hnz_sub
        have hyz : [y, z].Sublist rest :=
          (((List.nil_sublist t).cons_cons z |>.cons_cons y).cons x).trans hnz_sub
        rcases hnz_89 x (by simp) with rfl | rfl <;>
        rcases hnz_89 y (by simp) with rfl | rfl <;>
        rcases hnz_89 z (by simp) with rfl | rfl
        · exact absurd hxy hno88
        · exact absurd hxy hno88
        · exact absurd hyz hno98
        · exact absurd hyz hno99
        · exact absurd hxy hno98
        · exact absurd hxy hno98
        · exact absurd hxy hno99
        · exact absurd hxy hno99
    rcases hnz_cases with h8 | h89 | h9
    · apply h3_not_dvd
      rw [hcons, List.sum_cons, ← sum_filter_ne_zero rest, show rest.filter (fun x => decide (x ≠ 0)) = nz from rfl, h8]
      decide
    · apply h3_not_dvd
      rw [hcons, List.sum_cons, ← sum_filter_ne_zero rest, show rest.filter (fun x => decide (x ≠ 0)) = nz from rfl, h89]
      decide
    · obtain ⟨k, hk⟩ := eq_replicate_zero_append_singleton rest hrest_ne hrest_last h9
      rw [hk] at hcons
      match k with
      | 0 => exact not_prime_of_digits_check hcons rfl hp_prime
      | 1 => exact not_prime_of_digits_check hcons rfl hp_prime
      | m + 2 =>
        have hsub0 : [0, 0].Sublist (List.replicate (m + 2) 0) :=
          sublist_replicate_of_le (by omega : 2 ≤ m + 2)
        have hsub : [1, 0, 0, 9].Sublist d := by
          rw [hcons]
          exact ((hsub0.append (List.Sublist.refl [9])).cons_cons 1)
        exact not_digits_sublist hp hnot (by simp [M26]) digits_9001 hsub
  · -- Case 2: ones digit is `9`, so `d = 9 :: rest`
    rw [ha9] at hcons
    have hno1 : 1 ∉ rest := fun h =>
      not_digits_sublist hp hnot (by simp [M26]) digits_19
        (by rw [← hd_def, hcons]; exact (List.singleton_sublist.mpr h).cons_cons 9)
    have hno8 : 8 ∉ rest := fun h =>
      not_digits_sublist hp hnot (by simp [M26]) digits_89
        (by rw [← hd_def, hcons]; exact (List.singleton_sublist.mpr h).cons_cons 9)
    have hrest_0469 : ∀ x ∈ rest, x = 0 ∨ x = 4 ∨ x = 6 ∨ x = 9 := by
      intro x hx
      rcases hrest_vals x hx with h | h | h | h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ hx) hno1
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd (h ▸ hx) hno8
      · exact Or.inr (Or.inr (Or.inr h))
    by_cases h4 : 4 ∈ rest
    · -- Subcase 2b: `4 ∈ rest`, split `rest = pre ++ 4 :: post`
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem h4
      rw [hsplit] at hcons
      have hpre_sub : ∀ x ∈ pre, [9, x, 4].Sublist d := by
        intro x hx
        rw [hcons]
        have h1 : [x].Sublist pre := List.singleton_sublist.mpr hx
        have h2 : [4].Sublist (4 :: post) := List.singleton_sublist.mpr (by simp)
        exact (h1.append h2).cons_cons 9
      have hpost_sub : ∀ x ∈ post, [9, 4, x].Sublist d := by
        intro x hx
        rw [hcons]
        have h1 : [4, x].Sublist (4 :: post) := (List.singleton_sublist.mpr hx).cons_cons 4
        exact (h1.trans (List.sublist_append_right pre (4 :: post))).cons_cons 9
      have hpre_6 : ∀ x ∈ pre, x = 6 := by
        intro x hx
        have hxr : x ∈ rest := by rw [hsplit]; simp [hx]
        rcases hrest_0469 x hxr with rfl | rfl | rfl | rfl
        · exact absurd (hpre_sub 0 hx) (not_digits_sublist hp hnot (by simp [M26]) digits_409)
        · exact absurd (hpre_sub 4 hx) (not_digits_sublist hp hnot (by simp [M26]) digits_449)
        · rfl
        · exact absurd (hpre_sub 9 hx) (not_digits_sublist hp hnot (by simp [M26]) digits_499)
      have hpre_eq : pre = List.replicate pre.length 6 :=
        List.eq_replicate_iff.mpr ⟨rfl, hpre_6⟩
      have hpost_069 : ∀ x ∈ post, x = 0 ∨ x = 6 ∨ x = 9 := by
        intro x hx
        have hxr : x ∈ rest := by rw [hsplit]; simp [hx]
        rcases hrest_0469 x hxr with h | rfl | h | h
        · exact Or.inl h
        · exact absurd (hpost_sub 4 hx) (not_digits_sublist hp hnot (by simp [M26]) digits_449)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      by_cases hpost_nil : post = []
      · -- Sub-subcase 2b-i: `post = []`, always divisible by 7
        rw [hpost_nil, hpre_eq] at hcons
        have hp_eq : p = 9 + 10 * Nat.ofDigits 10 (List.replicate pre.length 6 ++ [4]) := by
          have := Nat.ofDigits_digits 10 p
          rw [← hd_def, hcons, Nat.ofDigits_cons] at this
          exact this.symm
        have hmod7 : p % 7 = 0 := by
          have hm := ofDigits_rep6_four_mod_seven pre.length
          omega
        exact h7_not_dvd (Nat.dvd_of_mod_eq_zero hmod7)
      · -- `post ≠ []`
        have hpost_last : post.getLast hpost_nil ≠ 0 := by
          have : rest.getLast hrest_ne = post.getLast hpost_nil := by
            rw [List.getLast_congr hrest_ne (by simp) hsplit]
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil 4 post),
              List.getLast_cons hpost_nil]
          rw [← this]
          exact hrest_last
        by_cases h9post : 9 ∈ post
        · -- Sub-subcase 2b-ii: `9 ∈ post`
          obtain ⟨u, v, huv⟩ := List.append_of_mem h9post
          have hu_nil : u = [] := by
            by_contra hune
            obtain ⟨x, xs, hux⟩ := List.exists_cons_of_ne_nil hune
            have hxu : x ∈ u := by rw [hux]; simp
            have hxpost : x ∈ post := by rw [huv]; simp [hxu]
            have hsub : [9, 4, x, 9].Sublist d := by
              rw [hcons, huv]
              have h1 : [x, 9].Sublist (u ++ 9 :: v) :=
                (List.singleton_sublist.mpr hxu).append (List.singleton_sublist.mpr (by simp))
              exact ((h1.cons_cons 4).trans (List.sublist_append_right pre _)).cons_cons 9
            rcases hpost_069 x hxpost with rfl | rfl | rfl
            · exact not_digits_sublist hp hnot (by simp [M26]) digits_9049 hsub
            · exact not_digits_sublist hp hnot (by simp [M26]) digits_9649 hsub
            · exact not_digits_sublist hp hnot (by simp [M26]) digits_9949 hsub
          have hv_nil : v = [] := by
            by_contra hvne
            have hvlast : v.getLast hvne ≠ 0 := by
              have : post.getLast hpost_nil = v.getLast hvne := by
                rw [List.getLast_congr hpost_nil (by simp) huv]
                rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil 9 v),
                  List.getLast_cons hvne]
              rw [← this]
              exact hpost_last
            set y := v.getLast hvne
            have hyv : y ∈ v := List.getLast_mem hvne
            have hypost : y ∈ post := by rw [huv]; simp [hyv]
            have hsub : [9, 4, 9, y].Sublist d := by
              rw [hcons, huv]
              have h1 : [9, y].Sublist (9 :: v) := (List.singleton_sublist.mpr hyv).cons_cons 9
              have h2 : [9, y].Sublist (u ++ 9 :: v) :=
                h1.trans (List.sublist_append_right u (9 :: v))
              exact ((h2.cons_cons 4).trans (List.sublist_append_right pre _)).cons_cons 9
            rcases (hpost_069 y hypost).resolve_left hvlast with hy6 | hy9
            · rw [hy6] at hsub
              exact not_digits_sublist hp hnot (by simp [M26]) digits_6949 hsub
            · rw [hy9] at hsub
              exact not_digits_sublist hp hnot (by simp [M26]) digits_9949 hsub
          rw [huv, hu_nil, hv_nil, List.nil_append, hpre_eq] at hcons
          match hk : pre.length with
          | 0 => rw [hk] at hcons; exact not_prime_of_digits_check hcons rfl hp_prime
          | 1 => rw [hk] at hcons; exact not_prime_of_digits_check hcons rfl hp_prime
          | 2 => rw [hk] at hcons; exact not_prime_of_digits_check hcons rfl hp_prime
          | m + 3 =>
            rw [hk] at hcons
            have hsub6 : [6, 6, 6].Sublist (List.replicate (m + 3) 6) :=
              sublist_replicate_of_le (by omega : 3 ≤ m + 3)
            have hsub : [9, 6, 6, 6, 4, 9].Sublist d := by
              rw [hcons]
              exact (hsub6.append (List.Sublist.refl [4, 9])).cons_cons 9
            exact not_digits_sublist hp hnot (by simp [M26]) digits_946669 hsub
        · -- Sub-subcase 2b-iii: `post ≠ []` and `9 ∉ post`
          have hpost_06 : ∀ x ∈ post, x = 0 ∨ x = 6 := by
            intro x hx
            rcases hpost_069 x hx with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd (h ▸ hx) h9post
          have hpost_last6 : post.getLast hpost_nil = 6 :=
            (hpost_06 _ (List.getLast_mem hpost_nil)).resolve_left hpost_last
          have h6post : 6 ∈ post := hpost_last6 ▸ List.getLast_mem hpost_nil
          have hpre_nil : pre = [] := by
            by_contra hprene
            obtain ⟨x, xs, hpx⟩ := List.exists_cons_of_ne_nil hprene
            have h6pre : 6 ∈ pre := by
              have hxm : x ∈ pre := by rw [hpx]; simp
              exact hpre_6 x hxm ▸ hxm
            have hsub : [9, 6, 4, 6].Sublist d := by
              rw [hcons]
              have h1 : [6].Sublist pre := List.singleton_sublist.mpr h6pre
              have h2 : [4, 6].Sublist (4 :: post) := (List.singleton_sublist.mpr h6post).cons_cons 4
              exact (h1.append h2).cons_cons 9
            exact not_digits_sublist hp hnot (by simp [M26]) digits_6469 hsub
          rw [hpre_nil, List.nil_append] at hcons
          have hno606 : ¬ [6, 0, 6].Sublist post := fun h =>
            not_digits_sublist hp hnot (by simp [M26]) digits_60649
              (by rw [← hd_def, hcons]; exact (h.cons_cons 4).cons_cons 9)
          obtain ⟨z, s, hs1, hpost_eq⟩ :=
            zero_six_list_structure post hpost_06 hpost_nil hpost_last6 hno606
          rw [hpost_eq] at hcons
          by_cases hs4 : 4 ≤ s
          · have hsub6 : [6, 6, 6, 6].Sublist (List.replicate s 6) :=
              sublist_replicate_of_le hs4
            have hsub : [9, 4, 6, 6, 6, 6].Sublist d := by
              rw [hcons]
              exact ((hsub6.trans (List.sublist_append_right _ _)).cons_cons 4).cons_cons 9
            exact not_digits_sublist hp hnot (by simp [M26]) digits_666649 hsub
          · have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 := by omega
            rcases hs_cases with rfl | rfl | rfl
            · -- `s = 1`
              match z with
              | 0 => exact not_prime_of_digits_check hcons rfl hp_prime
              | 1 => exact not_prime_of_digits_check hcons rfl hp_prime
              | 2 => exact not_prime_of_digits_check hcons rfl hp_prime
              | 3 => exact not_prime_of_digits_check hcons rfl hp_prime
              | 4 => exact not_prime_of_digits_check hcons rfl hp_prime
              | m + 5 =>
                have hsub0 : [0, 0, 0, 0, 0].Sublist (List.replicate (m + 5) 0) :=
                  sublist_replicate_of_le (by omega : 5 ≤ m + 5)
                have hsub : [9, 4, 0, 0, 0, 0, 0, 6].Sublist d := by
                  rw [hcons]
                  exact ((hsub0.append (List.Sublist.refl [6])).cons_cons 4).cons_cons 9
                exact not_digits_sublist hp hnot (by simp [M26]) digits_60000049 hsub
            · -- `s = 2`
              match z with
              | 0 => exact not_prime_of_digits_check hcons rfl hp_prime
              | 1 => exact not_prime_of_digits_check hcons rfl hp_prime
              | 2 => exact not_prime_of_digits_check hcons rfl hp_prime
              | 3 => exact not_prime_of_digits_check hcons rfl hp_prime
              | m + 4 =>
                have hsub0 : [0, 0, 0, 0].Sublist (List.replicate (m + 4) 0) :=
                  sublist_replicate_of_le (by omega : 4 ≤ m + 4)
                have hsub : [9, 4, 0, 0, 0, 0, 6, 6].Sublist d := by
                  rw [hcons]
                  exact ((hsub0.append (List.Sublist.refl [6, 6])).cons_cons 4).cons_cons 9
                exact not_digits_sublist hp hnot (by simp [M26]) digits_66000049 hsub
            · -- `s = 3`
              match z with
              | 0 => exact not_prime_of_digits_check hcons rfl hp_prime
              | 1 => exact not_prime_of_digits_check hcons rfl hp_prime
              | 2 => exact not_prime_of_digits_check hcons rfl hp_prime
              | m + 3 =>
                have hsub0 : [0, 0, 0].Sublist (List.replicate (m + 3) 0) :=
                  sublist_replicate_of_le (by omega : 3 ≤ m + 3)
                have hsub : [9, 4, 0, 0, 0, 6, 6, 6].Sublist d := by
                  rw [hcons]
                  exact ((hsub0.append (List.Sublist.refl [6, 6, 6])).cons_cons 4).cons_cons 9
                exact not_digits_sublist hp hnot (by simp [M26]) digits_66600049 hsub
    · -- Subcase 2a: `4 ∉ rest`, every digit of `d` is divisible by 3
      apply h3_not_dvd
      apply three_dvd_sum_of_forall
      intro x hx
      rw [hcons] at hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · decide
      · rcases hrest_0469 x hxr with rfl | rfl | rfl | rfl
        · decide
        · exact absurd hxr h4
        · decide
        · decide

end Helpers

/-- Explicit base-$10$ minimal prime set (Shallit 2000, `OEIS A071062`): the primes satisfying
`IsMinimalPrimeInBase 10 p` are precisely the $26$ integers listed below. -/
theorem base_ten_minimal_primes_eq :
    {p : ℕ | IsMinimalPrimeInBase 10 p} =
      {2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001, 9049, 9649,
        9949, 60649, 666649, 946669, 60000049, 66000049, 66600049} := by
  ext p
  exact ⟨minimal_imp_mem_M26, mem_M26_imp_minimal⟩

/-- Base-$10$ classification (Shallit 2000): exactly $26$ primes satisfy
`IsMinimalPrimeInBase 10 p`. -/
theorem base_ten_minimal_primes_card :
    {p : ℕ | IsMinimalPrimeInBase 10 p}.ncard = 26 := by
  rw [base_ten_minimal_primes_eq]
  have hcoe :
      ({2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001, 9049, 9649,
        9949, 60649, 666649, 946669, 60000049, 66000049, 66600049} : Set ℕ) =
      (({2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001, 9049, 9649,
        9949, 60649, 666649, 946669, 60000049, 66000049, 66600049} : Finset ℕ) : Set ℕ) := by
    simp
  rw [hcoe, Set.ncard_coe_finset]
  decide

end MinimalPrime
