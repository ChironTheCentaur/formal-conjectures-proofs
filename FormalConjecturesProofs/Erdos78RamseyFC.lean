module

public import FormalConjecturesProofs.RamseyNumbersFC

/-!
# Erdős Problem 78 — Non-constructive Exponential Lower Bound for Diagonal Ramsey Numbers

We formalize Erdős's (1947) probabilistic lower bound for diagonal Ramsey numbers:
there exists `C > 1` such that `C ^ k < diagonalRamsey k` for all sufficiently large `k`
(`Erdos78.erdos_78.variants.nonconstructive`).

`SimpleGraph.graphRamsey` and `SimpleGraph.classicalRamsey` are imported verbatim from
`FormalConjecturesProofs.RamseyNumbersFC` to avoid duplicate declarations in the package.
-/

@[expose] public section

set_option autoImplicit false

namespace SimpleGraph

noncomputable def diagonalRamsey (k : ℕ) : ℕ :=
  classicalRamsey k k

end SimpleGraph

namespace Erdos78

open Filter

/-! ### Step 1: Finiteness of Ramsey numbers (Erdős–Szekeres upper bound) -/

private def ramseyBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | a + 1, b + 1 => ramseyBound a (b + 1) + ramseyBound (a + 1) b

private lemma ramseyBound_pos : ∀ a b : ℕ, 1 ≤ ramseyBound a b
  | 0, _ => by simp [ramseyBound]
  | _ + 1, 0 => by simp [ramseyBound]
  | a + 1, b + 1 => by
    have ha := ramseyBound_pos a (b + 1)
    have hb := ramseyBound_pos (a + 1) b
    simp only [ramseyBound]
    omega

private lemma erdos_szekeres {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (a b : ℕ) (S : Finset V), ramseyBound a b ≤ S.card →
      (∃ K ⊆ S, G.IsNClique a K) ∨
      (∃ I ⊆ S, (Gᶜ).IsNClique b I)
  | 0, _, S, _ =>
    Or.inl ⟨∅, Finset.empty_subset S, by simp [SimpleGraph.isNClique_iff]⟩
  | _ + 1, 0, S, _ =>
    Or.inr ⟨∅, Finset.empty_subset S, by simp [SimpleGraph.isNClique_iff]⟩
  | a + 1, b + 1, S, hS => by
    classical
    simp only [ramseyBound] at hS
    have ha := ramseyBound_pos a (b + 1)
    have hb := ramseyBound_pos (a + 1) b
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    let S' : Finset V := S.erase v
    let N : Finset V := S'.filter (fun w => G.Adj v w)
    let M : Finset V := S'.filter (fun w => ¬ G.Adj v w)
    have hS' : S'.card = S.card - 1 := Finset.card_erase_of_mem hv
    have hNM : N.card + M.card = S'.card :=
      Finset.card_filter_add_card_filter_not (s := S') (fun w => G.Adj v w)
    have hbranch : ramseyBound a (b + 1) ≤ N.card ∨ ramseyBound (a + 1) b ≤ M.card := by omega
    rcases hbranch with hN | hM
    · rcases erdos_szekeres G a (b + 1) N hN with ⟨K, hKN, hKc⟩ | ⟨I, hIN, hIc⟩
      · left
        have hvN : v ∉ N := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hvK : v ∉ K := fun h => hvN (hKN h)
        refine ⟨insert v K, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxK
          · exact hv
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hKN hxK)).1
        · rw [SimpleGraph.isNClique_iff]
          refine ⟨?_, ?_⟩
          · rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem (by simpa using hvK)]
            exact ⟨hKc.isClique, fun w hw => (Finset.mem_filter.mp (hKN (Finset.mem_coe.mp hw))).2⟩
          · rw [Finset.card_insert_of_notMem hvK, hKc.card_eq]
      · right
        exact ⟨I, fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hIN hx)).1, hIc⟩
    · rcases erdos_szekeres G (a + 1) b M hM with ⟨K, hKM, hKc⟩ | ⟨I, hIM, hIc⟩
      · left
        exact ⟨K, fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hKM hx)).1, hKc⟩
      · right
        have hvM : v ∉ M := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hvI : v ∉ I := fun h => hvM (hIM h)
        refine ⟨insert v I, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxI
          · exact hv
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hIM hxI)).1
        · rw [SimpleGraph.isNClique_iff]
          refine ⟨?_, ?_⟩
          · rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem (by simpa using hvI)]
            refine ⟨hIc.isClique, fun w hw => ?_⟩
            have hwM := Finset.mem_filter.mp (hIM (Finset.mem_coe.mp hw))
            have hne : v ≠ w := Ne.symm (Finset.mem_erase.mp hwM.1).1
            exact ⟨hne, hwM.2⟩
          · rw [Finset.card_insert_of_notMem hvI, hIc.card_eq]
termination_by a b _ _ => a + b

/-! ### Step 2: Lower-bound criterion for `SimpleGraph.diagonalRamsey` -/

private def IsDiagRamsey (n k : ℕ) : Prop :=
  ∀ C : SimpleGraph (Fin n), ¬ (C.CliqueFree k ∧ (Cᶜ).CliqueFree k)

private lemma diagonalRamsey_eq_sInf (k : ℕ) :
    SimpleGraph.diagonalRamsey k = sInf { n : ℕ | IsDiagRamsey n k } := by
  unfold SimpleGraph.diagonalRamsey SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, IsDiagRamsey, not_and_or,
    SimpleGraph.not_cliqueFree_iff_top_isContained]

private lemma isDiagRamsey_ramseyBound (k : ℕ) : IsDiagRamsey (ramseyBound k k) k := by
  intro C ⟨hC, hCc⟩
  have hcard : ramseyBound k k ≤ (Finset.univ : Finset (Fin (ramseyBound k k))).card := by
    simp
  rcases erdos_szekeres C k k Finset.univ hcard with ⟨K, _, hK⟩ | ⟨I, _, hI⟩
  · exact hC K hK
  · exact hCc I hI

private lemma cliqueFree_comap {α β : Type*} {G : SimpleGraph β} {k : ℕ}
    (f : α ↪ β) (hG : G.CliqueFree k) : (G.comap f).CliqueFree k := by
  intro s hs
  refine hG (s.map f) ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  exact hs.1 ha hb (fun h => hxy (congrArg f h))

private lemma compl_comap {α β : Type*} (G : SimpleGraph β) (f : α ↪ β) :
    (G.comap f)ᶜ = (Gᶜ).comap f := by
  ext x y
  simp [SimpleGraph.compl_adj, f.injective.ne_iff]

private lemma lt_diagonalRamsey_of_witness {n k : ℕ}
    (h : ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ (Gᶜ).CliqueFree k) :
    n < SimpleGraph.diagonalRamsey k := by
  rw [diagonalRamsey_eq_sInf]
  suffices hle : n + 1 ≤ sInf { m : ℕ | IsDiagRamsey m k } by omega
  refine le_csInf ⟨ramseyBound k k, isDiagRamsey_ramseyBound k⟩ ?_
  intro m hm
  by_contra hlt
  have hmn : m ≤ n := by omega
  rcases h with ⟨G, hG, hGc⟩
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  refine hm (G.comap f) ⟨cliqueFree_comap f hG, ?_⟩
  rw [compl_comap]
  exact cliqueFree_comap f hGc

/-! ### Step 3: Erdős (1947) counting argument -/

private def toGraph {n : ℕ} (A : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ A
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma pairs_subset_of_isNClique {n k : ℕ} {A : Finset (Finset (Fin n))}
    {S : Finset (Fin n)} (hS : (toGraph A).IsNClique k S) :
    S.powersetCard 2 ⊆ A := by
  intro e he
  rw [Finset.mem_powersetCard] at he
  rcases Finset.card_eq_two.mp he.2 with ⟨u, v, huv, rfl⟩
  have hu : u ∈ S := he.1 (Finset.mem_insert_self u {v})
  have hv : v ∈ S := he.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  exact (hS.1 hu hv huv).2

private lemma pairs_disjoint_of_compl_isNClique {n k : ℕ} {A : Finset (Finset (Fin n))}
    {S : Finset (Fin n)} (hS : ((toGraph A)ᶜ).IsNClique k S) :
    Disjoint (S.powersetCard 2) A := by
  rw [Finset.disjoint_left]
  intro e he heA
  rw [Finset.mem_powersetCard] at he
  rcases Finset.card_eq_two.mp he.2 with ⟨u, v, huv, rfl⟩
  have hu : u ∈ S := he.1 (Finset.mem_insert_self u {v})
  have hv : v ∈ S := he.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  exact (hS.1 hu hv huv).2 ⟨huv, heA⟩

private lemma exists_good_graph_of_choose_lt {n k : ℕ}
    (h : 2 * n.choose k < 2 ^ (k.choose 2)) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ (Gᶜ).CliqueFree k := by
  let U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  let ks : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let badClique : Finset (Finset (Finset (Fin n))) :=
    ks.biUnion (fun S => U.powerset.filter (fun A => S.powersetCard 2 ⊆ A))
  let badIndep : Finset (Finset (Finset (Fin n))) :=
    ks.biUnion (fun S => U.powerset.filter (fun A => Disjoint (S.powersetCard 2) A))
  let bad := badClique ∪ badIndep
  have hUcard : U.card = n.choose 2 := by
    simp [U]
  have hksCard : ks.card = n.choose k := by
    simp [ks]
  have hbadClique_card : badClique.card ≤ n.choose k * 2 ^ (n.choose 2 - k.choose 2) := by
    calc badClique.card
        ≤ ∑ S ∈ ks, (U.powerset.filter (fun A => S.powersetCard 2 ⊆ A)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ ks, 2 ^ (n.choose 2 - k.choose 2) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
          have hPsub : S.powersetCard 2 ⊆ U := Finset.powersetCard_mono (Finset.subset_univ S)
          have hPcard : (S.powersetCard 2).card = k.choose 2 := by
            rw [Finset.card_powersetCard, hScard]
          have hsub : U.powerset.filter (fun A => S.powersetCard 2 ⊆ A) ⊆
              ((U \ S.powersetCard 2).powerset).image (fun B => B ∪ S.powersetCard 2) := by
            intro A hA
            rw [Finset.mem_filter, Finset.mem_powerset] at hA
            refine Finset.mem_image.mpr ⟨A \ S.powersetCard 2, ?_, Finset.sdiff_union_of_subset hA.2⟩
            rw [Finset.mem_powerset]
            exact Finset.sdiff_subset_sdiff hA.1 (Finset.Subset.refl _)
          calc (U.powerset.filter (fun A => S.powersetCard 2 ⊆ A)).card
              ≤ (((U \ S.powersetCard 2).powerset).image (fun B => B ∪ S.powersetCard 2)).card :=
                Finset.card_le_card hsub
            _ ≤ ((U \ S.powersetCard 2).powerset).card := Finset.card_image_le
            _ = 2 ^ (U \ S.powersetCard 2).card := Finset.card_powerset _
            _ = 2 ^ (n.choose 2 - k.choose 2) := by
                rw [Finset.card_sdiff_of_subset hPsub, hUcard, hPcard]
      _ = n.choose k * 2 ^ (n.choose 2 - k.choose 2) := by
          rw [Finset.sum_const, smul_eq_mul, hksCard]
  have hbadIndep_card : badIndep.card ≤ n.choose k * 2 ^ (n.choose 2 - k.choose 2) := by
    calc badIndep.card
        ≤ ∑ S ∈ ks, (U.powerset.filter (fun A => Disjoint (S.powersetCard 2) A)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ ks, 2 ^ (n.choose 2 - k.choose 2) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
          have hPsub : S.powersetCard 2 ⊆ U := Finset.powersetCard_mono (Finset.subset_univ S)
          have hPcard : (S.powersetCard 2).card = k.choose 2 := by
            rw [Finset.card_powersetCard, hScard]
          have hsub : U.powerset.filter (fun A => Disjoint (S.powersetCard 2) A) ⊆
              (U \ S.powersetCard 2).powerset := by
            intro A hA
            rw [Finset.mem_filter, Finset.mem_powerset] at hA
            rw [Finset.mem_powerset]
            exact Finset.subset_sdiff.mpr ⟨hA.1, hA.2.symm⟩
          calc (U.powerset.filter (fun A => Disjoint (S.powersetCard 2) A)).card
              ≤ ((U \ S.powersetCard 2).powerset).card := Finset.card_le_card hsub
            _ = 2 ^ (U \ S.powersetCard 2).card := Finset.card_powerset _
            _ = 2 ^ (n.choose 2 - k.choose 2) := by
                rw [Finset.card_sdiff_of_subset hPsub, hUcard, hPcard]
      _ = n.choose k * 2 ^ (n.choose 2 - k.choose 2) := by
          rw [Finset.sum_const, smul_eq_mul, hksCard]
  have hbad_card : bad.card ≤ 2 * n.choose k * 2 ^ (n.choose 2 - k.choose 2) := by
    have hu : bad.card ≤ badClique.card + badIndep.card := Finset.card_union_le _ _
    linarith
  have hbad_lt : bad.card < U.powerset.card := by
    rw [Finset.card_powerset, hUcard]
    by_cases hkn : k ≤ n
    · have hchoose_le : k.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hkn
      have hmul : bad.card * 2 ^ (k.choose 2) < 2 ^ (n.choose 2) * 2 ^ (k.choose 2) := by
        calc bad.card * 2 ^ (k.choose 2)
            ≤ (2 * n.choose k * 2 ^ (n.choose 2 - k.choose 2)) * 2 ^ (k.choose 2) :=
              Nat.mul_le_mul_right _ hbad_card
          _ = 2 * n.choose k * (2 ^ (n.choose 2 - k.choose 2) * 2 ^ (k.choose 2)) := by ring
          _ = 2 * n.choose k * 2 ^ (n.choose 2) := by
              rw [← pow_add, Nat.sub_add_cancel hchoose_le]
          _ < 2 ^ (k.choose 2) * 2 ^ (n.choose 2) :=
              Nat.mul_lt_mul_of_pos_right h (by positivity)
          _ = 2 ^ (n.choose 2) * 2 ^ (k.choose 2) := mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right hmul
    · have hzero : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero] at hbad_card
      simp only [mul_zero, zero_mul, Nat.le_zero] at hbad_card
      rw [hbad_card]
      positivity
  have hnot_sub : ¬ U.powerset ⊆ bad := fun hsub =>
    not_le_of_gt hbad_lt (Finset.card_le_card hsub)
  rcases Finset.not_subset.mp hnot_sub with ⟨A, hAU, hAbad⟩
  refine ⟨toGraph A, ?_, ?_⟩
  · intro S hS
    apply hAbad
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩)
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.card_eq⟩
    · exact Finset.mem_filter.mpr ⟨hAU, pairs_subset_of_isNClique hS⟩
  · intro S hS
    apply hAbad
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩)
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.card_eq⟩
    · exact Finset.mem_filter.mpr ⟨hAU, pairs_disjoint_of_compl_isNClique hS⟩

/-! ### Step 4: Exponential numerical bounds -/

private lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : n.descFactorial k = k.factorial * n.choose k :=
    Nat.descFactorial_eq_factorial_mul_choose n k
  have h2 : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
  have h3 : 1 ≤ k.factorial := Nat.factorial_pos k
  calc n.choose k = 1 * n.choose k := (one_mul _).symm
    _ ≤ k.factorial * n.choose k := Nat.mul_le_mul_right _ h3
    _ = n.descFactorial k := h1.symm
    _ ≤ n ^ k := h2

private lemma two_mul_choose_lt_two_pow_choose_two {k : ℕ} (hk : 6 ≤ k) :
    2 * (2 ^ (k / 3)).choose k < 2 ^ (k.choose 2) := by
  have hexp : 1 + (k / 3) * k < k.choose 2 := by
    rw [Nat.choose_two_right]
    have hq : 3 * (k / 3) ≤ k := Nat.mul_div_le k 3
    have hmul : 2 * (1 + (k / 3) * k) + 1 < k * (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      nlinarith
    omega
  calc 2 * (2 ^ (k / 3)).choose k
      ≤ 2 * (2 ^ (k / 3)) ^ k := Nat.mul_le_mul_left 2 (choose_le_pow _ _)
    _ = 2 ^ (1 + (k / 3) * k) := by
        rw [← pow_mul, pow_add, pow_one]
    _ < 2 ^ (k.choose 2) := Nat.pow_lt_pow_right (by norm_num) hexp

private lemma pow_1331_mul_two_le_pow_2000 : ∀ q : ℕ, 2 ≤ q → 1331 ^ q * 2 ≤ 2000 ^ q
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by norm_num
  | q + 3, _ => by
    have ih := pow_1331_mul_two_le_pow_2000 (q + 2) (by omega)
    calc 1331 ^ (q + 3) * 2
        = 1331 * (1331 ^ (q + 2) * 2) := by ring
      _ ≤ 1331 * 2000 ^ (q + 2) := Nat.mul_le_mul_left 1331 ih
      _ ≤ 2000 * 2000 ^ (q + 2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2000 ^ (q + 3) := by ring

private lemma pow_11_le_pow_10_mul_two_pow {k : ℕ} (hk : 6 ≤ k) :
    11 ^ k ≤ 10 ^ k * 2 ^ (k / 3) := by
  set q := k / 3
  set r := k % 3
  have hkqr : k = 3 * q + r := (Nat.div_add_mod k 3).symm
  have hq : 2 ≤ q := by omega
  have hr : r < 3 := Nat.mod_lt k (by norm_num)
  have hr_ineq : 11 ^ r ≤ 2 * 10 ^ r := by
    interval_cases r <;> norm_num
  have hq_ineq : 1331 ^ q * 2 ≤ 2000 ^ q := pow_1331_mul_two_le_pow_2000 q hq
  rw [hkqr]
  calc 11 ^ (3 * q + r)
      = 1331 ^ q * 11 ^ r := by
          rw [pow_add, pow_mul]; norm_num
    _ ≤ 1331 ^ q * (2 * 10 ^ r) := Nat.mul_le_mul_left _ hr_ineq
    _ = (1331 ^ q * 2) * 10 ^ r := by ring
    _ ≤ 2000 ^ q * 10 ^ r := Nat.mul_le_mul_right _ hq_ineq
    _ = 10 ^ (3 * q + r) * 2 ^ q := by
          have h2000 : (2000 : ℕ) = 10 ^ 3 * 2 := by norm_num
          rw [h2000, mul_pow, ← pow_mul, pow_add]
          ring

/-! ### Main theorem -/

theorem erdos_78.variants.nonconstructive :
    ∃ C > (1 : ℝ), ∀ᶠ k in atTop, C ^ k < (SimpleGraph.diagonalRamsey k : ℝ) := by
  refine ⟨(11 : ℝ) / 10, by norm_num, Filter.eventually_atTop.mpr ⟨6, fun k hk => ?_⟩⟩
  have hlt : 2 ^ (k / 3) < SimpleGraph.diagonalRamsey k :=
    lt_diagonalRamsey_of_witness
      (exists_good_graph_of_choose_lt (two_mul_choose_lt_two_pow_choose_two hk))
  have hnat : (11 : ℝ) ^ k ≤ (10 : ℝ) ^ k * ((2 ^ (k / 3) : ℕ) : ℝ) := by
    exact_mod_cast pow_11_le_pow_10_mul_two_pow hk
  have hC : ((11 : ℝ) / 10) ^ k ≤ ((2 ^ (k / 3) : ℕ) : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    simpa [mul_comm] using hnat
  have hltR : ((2 ^ (k / 3) : ℕ) : ℝ) < (SimpleGraph.diagonalRamsey k : ℝ) := by
    exact_mod_cast hlt
  exact lt_of_le_of_lt hC hltR

end Erdos78
