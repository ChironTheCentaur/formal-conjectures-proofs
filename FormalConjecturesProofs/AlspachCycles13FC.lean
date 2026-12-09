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

public import FormalConjecturesProofs.AlspachWaleckiFC
public import FormalConjecturesProofs.AlspachCycles13Cover
public import FormalConjecturesProofs.AlspachCycles13Check_0
public import FormalConjecturesProofs.AlspachCycles13Check_1
public import FormalConjecturesProofs.AlspachCycles13Check_2
public import FormalConjecturesProofs.AlspachCycles13Check_3

/-!
# Alspach's conjecture for every odd `n ≤ 13`, and the Hamilton case for every odd `n`

* `alspachFor_13`: all `52273` admissible length lists for `n = 13`, from packed certificates
  (`AlspachCyclesData13_*`, decoded by `decode`) checked block by block in the kernel
  (`AlspachCycles13Check_*`); that every length list is covered is split by prefix in
  `AlspachCycles13Cover` (one kernel run over all `52273` lists does not fit in memory).
* `alspach_conjecture_of_le_thirteen`: the upstream `alspach_conjecture` statement with the
  extra hypothesis `n ≤ 13` (`55846` length lists in all).
* `alspach_conjecture.variants.long_cycles_of_le_thirteen`: the same for `long_cycles`.
* `alspach_conjecture.variants.hamilton`: the upstream statement with the length hypothesis
  `3 ≤ x ∧ x ≤ n` replaced by `x = n`, for EVERY odd `n` (Walecki, `AlspachWaleckiFC`).
-/

@[expose] public section

set_option autoImplicit false

open SimpleGraph Finset

namespace AlspachConjecture

set_option maxRecDepth 100000

/-- All `52273` packed certificates for `n = 13`. -/
def part13 : List (List ℕ) := part13_0 ++ part13_1 ++ part13_2 ++ part13_3

/-- The length lists of the decoded table are exactly `q13`. -/
theorem lens13 : ((part13.map (decode 13)).map fun c => c.map List.length) = q13 := by
  simp only [part13, part13_0, part13_1, part13_2, part13_3, List.map_append, List.append_assoc,
    lens13_0, lens13_1, lens13_2, lens13_3, lens13_4, lens13_5, lens13_6, lens13_7, lens13_8,
    lens13_9, lens13_10, lens13_11, lens13_12, lens13_13, lens13_14, lens13_15, lens13_16,
    lens13_17, lens13_18, lens13_19, lens13_20, lens13_21, lens13_22, lens13_23, lens13_24,
    lens13_25, lens13_26, lens13_27, lens13_28, lens13_29, lens13_30, lens13_31, lens13_32,
    lens13_33, lens13_34, lens13_35, lens13_36, lens13_37, lens13_38, lens13_39, lens13_40,
    lens13_41, lens13_42, lens13_43, lens13_44, lens13_45, lens13_46, lens13_47, lens13_48,
    lens13_49, lens13_50, lens13_51, lens13_52, lens13_53, lens13_54, lens13_55, lens13_56,
    lens13_57, lens13_58, lens13_59, lens13_60, lens13_61, lens13_62, lens13_63, lens13_64,
    lens13_65, lens13_66, lens13_67, lens13_68, lens13_69, lens13_70, lens13_71, lens13_72,
    lens13_73, lens13_74, lens13_75, lens13_76, lens13_77, lens13_78, lens13_79, lens13_80,
    lens13_81, lens13_82, lens13_83, lens13_84, lens13_85, lens13_86, lens13_87, lens13_88,
    lens13_89, lens13_90, lens13_91, lens13_92, lens13_93, lens13_94, lens13_95, lens13_96,
    lens13_97, lens13_98, lens13_99, lens13_100, lens13_101, lens13_102, lens13_103, lens13_104,
    lens13_105, lens13_106, lens13_107, lens13_108, lens13_109, lens13_110, lens13_111,
    lens13_112, lens13_113, lens13_114, lens13_115, lens13_116, lens13_117, lens13_118,
    lens13_119, lens13_120, lens13_121, lens13_122, lens13_123, lens13_124, lens13_125,
    lens13_126, lens13_127, lens13_128, lens13_129, lens13_130, q13, r13_0, r13_1, r13_2, r13_3,
    r13_4, r13_5, r13_6, r13_7, r13_8, r13_9, r13_10, r13_11, r13_12, r13_13, r13_14, r13_15,
    r13_16, r13_17, r13_18, r13_19, r13_20, r13_21, r13_22, r13_23, r13_24, r13_25, r13_26,
    r13_27, r13_28, r13_29, r13_30, r13_31, r13_32, r13_33, r13_34, r13_35, r13_36, r13_37,
    r13_38, r13_39, r13_40, r13_41, r13_42, r13_43, r13_44, r13_45, r13_46, r13_47, r13_48,
    r13_49, r13_50, r13_51, r13_52, r13_53, r13_54, r13_55, r13_56, r13_57, r13_58, r13_59,
    r13_60, r13_61, r13_62, r13_63, r13_64, r13_65, r13_66, r13_67, r13_68, r13_69, r13_70,
    r13_71, r13_72, r13_73, r13_74, r13_75, r13_76, r13_77, r13_78, r13_79, r13_80, r13_81,
    r13_82, r13_83, r13_84, r13_85, r13_86, r13_87, r13_88, r13_89, r13_90, r13_91, r13_92,
    r13_93, r13_94, r13_95, r13_96, r13_97, r13_98, r13_99, r13_100, r13_101, r13_102, r13_103,
    r13_104, r13_105, r13_106, r13_107, r13_108, r13_109, r13_110, r13_111, r13_112, r13_113,
    r13_114, r13_115, r13_116, r13_117, r13_118, r13_119, r13_120, r13_121, r13_122, r13_123,
    r13_124, r13_125, r13_126, r13_127, r13_128, r13_129, r13_130]

theorem alspachFor_13 : AlspachFor 13 :=
  of_cover 13 (part13.map (decode 13)) (fun p hp => lens13 ▸ cover13 p hp) (by
    simp only [part13, List.map_append, List.all_append, checkPart13_0, checkPart13_1,
      checkPart13_2, checkPart13_3, Bool.and_self])

/-- `alspach_conjecture` for every odd `n ≤ 13`. -/
theorem alspach_conjecture_of_le_thirteen :
    ∀ (n : ℕ), Odd n → n ≤ 13 → ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) →
      m.sum = n.choose 2 →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m := by
  intro n hn hn13
  by_cases h11 : n ≤ 11
  · exact alspach_conjecture_of_le_eleven n hn h11
  · have : n = 12 ∨ n = 13 := by omega
    rcases this with rfl | rfl
    · exact absurd hn (by decide)
    · exact alspachFor_13

/-- `alspach_conjecture.variants.long_cycles` for every odd `n ≤ 13`. -/
theorem alspach_conjecture.variants.long_cycles_of_le_thirteen (n : ℕ) (hn : Odd n)
    (hn13 : n ≤ 13) (m : Multiset ℕ) (hm : ∀ x ∈ m, (n + 5) / 2 ≤ x ∧ x ≤ n)
    (hsum : m.sum = n.choose 2) :
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m :=
  alspach_conjecture_of_le_thirteen n hn hn13 m
    (fun x hx => ⟨by have := (hm x hx).1; have := hn.pos; omega, (hm x hx).2⟩) hsum

/-- **The Hamilton case of Alspach's conjecture, for every odd `n`** (Walecki). -/
theorem alspach_conjecture.variants.hamilton :
    ∀ (n : ℕ), Odd n → ∀ m : Multiset ℕ, (∀ x ∈ m, x = n) → m.sum = n.choose 2 →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m := by
  intro n hn m hm hsum
  obtain ⟨k, rfl⟩ := hn
  have hrep : m = Multiset.replicate (Multiset.card m) (2 * k + 1) :=
    Multiset.eq_replicate.mpr ⟨rfl, hm⟩
  have hcard : Multiset.card m = k := by
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, Nat.choose_two_right,
      Nat.add_sub_cancel] at hsum
    have h2 : (2 * k + 1) * (2 * k) / 2 = k * (2 * k + 1) := by
      rw [show (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [h2] at hsum
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * k + 1) hsum
  rw [hrep, hcard]
  exact walecki_decomposition k

end AlspachConjecture
