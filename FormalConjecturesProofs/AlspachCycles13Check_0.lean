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

public import FormalConjecturesProofs.AlspachCyclesFC
public import FormalConjecturesProofs.AlspachCyclesDecode
public import FormalConjecturesProofs.AlspachCyclesData13_0

/-!
# Kernel checks of the `n = 13` certificates (part 0)
-/

@[expose] public section

namespace AlspachConjecture

set_option maxRecDepth 100000

theorem check13_0 : (Data13.t13_0.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_1 : (Data13.t13_1.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_2 : (Data13.t13_2.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_3 : (Data13.t13_3.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_4 : (Data13.t13_4.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_5 : (Data13.t13_5.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_6 : (Data13.t13_6.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_7 : (Data13.t13_7.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_8 : (Data13.t13_8.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_9 : (Data13.t13_9.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_10 : (Data13.t13_10.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_11 : (Data13.t13_11.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_12 : (Data13.t13_12.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_13 : (Data13.t13_13.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_14 : (Data13.t13_14.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_15 : (Data13.t13_15.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_16 : (Data13.t13_16.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_17 : (Data13.t13_17.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_18 : (Data13.t13_18.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_19 : (Data13.t13_19.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_20 : (Data13.t13_20.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_21 : (Data13.t13_21.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_22 : (Data13.t13_22.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_23 : (Data13.t13_23.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_24 : (Data13.t13_24.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_25 : (Data13.t13_25.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_26 : (Data13.t13_26.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_27 : (Data13.t13_27.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_28 : (Data13.t13_28.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_29 : (Data13.t13_29.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_30 : (Data13.t13_30.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_31 : (Data13.t13_31.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_32 : (Data13.t13_32.map (decode 13)).all check = true := by
  decide +kernel

/-- The packed `n = 13` certificates of part 0. -/
def part13_0 : List (List ℕ) :=
  Data13.t13_0 ++ Data13.t13_1 ++ Data13.t13_2 ++ Data13.t13_3 ++ Data13.t13_4 ++ Data13.t13_5 ++
    Data13.t13_6 ++ Data13.t13_7 ++ Data13.t13_8 ++ Data13.t13_9 ++ Data13.t13_10 ++
    Data13.t13_11 ++ Data13.t13_12 ++ Data13.t13_13 ++ Data13.t13_14 ++ Data13.t13_15 ++
    Data13.t13_16 ++ Data13.t13_17 ++ Data13.t13_18 ++ Data13.t13_19 ++ Data13.t13_20 ++
    Data13.t13_21 ++ Data13.t13_22 ++ Data13.t13_23 ++ Data13.t13_24 ++ Data13.t13_25 ++
    Data13.t13_26 ++ Data13.t13_27 ++ Data13.t13_28 ++ Data13.t13_29 ++ Data13.t13_30 ++
    Data13.t13_31 ++ Data13.t13_32

theorem checkPart13_0 : (part13_0.map (decode 13)).all check = true := by
  simp only [part13_0, List.map_append, List.all_append,
    check13_0, check13_1, check13_2, check13_3, check13_4, check13_5, check13_6, check13_7,
      check13_8, check13_9, check13_10, check13_11, check13_12, check13_13, check13_14, check13_15,
      check13_16, check13_17, check13_18, check13_19, check13_20, check13_21, check13_22,
      check13_23, check13_24, check13_25, check13_26, check13_27, check13_28, check13_29,
      check13_30, check13_31, check13_32,
    Bool.and_self]

end AlspachConjecture
