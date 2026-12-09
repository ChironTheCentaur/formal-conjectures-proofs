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
public import FormalConjecturesProofs.AlspachCyclesData13_1

/-!
# Kernel checks of the `n = 13` certificates (part 1)
-/

@[expose] public section

namespace AlspachConjecture

set_option maxRecDepth 100000

theorem check13_33 : (Data13.t13_33.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_34 : (Data13.t13_34.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_35 : (Data13.t13_35.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_36 : (Data13.t13_36.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_37 : (Data13.t13_37.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_38 : (Data13.t13_38.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_39 : (Data13.t13_39.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_40 : (Data13.t13_40.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_41 : (Data13.t13_41.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_42 : (Data13.t13_42.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_43 : (Data13.t13_43.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_44 : (Data13.t13_44.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_45 : (Data13.t13_45.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_46 : (Data13.t13_46.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_47 : (Data13.t13_47.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_48 : (Data13.t13_48.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_49 : (Data13.t13_49.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_50 : (Data13.t13_50.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_51 : (Data13.t13_51.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_52 : (Data13.t13_52.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_53 : (Data13.t13_53.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_54 : (Data13.t13_54.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_55 : (Data13.t13_55.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_56 : (Data13.t13_56.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_57 : (Data13.t13_57.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_58 : (Data13.t13_58.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_59 : (Data13.t13_59.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_60 : (Data13.t13_60.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_61 : (Data13.t13_61.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_62 : (Data13.t13_62.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_63 : (Data13.t13_63.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_64 : (Data13.t13_64.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_65 : (Data13.t13_65.map (decode 13)).all check = true := by
  decide +kernel

/-- The packed `n = 13` certificates of part 1. -/
def part13_1 : List (List ℕ) :=
  Data13.t13_33 ++ Data13.t13_34 ++ Data13.t13_35 ++ Data13.t13_36 ++ Data13.t13_37 ++
    Data13.t13_38 ++ Data13.t13_39 ++ Data13.t13_40 ++ Data13.t13_41 ++ Data13.t13_42 ++
    Data13.t13_43 ++ Data13.t13_44 ++ Data13.t13_45 ++ Data13.t13_46 ++ Data13.t13_47 ++
    Data13.t13_48 ++ Data13.t13_49 ++ Data13.t13_50 ++ Data13.t13_51 ++ Data13.t13_52 ++
    Data13.t13_53 ++ Data13.t13_54 ++ Data13.t13_55 ++ Data13.t13_56 ++ Data13.t13_57 ++
    Data13.t13_58 ++ Data13.t13_59 ++ Data13.t13_60 ++ Data13.t13_61 ++ Data13.t13_62 ++
    Data13.t13_63 ++ Data13.t13_64 ++ Data13.t13_65

theorem checkPart13_1 : (part13_1.map (decode 13)).all check = true := by
  simp only [part13_1, List.map_append, List.all_append,
    check13_33, check13_34, check13_35, check13_36, check13_37, check13_38, check13_39, check13_40,
      check13_41, check13_42, check13_43, check13_44, check13_45, check13_46, check13_47,
      check13_48, check13_49, check13_50, check13_51, check13_52, check13_53, check13_54,
      check13_55, check13_56, check13_57, check13_58, check13_59, check13_60, check13_61,
      check13_62, check13_63, check13_64, check13_65,
    Bool.and_self]

end AlspachConjecture
