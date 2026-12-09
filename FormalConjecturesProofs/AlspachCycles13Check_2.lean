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
public import FormalConjecturesProofs.AlspachCyclesData13_2

/-!
# Kernel checks of the `n = 13` certificates (part 2)
-/

@[expose] public section

namespace AlspachConjecture

set_option maxRecDepth 100000

theorem check13_66 : (Data13.t13_66.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_67 : (Data13.t13_67.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_68 : (Data13.t13_68.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_69 : (Data13.t13_69.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_70 : (Data13.t13_70.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_71 : (Data13.t13_71.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_72 : (Data13.t13_72.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_73 : (Data13.t13_73.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_74 : (Data13.t13_74.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_75 : (Data13.t13_75.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_76 : (Data13.t13_76.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_77 : (Data13.t13_77.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_78 : (Data13.t13_78.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_79 : (Data13.t13_79.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_80 : (Data13.t13_80.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_81 : (Data13.t13_81.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_82 : (Data13.t13_82.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_83 : (Data13.t13_83.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_84 : (Data13.t13_84.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_85 : (Data13.t13_85.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_86 : (Data13.t13_86.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_87 : (Data13.t13_87.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_88 : (Data13.t13_88.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_89 : (Data13.t13_89.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_90 : (Data13.t13_90.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_91 : (Data13.t13_91.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_92 : (Data13.t13_92.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_93 : (Data13.t13_93.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_94 : (Data13.t13_94.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_95 : (Data13.t13_95.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_96 : (Data13.t13_96.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_97 : (Data13.t13_97.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_98 : (Data13.t13_98.map (decode 13)).all check = true := by
  decide +kernel

/-- The packed `n = 13` certificates of part 2. -/
def part13_2 : List (List ℕ) :=
  Data13.t13_66 ++ Data13.t13_67 ++ Data13.t13_68 ++ Data13.t13_69 ++ Data13.t13_70 ++
    Data13.t13_71 ++ Data13.t13_72 ++ Data13.t13_73 ++ Data13.t13_74 ++ Data13.t13_75 ++
    Data13.t13_76 ++ Data13.t13_77 ++ Data13.t13_78 ++ Data13.t13_79 ++ Data13.t13_80 ++
    Data13.t13_81 ++ Data13.t13_82 ++ Data13.t13_83 ++ Data13.t13_84 ++ Data13.t13_85 ++
    Data13.t13_86 ++ Data13.t13_87 ++ Data13.t13_88 ++ Data13.t13_89 ++ Data13.t13_90 ++
    Data13.t13_91 ++ Data13.t13_92 ++ Data13.t13_93 ++ Data13.t13_94 ++ Data13.t13_95 ++
    Data13.t13_96 ++ Data13.t13_97 ++ Data13.t13_98

theorem checkPart13_2 : (part13_2.map (decode 13)).all check = true := by
  simp only [part13_2, List.map_append, List.all_append,
    check13_66, check13_67, check13_68, check13_69, check13_70, check13_71, check13_72, check13_73,
      check13_74, check13_75, check13_76, check13_77, check13_78, check13_79, check13_80,
      check13_81, check13_82, check13_83, check13_84, check13_85, check13_86, check13_87,
      check13_88, check13_89, check13_90, check13_91, check13_92, check13_93, check13_94,
      check13_95, check13_96, check13_97, check13_98,
    Bool.and_self]

end AlspachConjecture
