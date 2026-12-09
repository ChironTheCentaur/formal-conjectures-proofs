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
public import FormalConjecturesProofs.AlspachCyclesData13_3

/-!
# Kernel checks of the `n = 13` certificates (part 3)
-/

@[expose] public section

namespace AlspachConjecture

set_option maxRecDepth 100000

theorem check13_99 : (Data13.t13_99.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_100 : (Data13.t13_100.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_101 : (Data13.t13_101.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_102 : (Data13.t13_102.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_103 : (Data13.t13_103.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_104 : (Data13.t13_104.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_105 : (Data13.t13_105.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_106 : (Data13.t13_106.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_107 : (Data13.t13_107.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_108 : (Data13.t13_108.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_109 : (Data13.t13_109.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_110 : (Data13.t13_110.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_111 : (Data13.t13_111.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_112 : (Data13.t13_112.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_113 : (Data13.t13_113.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_114 : (Data13.t13_114.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_115 : (Data13.t13_115.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_116 : (Data13.t13_116.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_117 : (Data13.t13_117.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_118 : (Data13.t13_118.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_119 : (Data13.t13_119.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_120 : (Data13.t13_120.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_121 : (Data13.t13_121.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_122 : (Data13.t13_122.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_123 : (Data13.t13_123.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_124 : (Data13.t13_124.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_125 : (Data13.t13_125.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_126 : (Data13.t13_126.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_127 : (Data13.t13_127.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_128 : (Data13.t13_128.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_129 : (Data13.t13_129.map (decode 13)).all check = true := by
  decide +kernel

theorem check13_130 : (Data13.t13_130.map (decode 13)).all check = true := by
  decide +kernel

/-- The packed `n = 13` certificates of part 3. -/
def part13_3 : List (List ℕ) :=
  Data13.t13_99 ++ Data13.t13_100 ++ Data13.t13_101 ++ Data13.t13_102 ++ Data13.t13_103 ++
    Data13.t13_104 ++ Data13.t13_105 ++ Data13.t13_106 ++ Data13.t13_107 ++ Data13.t13_108 ++
    Data13.t13_109 ++ Data13.t13_110 ++ Data13.t13_111 ++ Data13.t13_112 ++ Data13.t13_113 ++
    Data13.t13_114 ++ Data13.t13_115 ++ Data13.t13_116 ++ Data13.t13_117 ++ Data13.t13_118 ++
    Data13.t13_119 ++ Data13.t13_120 ++ Data13.t13_121 ++ Data13.t13_122 ++ Data13.t13_123 ++
    Data13.t13_124 ++ Data13.t13_125 ++ Data13.t13_126 ++ Data13.t13_127 ++ Data13.t13_128 ++
    Data13.t13_129 ++ Data13.t13_130

theorem checkPart13_3 : (part13_3.map (decode 13)).all check = true := by
  simp only [part13_3, List.map_append, List.all_append,
    check13_99, check13_100, check13_101, check13_102, check13_103, check13_104, check13_105,
      check13_106, check13_107, check13_108, check13_109, check13_110, check13_111, check13_112,
      check13_113, check13_114, check13_115, check13_116, check13_117, check13_118, check13_119,
      check13_120, check13_121, check13_122, check13_123, check13_124, check13_125, check13_126,
      check13_127, check13_128, check13_129, check13_130,
    Bool.and_self]

end AlspachConjecture
