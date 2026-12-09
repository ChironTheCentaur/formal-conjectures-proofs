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

public import FormalConjecturesProofs.AlspachCyclesLens13_0
public import FormalConjecturesProofs.AlspachCyclesLens13_1
public import FormalConjecturesProofs.AlspachCyclesLens13_2
public import FormalConjecturesProofs.AlspachCyclesLens13_3
public import FormalConjecturesProofs.AlspachCoverFC

/-!
# Every length list for `n = 13` occurs among the certificates

`cover13` is the coverage half of `of_cover` for `n = 13`, split along the first parts of
each length list (`cov_split`) down to groups of at most 400 lists, each closed by one kernel
comparison against a slice of the length table (`cov_slice`). Machine-generated.
-/

@[expose] public section

namespace AlspachConjecture

set_option maxRecDepth 100000

/-- Length lists of blocks `130` onwards. -/
def r13_130 : List (List ℕ) := q13_130

/-- Length lists of blocks `129` onwards. -/
def r13_129 : List (List ℕ) := q13_129 ++ r13_130

/-- Length lists of blocks `128` onwards. -/
def r13_128 : List (List ℕ) := q13_128 ++ r13_129

/-- Length lists of blocks `127` onwards. -/
def r13_127 : List (List ℕ) := q13_127 ++ r13_128

/-- Length lists of blocks `126` onwards. -/
def r13_126 : List (List ℕ) := q13_126 ++ r13_127

/-- Length lists of blocks `125` onwards. -/
def r13_125 : List (List ℕ) := q13_125 ++ r13_126

/-- Length lists of blocks `124` onwards. -/
def r13_124 : List (List ℕ) := q13_124 ++ r13_125

/-- Length lists of blocks `123` onwards. -/
def r13_123 : List (List ℕ) := q13_123 ++ r13_124

/-- Length lists of blocks `122` onwards. -/
def r13_122 : List (List ℕ) := q13_122 ++ r13_123

/-- Length lists of blocks `121` onwards. -/
def r13_121 : List (List ℕ) := q13_121 ++ r13_122

/-- Length lists of blocks `120` onwards. -/
def r13_120 : List (List ℕ) := q13_120 ++ r13_121

/-- Length lists of blocks `119` onwards. -/
def r13_119 : List (List ℕ) := q13_119 ++ r13_120

/-- Length lists of blocks `118` onwards. -/
def r13_118 : List (List ℕ) := q13_118 ++ r13_119

/-- Length lists of blocks `117` onwards. -/
def r13_117 : List (List ℕ) := q13_117 ++ r13_118

/-- Length lists of blocks `116` onwards. -/
def r13_116 : List (List ℕ) := q13_116 ++ r13_117

/-- Length lists of blocks `115` onwards. -/
def r13_115 : List (List ℕ) := q13_115 ++ r13_116

/-- Length lists of blocks `114` onwards. -/
def r13_114 : List (List ℕ) := q13_114 ++ r13_115

/-- Length lists of blocks `113` onwards. -/
def r13_113 : List (List ℕ) := q13_113 ++ r13_114

/-- Length lists of blocks `112` onwards. -/
def r13_112 : List (List ℕ) := q13_112 ++ r13_113

/-- Length lists of blocks `111` onwards. -/
def r13_111 : List (List ℕ) := q13_111 ++ r13_112

/-- Length lists of blocks `110` onwards. -/
def r13_110 : List (List ℕ) := q13_110 ++ r13_111

/-- Length lists of blocks `109` onwards. -/
def r13_109 : List (List ℕ) := q13_109 ++ r13_110

/-- Length lists of blocks `108` onwards. -/
def r13_108 : List (List ℕ) := q13_108 ++ r13_109

/-- Length lists of blocks `107` onwards. -/
def r13_107 : List (List ℕ) := q13_107 ++ r13_108

/-- Length lists of blocks `106` onwards. -/
def r13_106 : List (List ℕ) := q13_106 ++ r13_107

/-- Length lists of blocks `105` onwards. -/
def r13_105 : List (List ℕ) := q13_105 ++ r13_106

/-- Length lists of blocks `104` onwards. -/
def r13_104 : List (List ℕ) := q13_104 ++ r13_105

/-- Length lists of blocks `103` onwards. -/
def r13_103 : List (List ℕ) := q13_103 ++ r13_104

/-- Length lists of blocks `102` onwards. -/
def r13_102 : List (List ℕ) := q13_102 ++ r13_103

/-- Length lists of blocks `101` onwards. -/
def r13_101 : List (List ℕ) := q13_101 ++ r13_102

/-- Length lists of blocks `100` onwards. -/
def r13_100 : List (List ℕ) := q13_100 ++ r13_101

/-- Length lists of blocks `99` onwards. -/
def r13_99 : List (List ℕ) := q13_99 ++ r13_100

/-- Length lists of blocks `98` onwards. -/
def r13_98 : List (List ℕ) := q13_98 ++ r13_99

/-- Length lists of blocks `97` onwards. -/
def r13_97 : List (List ℕ) := q13_97 ++ r13_98

/-- Length lists of blocks `96` onwards. -/
def r13_96 : List (List ℕ) := q13_96 ++ r13_97

/-- Length lists of blocks `95` onwards. -/
def r13_95 : List (List ℕ) := q13_95 ++ r13_96

/-- Length lists of blocks `94` onwards. -/
def r13_94 : List (List ℕ) := q13_94 ++ r13_95

/-- Length lists of blocks `93` onwards. -/
def r13_93 : List (List ℕ) := q13_93 ++ r13_94

/-- Length lists of blocks `92` onwards. -/
def r13_92 : List (List ℕ) := q13_92 ++ r13_93

/-- Length lists of blocks `91` onwards. -/
def r13_91 : List (List ℕ) := q13_91 ++ r13_92

/-- Length lists of blocks `90` onwards. -/
def r13_90 : List (List ℕ) := q13_90 ++ r13_91

/-- Length lists of blocks `89` onwards. -/
def r13_89 : List (List ℕ) := q13_89 ++ r13_90

/-- Length lists of blocks `88` onwards. -/
def r13_88 : List (List ℕ) := q13_88 ++ r13_89

/-- Length lists of blocks `87` onwards. -/
def r13_87 : List (List ℕ) := q13_87 ++ r13_88

/-- Length lists of blocks `86` onwards. -/
def r13_86 : List (List ℕ) := q13_86 ++ r13_87

/-- Length lists of blocks `85` onwards. -/
def r13_85 : List (List ℕ) := q13_85 ++ r13_86

/-- Length lists of blocks `84` onwards. -/
def r13_84 : List (List ℕ) := q13_84 ++ r13_85

/-- Length lists of blocks `83` onwards. -/
def r13_83 : List (List ℕ) := q13_83 ++ r13_84

/-- Length lists of blocks `82` onwards. -/
def r13_82 : List (List ℕ) := q13_82 ++ r13_83

/-- Length lists of blocks `81` onwards. -/
def r13_81 : List (List ℕ) := q13_81 ++ r13_82

/-- Length lists of blocks `80` onwards. -/
def r13_80 : List (List ℕ) := q13_80 ++ r13_81

/-- Length lists of blocks `79` onwards. -/
def r13_79 : List (List ℕ) := q13_79 ++ r13_80

/-- Length lists of blocks `78` onwards. -/
def r13_78 : List (List ℕ) := q13_78 ++ r13_79

/-- Length lists of blocks `77` onwards. -/
def r13_77 : List (List ℕ) := q13_77 ++ r13_78

/-- Length lists of blocks `76` onwards. -/
def r13_76 : List (List ℕ) := q13_76 ++ r13_77

/-- Length lists of blocks `75` onwards. -/
def r13_75 : List (List ℕ) := q13_75 ++ r13_76

/-- Length lists of blocks `74` onwards. -/
def r13_74 : List (List ℕ) := q13_74 ++ r13_75

/-- Length lists of blocks `73` onwards. -/
def r13_73 : List (List ℕ) := q13_73 ++ r13_74

/-- Length lists of blocks `72` onwards. -/
def r13_72 : List (List ℕ) := q13_72 ++ r13_73

/-- Length lists of blocks `71` onwards. -/
def r13_71 : List (List ℕ) := q13_71 ++ r13_72

/-- Length lists of blocks `70` onwards. -/
def r13_70 : List (List ℕ) := q13_70 ++ r13_71

/-- Length lists of blocks `69` onwards. -/
def r13_69 : List (List ℕ) := q13_69 ++ r13_70

/-- Length lists of blocks `68` onwards. -/
def r13_68 : List (List ℕ) := q13_68 ++ r13_69

/-- Length lists of blocks `67` onwards. -/
def r13_67 : List (List ℕ) := q13_67 ++ r13_68

/-- Length lists of blocks `66` onwards. -/
def r13_66 : List (List ℕ) := q13_66 ++ r13_67

/-- Length lists of blocks `65` onwards. -/
def r13_65 : List (List ℕ) := q13_65 ++ r13_66

/-- Length lists of blocks `64` onwards. -/
def r13_64 : List (List ℕ) := q13_64 ++ r13_65

/-- Length lists of blocks `63` onwards. -/
def r13_63 : List (List ℕ) := q13_63 ++ r13_64

/-- Length lists of blocks `62` onwards. -/
def r13_62 : List (List ℕ) := q13_62 ++ r13_63

/-- Length lists of blocks `61` onwards. -/
def r13_61 : List (List ℕ) := q13_61 ++ r13_62

/-- Length lists of blocks `60` onwards. -/
def r13_60 : List (List ℕ) := q13_60 ++ r13_61

/-- Length lists of blocks `59` onwards. -/
def r13_59 : List (List ℕ) := q13_59 ++ r13_60

/-- Length lists of blocks `58` onwards. -/
def r13_58 : List (List ℕ) := q13_58 ++ r13_59

/-- Length lists of blocks `57` onwards. -/
def r13_57 : List (List ℕ) := q13_57 ++ r13_58

/-- Length lists of blocks `56` onwards. -/
def r13_56 : List (List ℕ) := q13_56 ++ r13_57

/-- Length lists of blocks `55` onwards. -/
def r13_55 : List (List ℕ) := q13_55 ++ r13_56

/-- Length lists of blocks `54` onwards. -/
def r13_54 : List (List ℕ) := q13_54 ++ r13_55

/-- Length lists of blocks `53` onwards. -/
def r13_53 : List (List ℕ) := q13_53 ++ r13_54

/-- Length lists of blocks `52` onwards. -/
def r13_52 : List (List ℕ) := q13_52 ++ r13_53

/-- Length lists of blocks `51` onwards. -/
def r13_51 : List (List ℕ) := q13_51 ++ r13_52

/-- Length lists of blocks `50` onwards. -/
def r13_50 : List (List ℕ) := q13_50 ++ r13_51

/-- Length lists of blocks `49` onwards. -/
def r13_49 : List (List ℕ) := q13_49 ++ r13_50

/-- Length lists of blocks `48` onwards. -/
def r13_48 : List (List ℕ) := q13_48 ++ r13_49

/-- Length lists of blocks `47` onwards. -/
def r13_47 : List (List ℕ) := q13_47 ++ r13_48

/-- Length lists of blocks `46` onwards. -/
def r13_46 : List (List ℕ) := q13_46 ++ r13_47

/-- Length lists of blocks `45` onwards. -/
def r13_45 : List (List ℕ) := q13_45 ++ r13_46

/-- Length lists of blocks `44` onwards. -/
def r13_44 : List (List ℕ) := q13_44 ++ r13_45

/-- Length lists of blocks `43` onwards. -/
def r13_43 : List (List ℕ) := q13_43 ++ r13_44

/-- Length lists of blocks `42` onwards. -/
def r13_42 : List (List ℕ) := q13_42 ++ r13_43

/-- Length lists of blocks `41` onwards. -/
def r13_41 : List (List ℕ) := q13_41 ++ r13_42

/-- Length lists of blocks `40` onwards. -/
def r13_40 : List (List ℕ) := q13_40 ++ r13_41

/-- Length lists of blocks `39` onwards. -/
def r13_39 : List (List ℕ) := q13_39 ++ r13_40

/-- Length lists of blocks `38` onwards. -/
def r13_38 : List (List ℕ) := q13_38 ++ r13_39

/-- Length lists of blocks `37` onwards. -/
def r13_37 : List (List ℕ) := q13_37 ++ r13_38

/-- Length lists of blocks `36` onwards. -/
def r13_36 : List (List ℕ) := q13_36 ++ r13_37

/-- Length lists of blocks `35` onwards. -/
def r13_35 : List (List ℕ) := q13_35 ++ r13_36

/-- Length lists of blocks `34` onwards. -/
def r13_34 : List (List ℕ) := q13_34 ++ r13_35

/-- Length lists of blocks `33` onwards. -/
def r13_33 : List (List ℕ) := q13_33 ++ r13_34

/-- Length lists of blocks `32` onwards. -/
def r13_32 : List (List ℕ) := q13_32 ++ r13_33

/-- Length lists of blocks `31` onwards. -/
def r13_31 : List (List ℕ) := q13_31 ++ r13_32

/-- Length lists of blocks `30` onwards. -/
def r13_30 : List (List ℕ) := q13_30 ++ r13_31

/-- Length lists of blocks `29` onwards. -/
def r13_29 : List (List ℕ) := q13_29 ++ r13_30

/-- Length lists of blocks `28` onwards. -/
def r13_28 : List (List ℕ) := q13_28 ++ r13_29

/-- Length lists of blocks `27` onwards. -/
def r13_27 : List (List ℕ) := q13_27 ++ r13_28

/-- Length lists of blocks `26` onwards. -/
def r13_26 : List (List ℕ) := q13_26 ++ r13_27

/-- Length lists of blocks `25` onwards. -/
def r13_25 : List (List ℕ) := q13_25 ++ r13_26

/-- Length lists of blocks `24` onwards. -/
def r13_24 : List (List ℕ) := q13_24 ++ r13_25

/-- Length lists of blocks `23` onwards. -/
def r13_23 : List (List ℕ) := q13_23 ++ r13_24

/-- Length lists of blocks `22` onwards. -/
def r13_22 : List (List ℕ) := q13_22 ++ r13_23

/-- Length lists of blocks `21` onwards. -/
def r13_21 : List (List ℕ) := q13_21 ++ r13_22

/-- Length lists of blocks `20` onwards. -/
def r13_20 : List (List ℕ) := q13_20 ++ r13_21

/-- Length lists of blocks `19` onwards. -/
def r13_19 : List (List ℕ) := q13_19 ++ r13_20

/-- Length lists of blocks `18` onwards. -/
def r13_18 : List (List ℕ) := q13_18 ++ r13_19

/-- Length lists of blocks `17` onwards. -/
def r13_17 : List (List ℕ) := q13_17 ++ r13_18

/-- Length lists of blocks `16` onwards. -/
def r13_16 : List (List ℕ) := q13_16 ++ r13_17

/-- Length lists of blocks `15` onwards. -/
def r13_15 : List (List ℕ) := q13_15 ++ r13_16

/-- Length lists of blocks `14` onwards. -/
def r13_14 : List (List ℕ) := q13_14 ++ r13_15

/-- Length lists of blocks `13` onwards. -/
def r13_13 : List (List ℕ) := q13_13 ++ r13_14

/-- Length lists of blocks `12` onwards. -/
def r13_12 : List (List ℕ) := q13_12 ++ r13_13

/-- Length lists of blocks `11` onwards. -/
def r13_11 : List (List ℕ) := q13_11 ++ r13_12

/-- Length lists of blocks `10` onwards. -/
def r13_10 : List (List ℕ) := q13_10 ++ r13_11

/-- Length lists of blocks `9` onwards. -/
def r13_9 : List (List ℕ) := q13_9 ++ r13_10

/-- Length lists of blocks `8` onwards. -/
def r13_8 : List (List ℕ) := q13_8 ++ r13_9

/-- Length lists of blocks `7` onwards. -/
def r13_7 : List (List ℕ) := q13_7 ++ r13_8

/-- Length lists of blocks `6` onwards. -/
def r13_6 : List (List ℕ) := q13_6 ++ r13_7

/-- Length lists of blocks `5` onwards. -/
def r13_5 : List (List ℕ) := q13_5 ++ r13_6

/-- Length lists of blocks `4` onwards. -/
def r13_4 : List (List ℕ) := q13_4 ++ r13_5

/-- Length lists of blocks `3` onwards. -/
def r13_3 : List (List ℕ) := q13_3 ++ r13_4

/-- Length lists of blocks `2` onwards. -/
def r13_2 : List (List ℕ) := q13_2 ++ r13_3

/-- Length lists of blocks `1` onwards. -/
def r13_1 : List (List ℕ) := q13_1 ++ r13_2

/-- Length lists of blocks `0` onwards. -/
def r13_0 : List (List ℕ) := q13_0 ++ r13_1

/-- All `52273` length lists, block by block. -/
def q13 : List (List ℕ) := r13_0

theorem up13_0 (x : List ℕ) (hx : x ∈ r13_0) : x ∈ q13 := hx
theorem up13_1 (x : List ℕ) (hx : x ∈ r13_1) : x ∈ q13 :=
  up13_0 x (List.mem_append_right _ hx)
theorem up13_2 (x : List ℕ) (hx : x ∈ r13_2) : x ∈ q13 :=
  up13_1 x (List.mem_append_right _ hx)
theorem up13_3 (x : List ℕ) (hx : x ∈ r13_3) : x ∈ q13 :=
  up13_2 x (List.mem_append_right _ hx)
theorem up13_4 (x : List ℕ) (hx : x ∈ r13_4) : x ∈ q13 :=
  up13_3 x (List.mem_append_right _ hx)
theorem up13_5 (x : List ℕ) (hx : x ∈ r13_5) : x ∈ q13 :=
  up13_4 x (List.mem_append_right _ hx)
theorem up13_6 (x : List ℕ) (hx : x ∈ r13_6) : x ∈ q13 :=
  up13_5 x (List.mem_append_right _ hx)
theorem up13_7 (x : List ℕ) (hx : x ∈ r13_7) : x ∈ q13 :=
  up13_6 x (List.mem_append_right _ hx)
theorem up13_8 (x : List ℕ) (hx : x ∈ r13_8) : x ∈ q13 :=
  up13_7 x (List.mem_append_right _ hx)
theorem up13_9 (x : List ℕ) (hx : x ∈ r13_9) : x ∈ q13 :=
  up13_8 x (List.mem_append_right _ hx)
theorem up13_10 (x : List ℕ) (hx : x ∈ r13_10) : x ∈ q13 :=
  up13_9 x (List.mem_append_right _ hx)
theorem up13_11 (x : List ℕ) (hx : x ∈ r13_11) : x ∈ q13 :=
  up13_10 x (List.mem_append_right _ hx)
theorem up13_12 (x : List ℕ) (hx : x ∈ r13_12) : x ∈ q13 :=
  up13_11 x (List.mem_append_right _ hx)
theorem up13_13 (x : List ℕ) (hx : x ∈ r13_13) : x ∈ q13 :=
  up13_12 x (List.mem_append_right _ hx)
theorem up13_14 (x : List ℕ) (hx : x ∈ r13_14) : x ∈ q13 :=
  up13_13 x (List.mem_append_right _ hx)
theorem up13_15 (x : List ℕ) (hx : x ∈ r13_15) : x ∈ q13 :=
  up13_14 x (List.mem_append_right _ hx)
theorem up13_16 (x : List ℕ) (hx : x ∈ r13_16) : x ∈ q13 :=
  up13_15 x (List.mem_append_right _ hx)
theorem up13_17 (x : List ℕ) (hx : x ∈ r13_17) : x ∈ q13 :=
  up13_16 x (List.mem_append_right _ hx)
theorem up13_18 (x : List ℕ) (hx : x ∈ r13_18) : x ∈ q13 :=
  up13_17 x (List.mem_append_right _ hx)
theorem up13_19 (x : List ℕ) (hx : x ∈ r13_19) : x ∈ q13 :=
  up13_18 x (List.mem_append_right _ hx)
theorem up13_20 (x : List ℕ) (hx : x ∈ r13_20) : x ∈ q13 :=
  up13_19 x (List.mem_append_right _ hx)
theorem up13_21 (x : List ℕ) (hx : x ∈ r13_21) : x ∈ q13 :=
  up13_20 x (List.mem_append_right _ hx)
theorem up13_22 (x : List ℕ) (hx : x ∈ r13_22) : x ∈ q13 :=
  up13_21 x (List.mem_append_right _ hx)
theorem up13_23 (x : List ℕ) (hx : x ∈ r13_23) : x ∈ q13 :=
  up13_22 x (List.mem_append_right _ hx)
theorem up13_24 (x : List ℕ) (hx : x ∈ r13_24) : x ∈ q13 :=
  up13_23 x (List.mem_append_right _ hx)
theorem up13_25 (x : List ℕ) (hx : x ∈ r13_25) : x ∈ q13 :=
  up13_24 x (List.mem_append_right _ hx)
theorem up13_26 (x : List ℕ) (hx : x ∈ r13_26) : x ∈ q13 :=
  up13_25 x (List.mem_append_right _ hx)
theorem up13_27 (x : List ℕ) (hx : x ∈ r13_27) : x ∈ q13 :=
  up13_26 x (List.mem_append_right _ hx)
theorem up13_28 (x : List ℕ) (hx : x ∈ r13_28) : x ∈ q13 :=
  up13_27 x (List.mem_append_right _ hx)
theorem up13_29 (x : List ℕ) (hx : x ∈ r13_29) : x ∈ q13 :=
  up13_28 x (List.mem_append_right _ hx)
theorem up13_30 (x : List ℕ) (hx : x ∈ r13_30) : x ∈ q13 :=
  up13_29 x (List.mem_append_right _ hx)
theorem up13_31 (x : List ℕ) (hx : x ∈ r13_31) : x ∈ q13 :=
  up13_30 x (List.mem_append_right _ hx)
theorem up13_32 (x : List ℕ) (hx : x ∈ r13_32) : x ∈ q13 :=
  up13_31 x (List.mem_append_right _ hx)
theorem up13_33 (x : List ℕ) (hx : x ∈ r13_33) : x ∈ q13 :=
  up13_32 x (List.mem_append_right _ hx)
theorem up13_34 (x : List ℕ) (hx : x ∈ r13_34) : x ∈ q13 :=
  up13_33 x (List.mem_append_right _ hx)
theorem up13_35 (x : List ℕ) (hx : x ∈ r13_35) : x ∈ q13 :=
  up13_34 x (List.mem_append_right _ hx)
theorem up13_36 (x : List ℕ) (hx : x ∈ r13_36) : x ∈ q13 :=
  up13_35 x (List.mem_append_right _ hx)
theorem up13_37 (x : List ℕ) (hx : x ∈ r13_37) : x ∈ q13 :=
  up13_36 x (List.mem_append_right _ hx)
theorem up13_38 (x : List ℕ) (hx : x ∈ r13_38) : x ∈ q13 :=
  up13_37 x (List.mem_append_right _ hx)
theorem up13_39 (x : List ℕ) (hx : x ∈ r13_39) : x ∈ q13 :=
  up13_38 x (List.mem_append_right _ hx)
theorem up13_40 (x : List ℕ) (hx : x ∈ r13_40) : x ∈ q13 :=
  up13_39 x (List.mem_append_right _ hx)
theorem up13_41 (x : List ℕ) (hx : x ∈ r13_41) : x ∈ q13 :=
  up13_40 x (List.mem_append_right _ hx)
theorem up13_42 (x : List ℕ) (hx : x ∈ r13_42) : x ∈ q13 :=
  up13_41 x (List.mem_append_right _ hx)
theorem up13_43 (x : List ℕ) (hx : x ∈ r13_43) : x ∈ q13 :=
  up13_42 x (List.mem_append_right _ hx)
theorem up13_44 (x : List ℕ) (hx : x ∈ r13_44) : x ∈ q13 :=
  up13_43 x (List.mem_append_right _ hx)
theorem up13_45 (x : List ℕ) (hx : x ∈ r13_45) : x ∈ q13 :=
  up13_44 x (List.mem_append_right _ hx)
theorem up13_46 (x : List ℕ) (hx : x ∈ r13_46) : x ∈ q13 :=
  up13_45 x (List.mem_append_right _ hx)
theorem up13_47 (x : List ℕ) (hx : x ∈ r13_47) : x ∈ q13 :=
  up13_46 x (List.mem_append_right _ hx)
theorem up13_48 (x : List ℕ) (hx : x ∈ r13_48) : x ∈ q13 :=
  up13_47 x (List.mem_append_right _ hx)
theorem up13_49 (x : List ℕ) (hx : x ∈ r13_49) : x ∈ q13 :=
  up13_48 x (List.mem_append_right _ hx)
theorem up13_50 (x : List ℕ) (hx : x ∈ r13_50) : x ∈ q13 :=
  up13_49 x (List.mem_append_right _ hx)
theorem up13_51 (x : List ℕ) (hx : x ∈ r13_51) : x ∈ q13 :=
  up13_50 x (List.mem_append_right _ hx)
theorem up13_52 (x : List ℕ) (hx : x ∈ r13_52) : x ∈ q13 :=
  up13_51 x (List.mem_append_right _ hx)
theorem up13_53 (x : List ℕ) (hx : x ∈ r13_53) : x ∈ q13 :=
  up13_52 x (List.mem_append_right _ hx)
theorem up13_54 (x : List ℕ) (hx : x ∈ r13_54) : x ∈ q13 :=
  up13_53 x (List.mem_append_right _ hx)
theorem up13_55 (x : List ℕ) (hx : x ∈ r13_55) : x ∈ q13 :=
  up13_54 x (List.mem_append_right _ hx)
theorem up13_56 (x : List ℕ) (hx : x ∈ r13_56) : x ∈ q13 :=
  up13_55 x (List.mem_append_right _ hx)
theorem up13_57 (x : List ℕ) (hx : x ∈ r13_57) : x ∈ q13 :=
  up13_56 x (List.mem_append_right _ hx)
theorem up13_58 (x : List ℕ) (hx : x ∈ r13_58) : x ∈ q13 :=
  up13_57 x (List.mem_append_right _ hx)
theorem up13_59 (x : List ℕ) (hx : x ∈ r13_59) : x ∈ q13 :=
  up13_58 x (List.mem_append_right _ hx)
theorem up13_60 (x : List ℕ) (hx : x ∈ r13_60) : x ∈ q13 :=
  up13_59 x (List.mem_append_right _ hx)
theorem up13_61 (x : List ℕ) (hx : x ∈ r13_61) : x ∈ q13 :=
  up13_60 x (List.mem_append_right _ hx)
theorem up13_62 (x : List ℕ) (hx : x ∈ r13_62) : x ∈ q13 :=
  up13_61 x (List.mem_append_right _ hx)
theorem up13_63 (x : List ℕ) (hx : x ∈ r13_63) : x ∈ q13 :=
  up13_62 x (List.mem_append_right _ hx)
theorem up13_64 (x : List ℕ) (hx : x ∈ r13_64) : x ∈ q13 :=
  up13_63 x (List.mem_append_right _ hx)
theorem up13_65 (x : List ℕ) (hx : x ∈ r13_65) : x ∈ q13 :=
  up13_64 x (List.mem_append_right _ hx)
theorem up13_66 (x : List ℕ) (hx : x ∈ r13_66) : x ∈ q13 :=
  up13_65 x (List.mem_append_right _ hx)
theorem up13_67 (x : List ℕ) (hx : x ∈ r13_67) : x ∈ q13 :=
  up13_66 x (List.mem_append_right _ hx)
theorem up13_68 (x : List ℕ) (hx : x ∈ r13_68) : x ∈ q13 :=
  up13_67 x (List.mem_append_right _ hx)
theorem up13_69 (x : List ℕ) (hx : x ∈ r13_69) : x ∈ q13 :=
  up13_68 x (List.mem_append_right _ hx)
theorem up13_70 (x : List ℕ) (hx : x ∈ r13_70) : x ∈ q13 :=
  up13_69 x (List.mem_append_right _ hx)
theorem up13_71 (x : List ℕ) (hx : x ∈ r13_71) : x ∈ q13 :=
  up13_70 x (List.mem_append_right _ hx)
theorem up13_72 (x : List ℕ) (hx : x ∈ r13_72) : x ∈ q13 :=
  up13_71 x (List.mem_append_right _ hx)
theorem up13_73 (x : List ℕ) (hx : x ∈ r13_73) : x ∈ q13 :=
  up13_72 x (List.mem_append_right _ hx)
theorem up13_74 (x : List ℕ) (hx : x ∈ r13_74) : x ∈ q13 :=
  up13_73 x (List.mem_append_right _ hx)
theorem up13_75 (x : List ℕ) (hx : x ∈ r13_75) : x ∈ q13 :=
  up13_74 x (List.mem_append_right _ hx)
theorem up13_76 (x : List ℕ) (hx : x ∈ r13_76) : x ∈ q13 :=
  up13_75 x (List.mem_append_right _ hx)
theorem up13_77 (x : List ℕ) (hx : x ∈ r13_77) : x ∈ q13 :=
  up13_76 x (List.mem_append_right _ hx)
theorem up13_78 (x : List ℕ) (hx : x ∈ r13_78) : x ∈ q13 :=
  up13_77 x (List.mem_append_right _ hx)
theorem up13_79 (x : List ℕ) (hx : x ∈ r13_79) : x ∈ q13 :=
  up13_78 x (List.mem_append_right _ hx)
theorem up13_80 (x : List ℕ) (hx : x ∈ r13_80) : x ∈ q13 :=
  up13_79 x (List.mem_append_right _ hx)
theorem up13_81 (x : List ℕ) (hx : x ∈ r13_81) : x ∈ q13 :=
  up13_80 x (List.mem_append_right _ hx)
theorem up13_82 (x : List ℕ) (hx : x ∈ r13_82) : x ∈ q13 :=
  up13_81 x (List.mem_append_right _ hx)
theorem up13_83 (x : List ℕ) (hx : x ∈ r13_83) : x ∈ q13 :=
  up13_82 x (List.mem_append_right _ hx)
theorem up13_84 (x : List ℕ) (hx : x ∈ r13_84) : x ∈ q13 :=
  up13_83 x (List.mem_append_right _ hx)
theorem up13_85 (x : List ℕ) (hx : x ∈ r13_85) : x ∈ q13 :=
  up13_84 x (List.mem_append_right _ hx)
theorem up13_86 (x : List ℕ) (hx : x ∈ r13_86) : x ∈ q13 :=
  up13_85 x (List.mem_append_right _ hx)
theorem up13_87 (x : List ℕ) (hx : x ∈ r13_87) : x ∈ q13 :=
  up13_86 x (List.mem_append_right _ hx)
theorem up13_88 (x : List ℕ) (hx : x ∈ r13_88) : x ∈ q13 :=
  up13_87 x (List.mem_append_right _ hx)
theorem up13_89 (x : List ℕ) (hx : x ∈ r13_89) : x ∈ q13 :=
  up13_88 x (List.mem_append_right _ hx)
theorem up13_90 (x : List ℕ) (hx : x ∈ r13_90) : x ∈ q13 :=
  up13_89 x (List.mem_append_right _ hx)
theorem up13_91 (x : List ℕ) (hx : x ∈ r13_91) : x ∈ q13 :=
  up13_90 x (List.mem_append_right _ hx)
theorem up13_92 (x : List ℕ) (hx : x ∈ r13_92) : x ∈ q13 :=
  up13_91 x (List.mem_append_right _ hx)
theorem up13_93 (x : List ℕ) (hx : x ∈ r13_93) : x ∈ q13 :=
  up13_92 x (List.mem_append_right _ hx)
theorem up13_94 (x : List ℕ) (hx : x ∈ r13_94) : x ∈ q13 :=
  up13_93 x (List.mem_append_right _ hx)
theorem up13_95 (x : List ℕ) (hx : x ∈ r13_95) : x ∈ q13 :=
  up13_94 x (List.mem_append_right _ hx)
theorem up13_96 (x : List ℕ) (hx : x ∈ r13_96) : x ∈ q13 :=
  up13_95 x (List.mem_append_right _ hx)
theorem up13_97 (x : List ℕ) (hx : x ∈ r13_97) : x ∈ q13 :=
  up13_96 x (List.mem_append_right _ hx)
theorem up13_98 (x : List ℕ) (hx : x ∈ r13_98) : x ∈ q13 :=
  up13_97 x (List.mem_append_right _ hx)
theorem up13_99 (x : List ℕ) (hx : x ∈ r13_99) : x ∈ q13 :=
  up13_98 x (List.mem_append_right _ hx)
theorem up13_100 (x : List ℕ) (hx : x ∈ r13_100) : x ∈ q13 :=
  up13_99 x (List.mem_append_right _ hx)
theorem up13_101 (x : List ℕ) (hx : x ∈ r13_101) : x ∈ q13 :=
  up13_100 x (List.mem_append_right _ hx)
theorem up13_102 (x : List ℕ) (hx : x ∈ r13_102) : x ∈ q13 :=
  up13_101 x (List.mem_append_right _ hx)
theorem up13_103 (x : List ℕ) (hx : x ∈ r13_103) : x ∈ q13 :=
  up13_102 x (List.mem_append_right _ hx)
theorem up13_104 (x : List ℕ) (hx : x ∈ r13_104) : x ∈ q13 :=
  up13_103 x (List.mem_append_right _ hx)
theorem up13_105 (x : List ℕ) (hx : x ∈ r13_105) : x ∈ q13 :=
  up13_104 x (List.mem_append_right _ hx)
theorem up13_106 (x : List ℕ) (hx : x ∈ r13_106) : x ∈ q13 :=
  up13_105 x (List.mem_append_right _ hx)
theorem up13_107 (x : List ℕ) (hx : x ∈ r13_107) : x ∈ q13 :=
  up13_106 x (List.mem_append_right _ hx)
theorem up13_108 (x : List ℕ) (hx : x ∈ r13_108) : x ∈ q13 :=
  up13_107 x (List.mem_append_right _ hx)
theorem up13_109 (x : List ℕ) (hx : x ∈ r13_109) : x ∈ q13 :=
  up13_108 x (List.mem_append_right _ hx)
theorem up13_110 (x : List ℕ) (hx : x ∈ r13_110) : x ∈ q13 :=
  up13_109 x (List.mem_append_right _ hx)
theorem up13_111 (x : List ℕ) (hx : x ∈ r13_111) : x ∈ q13 :=
  up13_110 x (List.mem_append_right _ hx)
theorem up13_112 (x : List ℕ) (hx : x ∈ r13_112) : x ∈ q13 :=
  up13_111 x (List.mem_append_right _ hx)
theorem up13_113 (x : List ℕ) (hx : x ∈ r13_113) : x ∈ q13 :=
  up13_112 x (List.mem_append_right _ hx)
theorem up13_114 (x : List ℕ) (hx : x ∈ r13_114) : x ∈ q13 :=
  up13_113 x (List.mem_append_right _ hx)
theorem up13_115 (x : List ℕ) (hx : x ∈ r13_115) : x ∈ q13 :=
  up13_114 x (List.mem_append_right _ hx)
theorem up13_116 (x : List ℕ) (hx : x ∈ r13_116) : x ∈ q13 :=
  up13_115 x (List.mem_append_right _ hx)
theorem up13_117 (x : List ℕ) (hx : x ∈ r13_117) : x ∈ q13 :=
  up13_116 x (List.mem_append_right _ hx)
theorem up13_118 (x : List ℕ) (hx : x ∈ r13_118) : x ∈ q13 :=
  up13_117 x (List.mem_append_right _ hx)
theorem up13_119 (x : List ℕ) (hx : x ∈ r13_119) : x ∈ q13 :=
  up13_118 x (List.mem_append_right _ hx)
theorem up13_120 (x : List ℕ) (hx : x ∈ r13_120) : x ∈ q13 :=
  up13_119 x (List.mem_append_right _ hx)
theorem up13_121 (x : List ℕ) (hx : x ∈ r13_121) : x ∈ q13 :=
  up13_120 x (List.mem_append_right _ hx)
theorem up13_122 (x : List ℕ) (hx : x ∈ r13_122) : x ∈ q13 :=
  up13_121 x (List.mem_append_right _ hx)
theorem up13_123 (x : List ℕ) (hx : x ∈ r13_123) : x ∈ q13 :=
  up13_122 x (List.mem_append_right _ hx)
theorem up13_124 (x : List ℕ) (hx : x ∈ r13_124) : x ∈ q13 :=
  up13_123 x (List.mem_append_right _ hx)
theorem up13_125 (x : List ℕ) (hx : x ∈ r13_125) : x ∈ q13 :=
  up13_124 x (List.mem_append_right _ hx)
theorem up13_126 (x : List ℕ) (hx : x ∈ r13_126) : x ∈ q13 :=
  up13_125 x (List.mem_append_right _ hx)
theorem up13_127 (x : List ℕ) (hx : x ∈ r13_127) : x ∈ q13 :=
  up13_126 x (List.mem_append_right _ hx)
theorem up13_128 (x : List ℕ) (hx : x ∈ r13_128) : x ∈ q13 :=
  up13_127 x (List.mem_append_right _ hx)
theorem up13_129 (x : List ℕ) (hx : x ∈ r13_129) : x ∈ q13 :=
  up13_128 x (List.mem_append_right _ hx)
theorem up13_130 (x : List ℕ) (hx : x ∈ r13_130) : x ∈ q13 :=
  up13_129 x (List.mem_append_right _ hx)
theorem sub13_0 (x : List ℕ) (hx : x ∈ q13_0) : x ∈ q13 :=
  up13_0 x (List.mem_append_left _ hx)
theorem sub13_1 (x : List ℕ) (hx : x ∈ q13_1) : x ∈ q13 :=
  up13_1 x (List.mem_append_left _ hx)
theorem sub13_2 (x : List ℕ) (hx : x ∈ q13_2) : x ∈ q13 :=
  up13_2 x (List.mem_append_left _ hx)
theorem sub13_3 (x : List ℕ) (hx : x ∈ q13_3) : x ∈ q13 :=
  up13_3 x (List.mem_append_left _ hx)
theorem sub13_4 (x : List ℕ) (hx : x ∈ q13_4) : x ∈ q13 :=
  up13_4 x (List.mem_append_left _ hx)
theorem sub13_5 (x : List ℕ) (hx : x ∈ q13_5) : x ∈ q13 :=
  up13_5 x (List.mem_append_left _ hx)
theorem sub13_6 (x : List ℕ) (hx : x ∈ q13_6) : x ∈ q13 :=
  up13_6 x (List.mem_append_left _ hx)
theorem sub13_7 (x : List ℕ) (hx : x ∈ q13_7) : x ∈ q13 :=
  up13_7 x (List.mem_append_left _ hx)
theorem sub13_8 (x : List ℕ) (hx : x ∈ q13_8) : x ∈ q13 :=
  up13_8 x (List.mem_append_left _ hx)
theorem sub13_9 (x : List ℕ) (hx : x ∈ q13_9) : x ∈ q13 :=
  up13_9 x (List.mem_append_left _ hx)
theorem sub13_10 (x : List ℕ) (hx : x ∈ q13_10) : x ∈ q13 :=
  up13_10 x (List.mem_append_left _ hx)
theorem sub13_11 (x : List ℕ) (hx : x ∈ q13_11) : x ∈ q13 :=
  up13_11 x (List.mem_append_left _ hx)
theorem sub13_12 (x : List ℕ) (hx : x ∈ q13_12) : x ∈ q13 :=
  up13_12 x (List.mem_append_left _ hx)
theorem sub13_13 (x : List ℕ) (hx : x ∈ q13_13) : x ∈ q13 :=
  up13_13 x (List.mem_append_left _ hx)
theorem sub13_14 (x : List ℕ) (hx : x ∈ q13_14) : x ∈ q13 :=
  up13_14 x (List.mem_append_left _ hx)
theorem sub13_15 (x : List ℕ) (hx : x ∈ q13_15) : x ∈ q13 :=
  up13_15 x (List.mem_append_left _ hx)
theorem sub13_16 (x : List ℕ) (hx : x ∈ q13_16) : x ∈ q13 :=
  up13_16 x (List.mem_append_left _ hx)
theorem sub13_17 (x : List ℕ) (hx : x ∈ q13_17) : x ∈ q13 :=
  up13_17 x (List.mem_append_left _ hx)
theorem sub13_18 (x : List ℕ) (hx : x ∈ q13_18) : x ∈ q13 :=
  up13_18 x (List.mem_append_left _ hx)
theorem sub13_19 (x : List ℕ) (hx : x ∈ q13_19) : x ∈ q13 :=
  up13_19 x (List.mem_append_left _ hx)
theorem sub13_20 (x : List ℕ) (hx : x ∈ q13_20) : x ∈ q13 :=
  up13_20 x (List.mem_append_left _ hx)
theorem sub13_21 (x : List ℕ) (hx : x ∈ q13_21) : x ∈ q13 :=
  up13_21 x (List.mem_append_left _ hx)
theorem sub13_22 (x : List ℕ) (hx : x ∈ q13_22) : x ∈ q13 :=
  up13_22 x (List.mem_append_left _ hx)
theorem sub13_23 (x : List ℕ) (hx : x ∈ q13_23) : x ∈ q13 :=
  up13_23 x (List.mem_append_left _ hx)
theorem sub13_24 (x : List ℕ) (hx : x ∈ q13_24) : x ∈ q13 :=
  up13_24 x (List.mem_append_left _ hx)
theorem sub13_25 (x : List ℕ) (hx : x ∈ q13_25) : x ∈ q13 :=
  up13_25 x (List.mem_append_left _ hx)
theorem sub13_26 (x : List ℕ) (hx : x ∈ q13_26) : x ∈ q13 :=
  up13_26 x (List.mem_append_left _ hx)
theorem sub13_27 (x : List ℕ) (hx : x ∈ q13_27) : x ∈ q13 :=
  up13_27 x (List.mem_append_left _ hx)
theorem sub13_28 (x : List ℕ) (hx : x ∈ q13_28) : x ∈ q13 :=
  up13_28 x (List.mem_append_left _ hx)
theorem sub13_29 (x : List ℕ) (hx : x ∈ q13_29) : x ∈ q13 :=
  up13_29 x (List.mem_append_left _ hx)
theorem sub13_30 (x : List ℕ) (hx : x ∈ q13_30) : x ∈ q13 :=
  up13_30 x (List.mem_append_left _ hx)
theorem sub13_31 (x : List ℕ) (hx : x ∈ q13_31) : x ∈ q13 :=
  up13_31 x (List.mem_append_left _ hx)
theorem sub13_32 (x : List ℕ) (hx : x ∈ q13_32) : x ∈ q13 :=
  up13_32 x (List.mem_append_left _ hx)
theorem sub13_33 (x : List ℕ) (hx : x ∈ q13_33) : x ∈ q13 :=
  up13_33 x (List.mem_append_left _ hx)
theorem sub13_34 (x : List ℕ) (hx : x ∈ q13_34) : x ∈ q13 :=
  up13_34 x (List.mem_append_left _ hx)
theorem sub13_35 (x : List ℕ) (hx : x ∈ q13_35) : x ∈ q13 :=
  up13_35 x (List.mem_append_left _ hx)
theorem sub13_36 (x : List ℕ) (hx : x ∈ q13_36) : x ∈ q13 :=
  up13_36 x (List.mem_append_left _ hx)
theorem sub13_37 (x : List ℕ) (hx : x ∈ q13_37) : x ∈ q13 :=
  up13_37 x (List.mem_append_left _ hx)
theorem sub13_38 (x : List ℕ) (hx : x ∈ q13_38) : x ∈ q13 :=
  up13_38 x (List.mem_append_left _ hx)
theorem sub13_39 (x : List ℕ) (hx : x ∈ q13_39) : x ∈ q13 :=
  up13_39 x (List.mem_append_left _ hx)
theorem sub13_40 (x : List ℕ) (hx : x ∈ q13_40) : x ∈ q13 :=
  up13_40 x (List.mem_append_left _ hx)
theorem sub13_41 (x : List ℕ) (hx : x ∈ q13_41) : x ∈ q13 :=
  up13_41 x (List.mem_append_left _ hx)
theorem sub13_42 (x : List ℕ) (hx : x ∈ q13_42) : x ∈ q13 :=
  up13_42 x (List.mem_append_left _ hx)
theorem sub13_43 (x : List ℕ) (hx : x ∈ q13_43) : x ∈ q13 :=
  up13_43 x (List.mem_append_left _ hx)
theorem sub13_44 (x : List ℕ) (hx : x ∈ q13_44) : x ∈ q13 :=
  up13_44 x (List.mem_append_left _ hx)
theorem sub13_45 (x : List ℕ) (hx : x ∈ q13_45) : x ∈ q13 :=
  up13_45 x (List.mem_append_left _ hx)
theorem sub13_46 (x : List ℕ) (hx : x ∈ q13_46) : x ∈ q13 :=
  up13_46 x (List.mem_append_left _ hx)
theorem sub13_47 (x : List ℕ) (hx : x ∈ q13_47) : x ∈ q13 :=
  up13_47 x (List.mem_append_left _ hx)
theorem sub13_48 (x : List ℕ) (hx : x ∈ q13_48) : x ∈ q13 :=
  up13_48 x (List.mem_append_left _ hx)
theorem sub13_49 (x : List ℕ) (hx : x ∈ q13_49) : x ∈ q13 :=
  up13_49 x (List.mem_append_left _ hx)
theorem sub13_50 (x : List ℕ) (hx : x ∈ q13_50) : x ∈ q13 :=
  up13_50 x (List.mem_append_left _ hx)
theorem sub13_51 (x : List ℕ) (hx : x ∈ q13_51) : x ∈ q13 :=
  up13_51 x (List.mem_append_left _ hx)
theorem sub13_52 (x : List ℕ) (hx : x ∈ q13_52) : x ∈ q13 :=
  up13_52 x (List.mem_append_left _ hx)
theorem sub13_53 (x : List ℕ) (hx : x ∈ q13_53) : x ∈ q13 :=
  up13_53 x (List.mem_append_left _ hx)
theorem sub13_54 (x : List ℕ) (hx : x ∈ q13_54) : x ∈ q13 :=
  up13_54 x (List.mem_append_left _ hx)
theorem sub13_55 (x : List ℕ) (hx : x ∈ q13_55) : x ∈ q13 :=
  up13_55 x (List.mem_append_left _ hx)
theorem sub13_56 (x : List ℕ) (hx : x ∈ q13_56) : x ∈ q13 :=
  up13_56 x (List.mem_append_left _ hx)
theorem sub13_57 (x : List ℕ) (hx : x ∈ q13_57) : x ∈ q13 :=
  up13_57 x (List.mem_append_left _ hx)
theorem sub13_58 (x : List ℕ) (hx : x ∈ q13_58) : x ∈ q13 :=
  up13_58 x (List.mem_append_left _ hx)
theorem sub13_59 (x : List ℕ) (hx : x ∈ q13_59) : x ∈ q13 :=
  up13_59 x (List.mem_append_left _ hx)
theorem sub13_60 (x : List ℕ) (hx : x ∈ q13_60) : x ∈ q13 :=
  up13_60 x (List.mem_append_left _ hx)
theorem sub13_61 (x : List ℕ) (hx : x ∈ q13_61) : x ∈ q13 :=
  up13_61 x (List.mem_append_left _ hx)
theorem sub13_62 (x : List ℕ) (hx : x ∈ q13_62) : x ∈ q13 :=
  up13_62 x (List.mem_append_left _ hx)
theorem sub13_63 (x : List ℕ) (hx : x ∈ q13_63) : x ∈ q13 :=
  up13_63 x (List.mem_append_left _ hx)
theorem sub13_64 (x : List ℕ) (hx : x ∈ q13_64) : x ∈ q13 :=
  up13_64 x (List.mem_append_left _ hx)
theorem sub13_65 (x : List ℕ) (hx : x ∈ q13_65) : x ∈ q13 :=
  up13_65 x (List.mem_append_left _ hx)
theorem sub13_66 (x : List ℕ) (hx : x ∈ q13_66) : x ∈ q13 :=
  up13_66 x (List.mem_append_left _ hx)
theorem sub13_67 (x : List ℕ) (hx : x ∈ q13_67) : x ∈ q13 :=
  up13_67 x (List.mem_append_left _ hx)
theorem sub13_68 (x : List ℕ) (hx : x ∈ q13_68) : x ∈ q13 :=
  up13_68 x (List.mem_append_left _ hx)
theorem sub13_69 (x : List ℕ) (hx : x ∈ q13_69) : x ∈ q13 :=
  up13_69 x (List.mem_append_left _ hx)
theorem sub13_70 (x : List ℕ) (hx : x ∈ q13_70) : x ∈ q13 :=
  up13_70 x (List.mem_append_left _ hx)
theorem sub13_71 (x : List ℕ) (hx : x ∈ q13_71) : x ∈ q13 :=
  up13_71 x (List.mem_append_left _ hx)
theorem sub13_72 (x : List ℕ) (hx : x ∈ q13_72) : x ∈ q13 :=
  up13_72 x (List.mem_append_left _ hx)
theorem sub13_73 (x : List ℕ) (hx : x ∈ q13_73) : x ∈ q13 :=
  up13_73 x (List.mem_append_left _ hx)
theorem sub13_74 (x : List ℕ) (hx : x ∈ q13_74) : x ∈ q13 :=
  up13_74 x (List.mem_append_left _ hx)
theorem sub13_75 (x : List ℕ) (hx : x ∈ q13_75) : x ∈ q13 :=
  up13_75 x (List.mem_append_left _ hx)
theorem sub13_76 (x : List ℕ) (hx : x ∈ q13_76) : x ∈ q13 :=
  up13_76 x (List.mem_append_left _ hx)
theorem sub13_77 (x : List ℕ) (hx : x ∈ q13_77) : x ∈ q13 :=
  up13_77 x (List.mem_append_left _ hx)
theorem sub13_78 (x : List ℕ) (hx : x ∈ q13_78) : x ∈ q13 :=
  up13_78 x (List.mem_append_left _ hx)
theorem sub13_79 (x : List ℕ) (hx : x ∈ q13_79) : x ∈ q13 :=
  up13_79 x (List.mem_append_left _ hx)
theorem sub13_80 (x : List ℕ) (hx : x ∈ q13_80) : x ∈ q13 :=
  up13_80 x (List.mem_append_left _ hx)
theorem sub13_81 (x : List ℕ) (hx : x ∈ q13_81) : x ∈ q13 :=
  up13_81 x (List.mem_append_left _ hx)
theorem sub13_82 (x : List ℕ) (hx : x ∈ q13_82) : x ∈ q13 :=
  up13_82 x (List.mem_append_left _ hx)
theorem sub13_83 (x : List ℕ) (hx : x ∈ q13_83) : x ∈ q13 :=
  up13_83 x (List.mem_append_left _ hx)
theorem sub13_84 (x : List ℕ) (hx : x ∈ q13_84) : x ∈ q13 :=
  up13_84 x (List.mem_append_left _ hx)
theorem sub13_85 (x : List ℕ) (hx : x ∈ q13_85) : x ∈ q13 :=
  up13_85 x (List.mem_append_left _ hx)
theorem sub13_86 (x : List ℕ) (hx : x ∈ q13_86) : x ∈ q13 :=
  up13_86 x (List.mem_append_left _ hx)
theorem sub13_87 (x : List ℕ) (hx : x ∈ q13_87) : x ∈ q13 :=
  up13_87 x (List.mem_append_left _ hx)
theorem sub13_88 (x : List ℕ) (hx : x ∈ q13_88) : x ∈ q13 :=
  up13_88 x (List.mem_append_left _ hx)
theorem sub13_89 (x : List ℕ) (hx : x ∈ q13_89) : x ∈ q13 :=
  up13_89 x (List.mem_append_left _ hx)
theorem sub13_90 (x : List ℕ) (hx : x ∈ q13_90) : x ∈ q13 :=
  up13_90 x (List.mem_append_left _ hx)
theorem sub13_91 (x : List ℕ) (hx : x ∈ q13_91) : x ∈ q13 :=
  up13_91 x (List.mem_append_left _ hx)
theorem sub13_92 (x : List ℕ) (hx : x ∈ q13_92) : x ∈ q13 :=
  up13_92 x (List.mem_append_left _ hx)
theorem sub13_93 (x : List ℕ) (hx : x ∈ q13_93) : x ∈ q13 :=
  up13_93 x (List.mem_append_left _ hx)
theorem sub13_94 (x : List ℕ) (hx : x ∈ q13_94) : x ∈ q13 :=
  up13_94 x (List.mem_append_left _ hx)
theorem sub13_95 (x : List ℕ) (hx : x ∈ q13_95) : x ∈ q13 :=
  up13_95 x (List.mem_append_left _ hx)
theorem sub13_96 (x : List ℕ) (hx : x ∈ q13_96) : x ∈ q13 :=
  up13_96 x (List.mem_append_left _ hx)
theorem sub13_97 (x : List ℕ) (hx : x ∈ q13_97) : x ∈ q13 :=
  up13_97 x (List.mem_append_left _ hx)
theorem sub13_98 (x : List ℕ) (hx : x ∈ q13_98) : x ∈ q13 :=
  up13_98 x (List.mem_append_left _ hx)
theorem sub13_99 (x : List ℕ) (hx : x ∈ q13_99) : x ∈ q13 :=
  up13_99 x (List.mem_append_left _ hx)
theorem sub13_100 (x : List ℕ) (hx : x ∈ q13_100) : x ∈ q13 :=
  up13_100 x (List.mem_append_left _ hx)
theorem sub13_101 (x : List ℕ) (hx : x ∈ q13_101) : x ∈ q13 :=
  up13_101 x (List.mem_append_left _ hx)
theorem sub13_102 (x : List ℕ) (hx : x ∈ q13_102) : x ∈ q13 :=
  up13_102 x (List.mem_append_left _ hx)
theorem sub13_103 (x : List ℕ) (hx : x ∈ q13_103) : x ∈ q13 :=
  up13_103 x (List.mem_append_left _ hx)
theorem sub13_104 (x : List ℕ) (hx : x ∈ q13_104) : x ∈ q13 :=
  up13_104 x (List.mem_append_left _ hx)
theorem sub13_105 (x : List ℕ) (hx : x ∈ q13_105) : x ∈ q13 :=
  up13_105 x (List.mem_append_left _ hx)
theorem sub13_106 (x : List ℕ) (hx : x ∈ q13_106) : x ∈ q13 :=
  up13_106 x (List.mem_append_left _ hx)
theorem sub13_107 (x : List ℕ) (hx : x ∈ q13_107) : x ∈ q13 :=
  up13_107 x (List.mem_append_left _ hx)
theorem sub13_108 (x : List ℕ) (hx : x ∈ q13_108) : x ∈ q13 :=
  up13_108 x (List.mem_append_left _ hx)
theorem sub13_109 (x : List ℕ) (hx : x ∈ q13_109) : x ∈ q13 :=
  up13_109 x (List.mem_append_left _ hx)
theorem sub13_110 (x : List ℕ) (hx : x ∈ q13_110) : x ∈ q13 :=
  up13_110 x (List.mem_append_left _ hx)
theorem sub13_111 (x : List ℕ) (hx : x ∈ q13_111) : x ∈ q13 :=
  up13_111 x (List.mem_append_left _ hx)
theorem sub13_112 (x : List ℕ) (hx : x ∈ q13_112) : x ∈ q13 :=
  up13_112 x (List.mem_append_left _ hx)
theorem sub13_113 (x : List ℕ) (hx : x ∈ q13_113) : x ∈ q13 :=
  up13_113 x (List.mem_append_left _ hx)
theorem sub13_114 (x : List ℕ) (hx : x ∈ q13_114) : x ∈ q13 :=
  up13_114 x (List.mem_append_left _ hx)
theorem sub13_115 (x : List ℕ) (hx : x ∈ q13_115) : x ∈ q13 :=
  up13_115 x (List.mem_append_left _ hx)
theorem sub13_116 (x : List ℕ) (hx : x ∈ q13_116) : x ∈ q13 :=
  up13_116 x (List.mem_append_left _ hx)
theorem sub13_117 (x : List ℕ) (hx : x ∈ q13_117) : x ∈ q13 :=
  up13_117 x (List.mem_append_left _ hx)
theorem sub13_118 (x : List ℕ) (hx : x ∈ q13_118) : x ∈ q13 :=
  up13_118 x (List.mem_append_left _ hx)
theorem sub13_119 (x : List ℕ) (hx : x ∈ q13_119) : x ∈ q13 :=
  up13_119 x (List.mem_append_left _ hx)
theorem sub13_120 (x : List ℕ) (hx : x ∈ q13_120) : x ∈ q13 :=
  up13_120 x (List.mem_append_left _ hx)
theorem sub13_121 (x : List ℕ) (hx : x ∈ q13_121) : x ∈ q13 :=
  up13_121 x (List.mem_append_left _ hx)
theorem sub13_122 (x : List ℕ) (hx : x ∈ q13_122) : x ∈ q13 :=
  up13_122 x (List.mem_append_left _ hx)
theorem sub13_123 (x : List ℕ) (hx : x ∈ q13_123) : x ∈ q13 :=
  up13_123 x (List.mem_append_left _ hx)
theorem sub13_124 (x : List ℕ) (hx : x ∈ q13_124) : x ∈ q13 :=
  up13_124 x (List.mem_append_left _ hx)
theorem sub13_125 (x : List ℕ) (hx : x ∈ q13_125) : x ∈ q13 :=
  up13_125 x (List.mem_append_left _ hx)
theorem sub13_126 (x : List ℕ) (hx : x ∈ q13_126) : x ∈ q13 :=
  up13_126 x (List.mem_append_left _ hx)
theorem sub13_127 (x : List ℕ) (hx : x ∈ q13_127) : x ∈ q13 :=
  up13_127 x (List.mem_append_left _ hx)
theorem sub13_128 (x : List ℕ) (hx : x ∈ q13_128) : x ∈ q13 :=
  up13_128 x (List.mem_append_left _ hx)
theorem sub13_129 (x : List ℕ) (hx : x ∈ q13_129) : x ∈ q13 :=
  up13_129 x (List.mem_append_left _ hx)
theorem sub13_130 (x : List ℕ) (hx : x ∈ q13_130) : x ∈ q13 :=
  up13_130 x hx

theorem cov13_3 : Cov q13 [3] 77 75 3 :=
  cov_slice q13 (q13_0) _ _ _ _ 0 1 (by decide +kernel)
    (sub13_0)

theorem cov13_4 : Cov q13 [4] 77 74 4 :=
  cov_slice q13 (q13_0) _ _ _ _ 1 6 (by decide +kernel)
    (sub13_0)

theorem cov13_5 : Cov q13 [5] 77 73 5 :=
  cov_slice q13 (q13_0) _ _ _ _ 7 52 (by decide +kernel)
    (sub13_0)

theorem cov13_6 : Cov q13 [6] 77 72 6 :=
  cov_slice q13 (q13_0) _ _ _ _ 59 249 (by decide +kernel)
    (sub13_0)

theorem cov13_7_3 : Cov q13 [7, 3] 76 68 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_7_4 : Cov q13 [7, 4] 76 67 4 :=
  cov_slice q13 (q13_0) _ _ _ _ 308 6 (by decide +kernel)
    (sub13_0)

theorem cov13_7_5 : Cov q13 [7, 5] 76 66 5 :=
  cov_slice q13 (q13_0) _ _ _ _ 314 43 (by decide +kernel)
    (sub13_0)

theorem cov13_7_6 : Cov q13 [7, 6] 76 65 6 :=
  cov_slice q13 (q13_0 ++ q13_1) _ _ _ _ 357 185 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_0 x) (sub13_1 x))

theorem cov13_7_7_3 : Cov q13 [7, 7, 3] 75 61 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_7_7_4 : Cov q13 [7, 7, 4] 75 60 4 :=
  cov_slice q13 (q13_1) _ _ _ _ 142 6 (by decide +kernel)
    (sub13_1)

theorem cov13_7_7_5 : Cov q13 [7, 7, 5] 75 59 5 :=
  cov_slice q13 (q13_1) _ _ _ _ 148 35 (by decide +kernel)
    (sub13_1)

theorem cov13_7_7_6 : Cov q13 [7, 7, 6] 75 58 6 :=
  cov_slice q13 (q13_1) _ _ _ _ 183 138 (by decide +kernel)
    (sub13_1)

theorem cov13_7_7_7 : Cov q13 [7, 7, 7] 75 57 7 :=
  cov_slice q13 (q13_1 ++ q13_2) _ _ _ _ 321 381 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_1 x) (sub13_2 x))

theorem cov13_7_7 : Cov q13 [7, 7] 76 64 7 :=
  cov_split q13 _ 75 64 7 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl
    · exact cov13_7_7_3
    · exact cov13_7_7_4
    · exact cov13_7_7_5
    · exact cov13_7_7_6
    · exact cov13_7_7_7)

theorem cov13_7 : Cov q13 [7] 77 71 7 :=
  cov_split q13 _ 76 71 7 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl
    · exact cov13_7_3
    · exact cov13_7_4
    · exact cov13_7_5
    · exact cov13_7_6
    · exact cov13_7_7)

theorem cov13_8_3 : Cov q13 [8, 3] 76 67 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_8_4 : Cov q13 [8, 4] 76 66 4 :=
  cov_slice q13 (q13_2) _ _ _ _ 302 6 (by decide +kernel)
    (sub13_2)

theorem cov13_8_5 : Cov q13 [8, 5] 76 65 5 :=
  cov_slice q13 (q13_2) _ _ _ _ 308 42 (by decide +kernel)
    (sub13_2)

theorem cov13_8_6 : Cov q13 [8, 6] 76 64 6 :=
  cov_slice q13 (q13_2 ++ q13_3) _ _ _ _ 350 179 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_2 x) (sub13_3 x))

theorem cov13_8_7_3 : Cov q13 [8, 7, 3] 75 60 3 :=
  cov_slice q13 (q13_3) _ _ _ _ 129 1 (by decide +kernel)
    (sub13_3)

theorem cov13_8_7_4 : Cov q13 [8, 7, 4] 75 59 4 :=
  cov_slice q13 (q13_3) _ _ _ _ 130 5 (by decide +kernel)
    (sub13_3)

theorem cov13_8_7_5 : Cov q13 [8, 7, 5] 75 58 5 :=
  cov_slice q13 (q13_3) _ _ _ _ 135 34 (by decide +kernel)
    (sub13_3)

theorem cov13_8_7_6 : Cov q13 [8, 7, 6] 75 57 6 :=
  cov_slice q13 (q13_3) _ _ _ _ 169 134 (by decide +kernel)
    (sub13_3)

theorem cov13_8_7_7 : Cov q13 [8, 7, 7] 75 56 7 :=
  cov_slice q13 (q13_3 ++ q13_4) _ _ _ _ 303 358 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_3 x) (sub13_4 x))

theorem cov13_8_7 : Cov q13 [8, 7] 76 63 7 :=
  cov_split q13 _ 75 63 7 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl
    · exact cov13_8_7_3
    · exact cov13_8_7_4
    · exact cov13_8_7_5
    · exact cov13_8_7_6
    · exact cov13_8_7_7)

theorem cov13_8_8_3 : Cov q13 [8, 8, 3] 75 59 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_8_8_4 : Cov q13 [8, 8, 4] 75 58 4 :=
  cov_slice q13 (q13_4) _ _ _ _ 261 5 (by decide +kernel)
    (sub13_4)

theorem cov13_8_8_5 : Cov q13 [8, 8, 5] 75 57 5 :=
  cov_slice q13 (q13_4) _ _ _ _ 266 33 (by decide +kernel)
    (sub13_4)

theorem cov13_8_8_6 : Cov q13 [8, 8, 6] 75 56 6 :=
  cov_slice q13 (q13_4 ++ q13_5) _ _ _ _ 299 126 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_4 x) (sub13_5 x))

theorem cov13_8_8_7 : Cov q13 [8, 8, 7] 75 55 7 :=
  cov_slice q13 (q13_5) _ _ _ _ 25 338 (by decide +kernel)
    (sub13_5)

theorem cov13_8_8_8_3 : Cov q13 [8, 8, 8, 3] 74 51 3 :=
  cov_slice q13 (q13_5) _ _ _ _ 363 1 (by decide +kernel)
    (sub13_5)

theorem cov13_8_8_8_4 : Cov q13 [8, 8, 8, 4] 74 50 4 :=
  cov_slice q13 (q13_5) _ _ _ _ 364 4 (by decide +kernel)
    (sub13_5)

theorem cov13_8_8_8_5 : Cov q13 [8, 8, 8, 5] 74 49 5 :=
  cov_slice q13 (q13_5) _ _ _ _ 368 25 (by decide +kernel)
    (sub13_5)

theorem cov13_8_8_8_6 : Cov q13 [8, 8, 8, 6] 74 48 6 :=
  cov_slice q13 (q13_5 ++ q13_6) _ _ _ _ 393 88 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_5 x) (sub13_6 x))

theorem cov13_8_8_8_7 : Cov q13 [8, 8, 8, 7] 74 47 7 :=
  cov_slice q13 (q13_6) _ _ _ _ 81 202 (by decide +kernel)
    (sub13_6)

theorem cov13_8_8_8_8 : Cov q13 [8, 8, 8, 8] 74 46 8 :=
  cov_slice q13 (q13_6 ++ q13_7) _ _ _ _ 283 378 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_6 x) (sub13_7 x))

theorem cov13_8_8_8 : Cov q13 [8, 8, 8] 75 54 8 :=
  cov_split q13 _ 74 54 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_8_8_8_3
    · exact cov13_8_8_8_4
    · exact cov13_8_8_8_5
    · exact cov13_8_8_8_6
    · exact cov13_8_8_8_7
    · exact cov13_8_8_8_8)

theorem cov13_8_8 : Cov q13 [8, 8] 76 62 8 :=
  cov_split q13 _ 75 62 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_8_8_3
    · exact cov13_8_8_4
    · exact cov13_8_8_5
    · exact cov13_8_8_6
    · exact cov13_8_8_7
    · exact cov13_8_8_8)

theorem cov13_8 : Cov q13 [8] 77 70 8 :=
  cov_split q13 _ 76 70 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_8_3
    · exact cov13_8_4
    · exact cov13_8_5
    · exact cov13_8_6
    · exact cov13_8_7
    · exact cov13_8_8)

theorem cov13_9_3 : Cov q13 [9, 3] 76 66 3 :=
  cov_slice q13 (q13_7) _ _ _ _ 261 1 (by decide +kernel)
    (sub13_7)

theorem cov13_9_4 : Cov q13 [9, 4] 76 65 4 :=
  cov_slice q13 (q13_7) _ _ _ _ 262 5 (by decide +kernel)
    (sub13_7)

theorem cov13_9_5 : Cov q13 [9, 5] 76 64 5 :=
  cov_slice q13 (q13_7) _ _ _ _ 267 41 (by decide +kernel)
    (sub13_7)

theorem cov13_9_6 : Cov q13 [9, 6] 76 63 6 :=
  cov_slice q13 (q13_7 ++ q13_8) _ _ _ _ 308 174 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_7 x) (sub13_8 x))

theorem cov13_9_7_3 : Cov q13 [9, 7, 3] 75 59 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_9_7_4 : Cov q13 [9, 7, 4] 75 58 4 :=
  cov_slice q13 (q13_8) _ _ _ _ 82 5 (by decide +kernel)
    (sub13_8)

theorem cov13_9_7_5 : Cov q13 [9, 7, 5] 75 57 5 :=
  cov_slice q13 (q13_8) _ _ _ _ 87 33 (by decide +kernel)
    (sub13_8)

theorem cov13_9_7_6 : Cov q13 [9, 7, 6] 75 56 6 :=
  cov_slice q13 (q13_8) _ _ _ _ 120 126 (by decide +kernel)
    (sub13_8)

theorem cov13_9_7_7 : Cov q13 [9, 7, 7] 75 55 7 :=
  cov_slice q13 (q13_8 ++ q13_9) _ _ _ _ 246 338 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_8 x) (sub13_9 x))

theorem cov13_9_7 : Cov q13 [9, 7] 76 62 7 :=
  cov_split q13 _ 75 62 7 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl
    · exact cov13_9_7_3
    · exact cov13_9_7_4
    · exact cov13_9_7_5
    · exact cov13_9_7_6
    · exact cov13_9_7_7)

theorem cov13_9_8_3 : Cov q13 [9, 8, 3] 75 58 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_9_8_4 : Cov q13 [9, 8, 4] 75 57 4 :=
  cov_slice q13 (q13_9) _ _ _ _ 184 5 (by decide +kernel)
    (sub13_9)

theorem cov13_9_8_5 : Cov q13 [9, 8, 5] 75 56 5 :=
  cov_slice q13 (q13_9) _ _ _ _ 189 32 (by decide +kernel)
    (sub13_9)

theorem cov13_9_8_6 : Cov q13 [9, 8, 6] 75 55 6 :=
  cov_slice q13 (q13_9) _ _ _ _ 221 119 (by decide +kernel)
    (sub13_9)

theorem cov13_9_8_7 : Cov q13 [9, 8, 7] 75 54 7 :=
  cov_slice q13 (q13_9 ++ q13_10) _ _ _ _ 340 320 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_9 x) (sub13_10 x))

theorem cov13_9_8_8_3 : Cov q13 [9, 8, 8, 3] 74 50 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_9_8_8_4 : Cov q13 [9, 8, 8, 4] 74 49 4 :=
  cov_slice q13 (q13_10) _ _ _ _ 260 4 (by decide +kernel)
    (sub13_10)

theorem cov13_9_8_8_5 : Cov q13 [9, 8, 8, 5] 74 48 5 :=
  cov_slice q13 (q13_10) _ _ _ _ 264 25 (by decide +kernel)
    (sub13_10)

theorem cov13_9_8_8_6 : Cov q13 [9, 8, 8, 6] 74 47 6 :=
  cov_slice q13 (q13_10) _ _ _ _ 289 79 (by decide +kernel)
    (sub13_10)

theorem cov13_9_8_8_7 : Cov q13 [9, 8, 8, 7] 74 46 7 :=
  cov_slice q13 (q13_10 ++ q13_11) _ _ _ _ 368 190 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_10 x) (sub13_11 x))

theorem cov13_9_8_8_8 : Cov q13 [9, 8, 8, 8] 74 45 8 :=
  cov_slice q13 (q13_11 ++ q13_12) _ _ _ _ 158 347 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_11 x) (sub13_12 x))

theorem cov13_9_8_8 : Cov q13 [9, 8, 8] 75 53 8 :=
  cov_split q13 _ 74 53 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_9_8_8_3
    · exact cov13_9_8_8_4
    · exact cov13_9_8_8_5
    · exact cov13_9_8_8_6
    · exact cov13_9_8_8_7
    · exact cov13_9_8_8_8)

theorem cov13_9_8 : Cov q13 [9, 8] 76 61 8 :=
  cov_split q13 _ 75 61 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_9_8_3
    · exact cov13_9_8_4
    · exact cov13_9_8_5
    · exact cov13_9_8_6
    · exact cov13_9_8_7
    · exact cov13_9_8_8)

theorem cov13_9_9_3 : Cov q13 [9, 9, 3] 75 57 3 :=
  cov_slice q13 (q13_12) _ _ _ _ 105 1 (by decide +kernel)
    (sub13_12)

theorem cov13_9_9_4 : Cov q13 [9, 9, 4] 75 56 4 :=
  cov_slice q13 (q13_12) _ _ _ _ 106 5 (by decide +kernel)
    (sub13_12)

theorem cov13_9_9_5 : Cov q13 [9, 9, 5] 75 55 5 :=
  cov_slice q13 (q13_12) _ _ _ _ 111 31 (by decide +kernel)
    (sub13_12)

theorem cov13_9_9_6 : Cov q13 [9, 9, 6] 75 54 6 :=
  cov_slice q13 (q13_12) _ _ _ _ 142 118 (by decide +kernel)
    (sub13_12)

theorem cov13_9_9_7 : Cov q13 [9, 9, 7] 75 53 7 :=
  cov_slice q13 (q13_12 ++ q13_13) _ _ _ _ 260 298 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_12 x) (sub13_13 x))

theorem cov13_9_9_8_3 : Cov q13 [9, 9, 8, 3] 74 49 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_9_9_8_4 : Cov q13 [9, 9, 8, 4] 74 48 4 :=
  cov_slice q13 (q13_13) _ _ _ _ 158 5 (by decide +kernel)
    (sub13_13)

theorem cov13_9_9_8_5 : Cov q13 [9, 9, 8, 5] 74 47 5 :=
  cov_slice q13 (q13_13) _ _ _ _ 163 23 (by decide +kernel)
    (sub13_13)

theorem cov13_9_9_8_6 : Cov q13 [9, 9, 8, 6] 74 46 6 :=
  cov_slice q13 (q13_13) _ _ _ _ 186 76 (by decide +kernel)
    (sub13_13)

theorem cov13_9_9_8_7 : Cov q13 [9, 9, 8, 7] 74 45 7 :=
  cov_slice q13 (q13_13 ++ q13_14) _ _ _ _ 262 178 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_13 x) (sub13_14 x))

theorem cov13_9_9_8_8 : Cov q13 [9, 9, 8, 8] 74 44 8 :=
  cov_slice q13 (q13_14) _ _ _ _ 40 321 (by decide +kernel)
    (sub13_14)

theorem cov13_9_9_8 : Cov q13 [9, 9, 8] 75 52 8 :=
  cov_split q13 _ 74 52 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_9_9_8_3
    · exact cov13_9_9_8_4
    · exact cov13_9_9_8_5
    · exact cov13_9_9_8_6
    · exact cov13_9_9_8_7
    · exact cov13_9_9_8_8)

theorem cov13_9_9_9_3 : Cov q13 [9, 9, 9, 3] 74 48 3 :=
  cov_slice q13 (q13_14) _ _ _ _ 361 1 (by decide +kernel)
    (sub13_14)

theorem cov13_9_9_9_4 : Cov q13 [9, 9, 9, 4] 74 47 4 :=
  cov_slice q13 (q13_14) _ _ _ _ 362 4 (by decide +kernel)
    (sub13_14)

theorem cov13_9_9_9_5 : Cov q13 [9, 9, 9, 5] 74 46 5 :=
  cov_slice q13 (q13_14) _ _ _ _ 366 22 (by decide +kernel)
    (sub13_14)

theorem cov13_9_9_9_6 : Cov q13 [9, 9, 9, 6] 74 45 6 :=
  cov_slice q13 (q13_14 ++ q13_15) _ _ _ _ 388 74 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_14 x) (sub13_15 x))

theorem cov13_9_9_9_7 : Cov q13 [9, 9, 9, 7] 74 44 7 :=
  cov_slice q13 (q13_15) _ _ _ _ 62 164 (by decide +kernel)
    (sub13_15)

theorem cov13_9_9_9_8 : Cov q13 [9, 9, 9, 8] 74 43 8 :=
  cov_slice q13 (q13_15 ++ q13_16) _ _ _ _ 226 293 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_15 x) (sub13_16 x))

theorem cov13_9_9_9_9_3 : Cov q13 [9, 9, 9, 9, 3] 73 39 3 :=
  cov_slice q13 (q13_16) _ _ _ _ 119 1 (by decide +kernel)
    (sub13_16)

theorem cov13_9_9_9_9_4 : Cov q13 [9, 9, 9, 9, 4] 73 38 4 :=
  cov_slice q13 (q13_16) _ _ _ _ 120 3 (by decide +kernel)
    (sub13_16)

theorem cov13_9_9_9_9_5 : Cov q13 [9, 9, 9, 9, 5] 73 37 5 :=
  cov_slice q13 (q13_16) _ _ _ _ 123 15 (by decide +kernel)
    (sub13_16)

theorem cov13_9_9_9_9_6 : Cov q13 [9, 9, 9, 9, 6] 73 36 6 :=
  cov_slice q13 (q13_16) _ _ _ _ 138 44 (by decide +kernel)
    (sub13_16)

theorem cov13_9_9_9_9_7 : Cov q13 [9, 9, 9, 9, 7] 73 35 7 :=
  cov_slice q13 (q13_16) _ _ _ _ 182 81 (by decide +kernel)
    (sub13_16)

theorem cov13_9_9_9_9_8 : Cov q13 [9, 9, 9, 9, 8] 73 34 8 :=
  cov_slice q13 (q13_16) _ _ _ _ 263 127 (by decide +kernel)
    (sub13_16)

theorem cov13_9_9_9_9_9 : Cov q13 [9, 9, 9, 9, 9] 73 33 9 :=
  cov_slice q13 (q13_16 ++ q13_17) _ _ _ _ 390 169 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_16 x) (sub13_17 x))

theorem cov13_9_9_9_9 : Cov q13 [9, 9, 9, 9] 74 42 9 :=
  cov_split q13 _ 73 42 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_9_9_9_9_3
    · exact cov13_9_9_9_9_4
    · exact cov13_9_9_9_9_5
    · exact cov13_9_9_9_9_6
    · exact cov13_9_9_9_9_7
    · exact cov13_9_9_9_9_8
    · exact cov13_9_9_9_9_9)

theorem cov13_9_9_9 : Cov q13 [9, 9, 9] 75 51 9 :=
  cov_split q13 _ 74 51 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_9_9_9_3
    · exact cov13_9_9_9_4
    · exact cov13_9_9_9_5
    · exact cov13_9_9_9_6
    · exact cov13_9_9_9_7
    · exact cov13_9_9_9_8
    · exact cov13_9_9_9_9)

theorem cov13_9_9 : Cov q13 [9, 9] 76 60 9 :=
  cov_split q13 _ 75 60 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_9_9_3
    · exact cov13_9_9_4
    · exact cov13_9_9_5
    · exact cov13_9_9_6
    · exact cov13_9_9_7
    · exact cov13_9_9_8
    · exact cov13_9_9_9)

theorem cov13_9 : Cov q13 [9] 77 69 9 :=
  cov_split q13 _ 76 69 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_9_3
    · exact cov13_9_4
    · exact cov13_9_5
    · exact cov13_9_6
    · exact cov13_9_7
    · exact cov13_9_8
    · exact cov13_9_9)

theorem cov13_10_3 : Cov q13 [10, 3] 76 65 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_10_4 : Cov q13 [10, 4] 76 64 4 :=
  cov_slice q13 (q13_17) _ _ _ _ 159 6 (by decide +kernel)
    (sub13_17)

theorem cov13_10_5 : Cov q13 [10, 5] 76 63 5 :=
  cov_slice q13 (q13_17) _ _ _ _ 165 40 (by decide +kernel)
    (sub13_17)

theorem cov13_10_6 : Cov q13 [10, 6] 76 62 6 :=
  cov_slice q13 (q13_17) _ _ _ _ 205 164 (by decide +kernel)
    (sub13_17)

theorem cov13_10_7_3 : Cov q13 [10, 7, 3] 75 58 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_10_7_4 : Cov q13 [10, 7, 4] 75 57 4 :=
  cov_slice q13 (q13_17) _ _ _ _ 369 5 (by decide +kernel)
    (sub13_17)

theorem cov13_10_7_5 : Cov q13 [10, 7, 5] 75 56 5 :=
  cov_slice q13 (q13_17 ++ q13_18) _ _ _ _ 374 32 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_17 x) (sub13_18 x))

theorem cov13_10_7_6 : Cov q13 [10, 7, 6] 75 55 6 :=
  cov_slice q13 (q13_18) _ _ _ _ 6 119 (by decide +kernel)
    (sub13_18)

theorem cov13_10_7_7 : Cov q13 [10, 7, 7] 75 54 7 :=
  cov_slice q13 (q13_18 ++ q13_19) _ _ _ _ 125 320 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_18 x) (sub13_19 x))

theorem cov13_10_7 : Cov q13 [10, 7] 76 61 7 :=
  cov_split q13 _ 75 61 7 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl
    · exact cov13_10_7_3
    · exact cov13_10_7_4
    · exact cov13_10_7_5
    · exact cov13_10_7_6
    · exact cov13_10_7_7)

theorem cov13_10_8_3 : Cov q13 [10, 8, 3] 75 57 3 :=
  cov_slice q13 (q13_19) _ _ _ _ 45 1 (by decide +kernel)
    (sub13_19)

theorem cov13_10_8_4 : Cov q13 [10, 8, 4] 75 56 4 :=
  cov_slice q13 (q13_19) _ _ _ _ 46 5 (by decide +kernel)
    (sub13_19)

theorem cov13_10_8_5 : Cov q13 [10, 8, 5] 75 55 5 :=
  cov_slice q13 (q13_19) _ _ _ _ 51 31 (by decide +kernel)
    (sub13_19)

theorem cov13_10_8_6 : Cov q13 [10, 8, 6] 75 54 6 :=
  cov_slice q13 (q13_19) _ _ _ _ 82 118 (by decide +kernel)
    (sub13_19)

theorem cov13_10_8_7 : Cov q13 [10, 8, 7] 75 53 7 :=
  cov_slice q13 (q13_19 ++ q13_20) _ _ _ _ 200 298 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_19 x) (sub13_20 x))

theorem cov13_10_8_8_3 : Cov q13 [10, 8, 8, 3] 74 49 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_10_8_8_4 : Cov q13 [10, 8, 8, 4] 74 48 4 :=
  cov_slice q13 (q13_20) _ _ _ _ 98 5 (by decide +kernel)
    (sub13_20)

theorem cov13_10_8_8_5 : Cov q13 [10, 8, 8, 5] 74 47 5 :=
  cov_slice q13 (q13_20) _ _ _ _ 103 23 (by decide +kernel)
    (sub13_20)

theorem cov13_10_8_8_6 : Cov q13 [10, 8, 8, 6] 74 46 6 :=
  cov_slice q13 (q13_20) _ _ _ _ 126 76 (by decide +kernel)
    (sub13_20)

theorem cov13_10_8_8_7 : Cov q13 [10, 8, 8, 7] 74 45 7 :=
  cov_slice q13 (q13_20) _ _ _ _ 202 178 (by decide +kernel)
    (sub13_20)

theorem cov13_10_8_8_8 : Cov q13 [10, 8, 8, 8] 74 44 8 :=
  cov_slice q13 (q13_20 ++ q13_21) _ _ _ _ 380 321 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_20 x) (sub13_21 x))

theorem cov13_10_8_8 : Cov q13 [10, 8, 8] 75 52 8 :=
  cov_split q13 _ 74 52 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_10_8_8_3
    · exact cov13_10_8_8_4
    · exact cov13_10_8_8_5
    · exact cov13_10_8_8_6
    · exact cov13_10_8_8_7
    · exact cov13_10_8_8_8)

theorem cov13_10_8 : Cov q13 [10, 8] 76 60 8 :=
  cov_split q13 _ 75 60 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_10_8_3
    · exact cov13_10_8_4
    · exact cov13_10_8_5
    · exact cov13_10_8_6
    · exact cov13_10_8_7
    · exact cov13_10_8_8)

theorem cov13_10_9_3 : Cov q13 [10, 9, 3] 75 56 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_10_9_4 : Cov q13 [10, 9, 4] 75 55 4 :=
  cov_slice q13 (q13_21) _ _ _ _ 301 5 (by decide +kernel)
    (sub13_21)

theorem cov13_10_9_5 : Cov q13 [10, 9, 5] 75 54 5 :=
  cov_slice q13 (q13_21) _ _ _ _ 306 30 (by decide +kernel)
    (sub13_21)

theorem cov13_10_9_6 : Cov q13 [10, 9, 6] 75 53 6 :=
  cov_slice q13 (q13_21 ++ q13_22) _ _ _ _ 336 108 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_21 x) (sub13_22 x))

theorem cov13_10_9_7 : Cov q13 [10, 9, 7] 75 52 7 :=
  cov_slice q13 (q13_22) _ _ _ _ 44 282 (by decide +kernel)
    (sub13_22)

theorem cov13_10_9_8_3 : Cov q13 [10, 9, 8, 3] 74 48 3 :=
  cov_slice q13 (q13_22) _ _ _ _ 326 1 (by decide +kernel)
    (sub13_22)

theorem cov13_10_9_8_4 : Cov q13 [10, 9, 8, 4] 74 47 4 :=
  cov_slice q13 (q13_22) _ _ _ _ 327 4 (by decide +kernel)
    (sub13_22)

theorem cov13_10_9_8_5 : Cov q13 [10, 9, 8, 5] 74 46 5 :=
  cov_slice q13 (q13_22) _ _ _ _ 331 22 (by decide +kernel)
    (sub13_22)

theorem cov13_10_9_8_6 : Cov q13 [10, 9, 8, 6] 74 45 6 :=
  cov_slice q13 (q13_22 ++ q13_23) _ _ _ _ 353 74 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_22 x) (sub13_23 x))

theorem cov13_10_9_8_7 : Cov q13 [10, 9, 8, 7] 74 44 7 :=
  cov_slice q13 (q13_23) _ _ _ _ 27 164 (by decide +kernel)
    (sub13_23)

theorem cov13_10_9_8_8 : Cov q13 [10, 9, 8, 8] 74 43 8 :=
  cov_slice q13 (q13_23 ++ q13_24) _ _ _ _ 191 293 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_23 x) (sub13_24 x))

theorem cov13_10_9_8 : Cov q13 [10, 9, 8] 75 51 8 :=
  cov_split q13 _ 74 51 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_10_9_8_3
    · exact cov13_10_9_8_4
    · exact cov13_10_9_8_5
    · exact cov13_10_9_8_6
    · exact cov13_10_9_8_7
    · exact cov13_10_9_8_8)

theorem cov13_10_9_9_3 : Cov q13 [10, 9, 9, 3] 74 47 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_10_9_9_4 : Cov q13 [10, 9, 9, 4] 74 46 4 :=
  cov_slice q13 (q13_24) _ _ _ _ 84 4 (by decide +kernel)
    (sub13_24)

theorem cov13_10_9_9_5 : Cov q13 [10, 9, 9, 5] 74 45 5 :=
  cov_slice q13 (q13_24) _ _ _ _ 88 22 (by decide +kernel)
    (sub13_24)

theorem cov13_10_9_9_6 : Cov q13 [10, 9, 9, 6] 74 44 6 :=
  cov_slice q13 (q13_24) _ _ _ _ 110 68 (by decide +kernel)
    (sub13_24)

theorem cov13_10_9_9_7 : Cov q13 [10, 9, 9, 7] 74 43 7 :=
  cov_slice q13 (q13_24) _ _ _ _ 178 153 (by decide +kernel)
    (sub13_24)

theorem cov13_10_9_9_8 : Cov q13 [10, 9, 9, 8] 74 42 8 :=
  cov_slice q13 (q13_24 ++ q13_25) _ _ _ _ 331 271 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_24 x) (sub13_25 x))

theorem cov13_10_9_9_9 : Cov q13 [10, 9, 9, 9] 74 41 9 :=
  cov_slice q13 (q13_25 ++ q13_26) _ _ _ _ 202 394 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_25 x) (sub13_26 x))

theorem cov13_10_9_9 : Cov q13 [10, 9, 9] 75 50 9 :=
  cov_split q13 _ 74 50 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_10_9_9_3
    · exact cov13_10_9_9_4
    · exact cov13_10_9_9_5
    · exact cov13_10_9_9_6
    · exact cov13_10_9_9_7
    · exact cov13_10_9_9_8
    · exact cov13_10_9_9_9)

theorem cov13_10_9 : Cov q13 [10, 9] 76 59 9 :=
  cov_split q13 _ 75 59 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_10_9_3
    · exact cov13_10_9_4
    · exact cov13_10_9_5
    · exact cov13_10_9_6
    · exact cov13_10_9_7
    · exact cov13_10_9_8
    · exact cov13_10_9_9)

theorem cov13_10_10_3 : Cov q13 [10, 10, 3] 75 55 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_10_10_4 : Cov q13 [10, 10, 4] 75 54 4 :=
  cov_slice q13 (q13_26) _ _ _ _ 196 5 (by decide +kernel)
    (sub13_26)

theorem cov13_10_10_5 : Cov q13 [10, 10, 5] 75 53 5 :=
  cov_slice q13 (q13_26) _ _ _ _ 201 29 (by decide +kernel)
    (sub13_26)

theorem cov13_10_10_6 : Cov q13 [10, 10, 6] 75 52 6 :=
  cov_slice q13 (q13_26) _ _ _ _ 230 104 (by decide +kernel)
    (sub13_26)

theorem cov13_10_10_7 : Cov q13 [10, 10, 7] 75 51 7 :=
  cov_slice q13 (q13_26 ++ q13_27) _ _ _ _ 334 265 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_26 x) (sub13_27 x))

theorem cov13_10_10_8_3 : Cov q13 [10, 10, 8, 3] 74 47 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_10_10_8_4 : Cov q13 [10, 10, 8, 4] 74 46 4 :=
  cov_slice q13 (q13_27) _ _ _ _ 199 4 (by decide +kernel)
    (sub13_27)

theorem cov13_10_10_8_5 : Cov q13 [10, 10, 8, 5] 74 45 5 :=
  cov_slice q13 (q13_27) _ _ _ _ 203 22 (by decide +kernel)
    (sub13_27)

theorem cov13_10_10_8_6 : Cov q13 [10, 10, 8, 6] 74 44 6 :=
  cov_slice q13 (q13_27) _ _ _ _ 225 68 (by decide +kernel)
    (sub13_27)

theorem cov13_10_10_8_7 : Cov q13 [10, 10, 8, 7] 74 43 7 :=
  cov_slice q13 (q13_27 ++ q13_28) _ _ _ _ 293 153 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_27 x) (sub13_28 x))

theorem cov13_10_10_8_8 : Cov q13 [10, 10, 8, 8] 74 42 8 :=
  cov_slice q13 (q13_28) _ _ _ _ 46 271 (by decide +kernel)
    (sub13_28)

theorem cov13_10_10_8 : Cov q13 [10, 10, 8] 75 50 8 :=
  cov_split q13 _ 74 50 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_10_10_8_3
    · exact cov13_10_10_8_4
    · exact cov13_10_10_8_5
    · exact cov13_10_10_8_6
    · exact cov13_10_10_8_7
    · exact cov13_10_10_8_8)

theorem cov13_10_10_9_3 : Cov q13 [10, 10, 9, 3] 74 46 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_10_10_9_4 : Cov q13 [10, 10, 9, 4] 74 45 4 :=
  cov_slice q13 (q13_28) _ _ _ _ 317 4 (by decide +kernel)
    (sub13_28)

theorem cov13_10_10_9_5 : Cov q13 [10, 10, 9, 5] 74 44 5 :=
  cov_slice q13 (q13_28) _ _ _ _ 321 21 (by decide +kernel)
    (sub13_28)

theorem cov13_10_10_9_6 : Cov q13 [10, 10, 9, 6] 74 43 6 :=
  cov_slice q13 (q13_28 ++ q13_29) _ _ _ _ 342 63 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_28 x) (sub13_29 x))

theorem cov13_10_10_9_7 : Cov q13 [10, 10, 9, 7] 74 42 7 :=
  cov_slice q13 (q13_29) _ _ _ _ 5 144 (by decide +kernel)
    (sub13_29)

theorem cov13_10_10_9_8 : Cov q13 [10, 10, 9, 8] 74 41 8 :=
  cov_slice q13 (q13_29) _ _ _ _ 149 245 (by decide +kernel)
    (sub13_29)

theorem cov13_10_10_9_9 : Cov q13 [10, 10, 9, 9] 74 40 9 :=
  cov_slice q13 (q13_29 ++ q13_30) _ _ _ _ 394 358 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_29 x) (sub13_30 x))

theorem cov13_10_10_9 : Cov q13 [10, 10, 9] 75 49 9 :=
  cov_split q13 _ 74 49 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_10_10_9_3
    · exact cov13_10_10_9_4
    · exact cov13_10_10_9_5
    · exact cov13_10_10_9_6
    · exact cov13_10_10_9_7
    · exact cov13_10_10_9_8
    · exact cov13_10_10_9_9)

theorem cov13_10_10_10_3 : Cov q13 [10, 10, 10, 3] 74 45 3 :=
  cov_slice q13 (q13_30) _ _ _ _ 352 1 (by decide +kernel)
    (sub13_30)

theorem cov13_10_10_10_4 : Cov q13 [10, 10, 10, 4] 74 44 4 :=
  cov_slice q13 (q13_30) _ _ _ _ 353 4 (by decide +kernel)
    (sub13_30)

theorem cov13_10_10_10_5 : Cov q13 [10, 10, 10, 5] 74 43 5 :=
  cov_slice q13 (q13_30) _ _ _ _ 357 20 (by decide +kernel)
    (sub13_30)

theorem cov13_10_10_10_6 : Cov q13 [10, 10, 10, 6] 74 42 6 :=
  cov_slice q13 (q13_30 ++ q13_31) _ _ _ _ 377 63 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_30 x) (sub13_31 x))

theorem cov13_10_10_10_7 : Cov q13 [10, 10, 10, 7] 74 41 7 :=
  cov_slice q13 (q13_31) _ _ _ _ 40 131 (by decide +kernel)
    (sub13_31)

theorem cov13_10_10_10_8 : Cov q13 [10, 10, 10, 8] 74 40 8 :=
  cov_slice q13 (q13_31) _ _ _ _ 171 227 (by decide +kernel)
    (sub13_31)

theorem cov13_10_10_10_9 : Cov q13 [10, 10, 10, 9] 74 39 9 :=
  cov_slice q13 (q13_31 ++ q13_32) _ _ _ _ 398 325 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_31 x) (sub13_32 x))

theorem cov13_10_10_10_10_3 : Cov q13 [10, 10, 10, 10, 3] 73 35 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_10_10_10_10_4 : Cov q13 [10, 10, 10, 10, 4] 73 34 4 :=
  cov_slice q13 (q13_32) _ _ _ _ 323 3 (by decide +kernel)
    (sub13_32)

theorem cov13_10_10_10_10_5 : Cov q13 [10, 10, 10, 10, 5] 73 33 5 :=
  cov_slice q13 (q13_32) _ _ _ _ 326 13 (by decide +kernel)
    (sub13_32)

theorem cov13_10_10_10_10_6 : Cov q13 [10, 10, 10, 10, 6] 73 32 6 :=
  cov_slice q13 (q13_32) _ _ _ _ 339 31 (by decide +kernel)
    (sub13_32)

theorem cov13_10_10_10_10_7 : Cov q13 [10, 10, 10, 10, 7] 73 31 7 :=
  cov_slice q13 (q13_32 ++ q13_33) _ _ _ _ 370 57 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_32 x) (sub13_33 x))

theorem cov13_10_10_10_10_8 : Cov q13 [10, 10, 10, 10, 8] 73 30 8 :=
  cov_slice q13 (q13_33) _ _ _ _ 27 84 (by decide +kernel)
    (sub13_33)

theorem cov13_10_10_10_10_9 : Cov q13 [10, 10, 10, 10, 9] 73 29 9 :=
  cov_slice q13 (q13_33) _ _ _ _ 111 102 (by decide +kernel)
    (sub13_33)

theorem cov13_10_10_10_10_10 : Cov q13 [10, 10, 10, 10, 10] 73 28 10 :=
  cov_slice q13 (q13_33) _ _ _ _ 213 116 (by decide +kernel)
    (sub13_33)

theorem cov13_10_10_10_10 : Cov q13 [10, 10, 10, 10] 74 38 10 :=
  cov_split q13 _ 73 38 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_10_10_10_10_3
    · exact cov13_10_10_10_10_4
    · exact cov13_10_10_10_10_5
    · exact cov13_10_10_10_10_6
    · exact cov13_10_10_10_10_7
    · exact cov13_10_10_10_10_8
    · exact cov13_10_10_10_10_9
    · exact cov13_10_10_10_10_10)

theorem cov13_10_10_10 : Cov q13 [10, 10, 10] 75 48 10 :=
  cov_split q13 _ 74 48 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_10_10_10_3
    · exact cov13_10_10_10_4
    · exact cov13_10_10_10_5
    · exact cov13_10_10_10_6
    · exact cov13_10_10_10_7
    · exact cov13_10_10_10_8
    · exact cov13_10_10_10_9
    · exact cov13_10_10_10_10)

theorem cov13_10_10 : Cov q13 [10, 10] 76 58 10 :=
  cov_split q13 _ 75 58 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_10_10_3
    · exact cov13_10_10_4
    · exact cov13_10_10_5
    · exact cov13_10_10_6
    · exact cov13_10_10_7
    · exact cov13_10_10_8
    · exact cov13_10_10_9
    · exact cov13_10_10_10)

theorem cov13_10 : Cov q13 [10] 77 68 10 :=
  cov_split q13 _ 76 68 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_10_3
    · exact cov13_10_4
    · exact cov13_10_5
    · exact cov13_10_6
    · exact cov13_10_7
    · exact cov13_10_8
    · exact cov13_10_9
    · exact cov13_10_10)

theorem cov13_11_3 : Cov q13 [11, 3] 76 64 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_11_4 : Cov q13 [11, 4] 76 63 4 :=
  cov_slice q13 (q13_33) _ _ _ _ 329 6 (by decide +kernel)
    (sub13_33)

theorem cov13_11_5 : Cov q13 [11, 5] 76 62 5 :=
  cov_slice q13 (q13_33) _ _ _ _ 335 38 (by decide +kernel)
    (sub13_33)

theorem cov13_11_6 : Cov q13 [11, 6] 76 61 6 :=
  cov_slice q13 (q13_33 ++ q13_34) _ _ _ _ 373 156 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_33 x) (sub13_34 x))

theorem cov13_11_7_3 : Cov q13 [11, 7, 3] 75 57 3 :=
  cov_slice q13 (q13_34) _ _ _ _ 129 1 (by decide +kernel)
    (sub13_34)

theorem cov13_11_7_4 : Cov q13 [11, 7, 4] 75 56 4 :=
  cov_slice q13 (q13_34) _ _ _ _ 130 5 (by decide +kernel)
    (sub13_34)

theorem cov13_11_7_5 : Cov q13 [11, 7, 5] 75 55 5 :=
  cov_slice q13 (q13_34) _ _ _ _ 135 31 (by decide +kernel)
    (sub13_34)

theorem cov13_11_7_6 : Cov q13 [11, 7, 6] 75 54 6 :=
  cov_slice q13 (q13_34) _ _ _ _ 166 118 (by decide +kernel)
    (sub13_34)

theorem cov13_11_7_7 : Cov q13 [11, 7, 7] 75 53 7 :=
  cov_slice q13 (q13_34 ++ q13_35) _ _ _ _ 284 298 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_34 x) (sub13_35 x))

theorem cov13_11_7 : Cov q13 [11, 7] 76 60 7 :=
  cov_split q13 _ 75 60 7 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl
    · exact cov13_11_7_3
    · exact cov13_11_7_4
    · exact cov13_11_7_5
    · exact cov13_11_7_6
    · exact cov13_11_7_7)

theorem cov13_11_8_3 : Cov q13 [11, 8, 3] 75 56 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_11_8_4 : Cov q13 [11, 8, 4] 75 55 4 :=
  cov_slice q13 (q13_35) _ _ _ _ 182 5 (by decide +kernel)
    (sub13_35)

theorem cov13_11_8_5 : Cov q13 [11, 8, 5] 75 54 5 :=
  cov_slice q13 (q13_35) _ _ _ _ 187 30 (by decide +kernel)
    (sub13_35)

theorem cov13_11_8_6 : Cov q13 [11, 8, 6] 75 53 6 :=
  cov_slice q13 (q13_35) _ _ _ _ 217 108 (by decide +kernel)
    (sub13_35)

theorem cov13_11_8_7 : Cov q13 [11, 8, 7] 75 52 7 :=
  cov_slice q13 (q13_35 ++ q13_36) _ _ _ _ 325 282 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_35 x) (sub13_36 x))

theorem cov13_11_8_8_3 : Cov q13 [11, 8, 8, 3] 74 48 3 :=
  cov_slice q13 (q13_36) _ _ _ _ 207 1 (by decide +kernel)
    (sub13_36)

theorem cov13_11_8_8_4 : Cov q13 [11, 8, 8, 4] 74 47 4 :=
  cov_slice q13 (q13_36) _ _ _ _ 208 4 (by decide +kernel)
    (sub13_36)

theorem cov13_11_8_8_5 : Cov q13 [11, 8, 8, 5] 74 46 5 :=
  cov_slice q13 (q13_36) _ _ _ _ 212 22 (by decide +kernel)
    (sub13_36)

theorem cov13_11_8_8_6 : Cov q13 [11, 8, 8, 6] 74 45 6 :=
  cov_slice q13 (q13_36) _ _ _ _ 234 74 (by decide +kernel)
    (sub13_36)

theorem cov13_11_8_8_7 : Cov q13 [11, 8, 8, 7] 74 44 7 :=
  cov_slice q13 (q13_36 ++ q13_37) _ _ _ _ 308 164 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_36 x) (sub13_37 x))

theorem cov13_11_8_8_8 : Cov q13 [11, 8, 8, 8] 74 43 8 :=
  cov_slice q13 (q13_37) _ _ _ _ 72 293 (by decide +kernel)
    (sub13_37)

theorem cov13_11_8_8 : Cov q13 [11, 8, 8] 75 51 8 :=
  cov_split q13 _ 74 51 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_11_8_8_3
    · exact cov13_11_8_8_4
    · exact cov13_11_8_8_5
    · exact cov13_11_8_8_6
    · exact cov13_11_8_8_7
    · exact cov13_11_8_8_8)

theorem cov13_11_8 : Cov q13 [11, 8] 76 59 8 :=
  cov_split q13 _ 75 59 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_11_8_3
    · exact cov13_11_8_4
    · exact cov13_11_8_5
    · exact cov13_11_8_6
    · exact cov13_11_8_7
    · exact cov13_11_8_8)

theorem cov13_11_9_3 : Cov q13 [11, 9, 3] 75 55 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_11_9_4 : Cov q13 [11, 9, 4] 75 54 4 :=
  cov_slice q13 (q13_37) _ _ _ _ 365 5 (by decide +kernel)
    (sub13_37)

theorem cov13_11_9_5 : Cov q13 [11, 9, 5] 75 53 5 :=
  cov_slice q13 (q13_37) _ _ _ _ 370 29 (by decide +kernel)
    (sub13_37)

theorem cov13_11_9_6 : Cov q13 [11, 9, 6] 75 52 6 :=
  cov_slice q13 (q13_37 ++ q13_38) _ _ _ _ 399 104 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_37 x) (sub13_38 x))

theorem cov13_11_9_7 : Cov q13 [11, 9, 7] 75 51 7 :=
  cov_slice q13 (q13_38) _ _ _ _ 103 265 (by decide +kernel)
    (sub13_38)

theorem cov13_11_9_8_3 : Cov q13 [11, 9, 8, 3] 74 47 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_11_9_8_4 : Cov q13 [11, 9, 8, 4] 74 46 4 :=
  cov_slice q13 (q13_38) _ _ _ _ 368 4 (by decide +kernel)
    (sub13_38)

theorem cov13_11_9_8_5 : Cov q13 [11, 9, 8, 5] 74 45 5 :=
  cov_slice q13 (q13_38) _ _ _ _ 372 22 (by decide +kernel)
    (sub13_38)

theorem cov13_11_9_8_6 : Cov q13 [11, 9, 8, 6] 74 44 6 :=
  cov_slice q13 (q13_38 ++ q13_39) _ _ _ _ 394 68 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_38 x) (sub13_39 x))

theorem cov13_11_9_8_7 : Cov q13 [11, 9, 8, 7] 74 43 7 :=
  cov_slice q13 (q13_39) _ _ _ _ 62 153 (by decide +kernel)
    (sub13_39)

theorem cov13_11_9_8_8 : Cov q13 [11, 9, 8, 8] 74 42 8 :=
  cov_slice q13 (q13_39 ++ q13_40) _ _ _ _ 215 271 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_39 x) (sub13_40 x))

theorem cov13_11_9_8 : Cov q13 [11, 9, 8] 75 50 8 :=
  cov_split q13 _ 74 50 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_11_9_8_3
    · exact cov13_11_9_8_4
    · exact cov13_11_9_8_5
    · exact cov13_11_9_8_6
    · exact cov13_11_9_8_7
    · exact cov13_11_9_8_8)

theorem cov13_11_9_9_3 : Cov q13 [11, 9, 9, 3] 74 46 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_11_9_9_4 : Cov q13 [11, 9, 9, 4] 74 45 4 :=
  cov_slice q13 (q13_40) _ _ _ _ 86 4 (by decide +kernel)
    (sub13_40)

theorem cov13_11_9_9_5 : Cov q13 [11, 9, 9, 5] 74 44 5 :=
  cov_slice q13 (q13_40) _ _ _ _ 90 21 (by decide +kernel)
    (sub13_40)

theorem cov13_11_9_9_6 : Cov q13 [11, 9, 9, 6] 74 43 6 :=
  cov_slice q13 (q13_40) _ _ _ _ 111 63 (by decide +kernel)
    (sub13_40)

theorem cov13_11_9_9_7 : Cov q13 [11, 9, 9, 7] 74 42 7 :=
  cov_slice q13 (q13_40) _ _ _ _ 174 144 (by decide +kernel)
    (sub13_40)

theorem cov13_11_9_9_8 : Cov q13 [11, 9, 9, 8] 74 41 8 :=
  cov_slice q13 (q13_40 ++ q13_41) _ _ _ _ 318 245 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_40 x) (sub13_41 x))

theorem cov13_11_9_9_9 : Cov q13 [11, 9, 9, 9] 74 40 9 :=
  cov_slice q13 (q13_41 ++ q13_42) _ _ _ _ 163 358 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_41 x) (sub13_42 x))

theorem cov13_11_9_9 : Cov q13 [11, 9, 9] 75 49 9 :=
  cov_split q13 _ 74 49 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_11_9_9_3
    · exact cov13_11_9_9_4
    · exact cov13_11_9_9_5
    · exact cov13_11_9_9_6
    · exact cov13_11_9_9_7
    · exact cov13_11_9_9_8
    · exact cov13_11_9_9_9)

theorem cov13_11_9 : Cov q13 [11, 9] 76 58 9 :=
  cov_split q13 _ 75 58 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_11_9_3
    · exact cov13_11_9_4
    · exact cov13_11_9_5
    · exact cov13_11_9_6
    · exact cov13_11_9_7
    · exact cov13_11_9_8
    · exact cov13_11_9_9)

theorem cov13_11_10_3 : Cov q13 [11, 10, 3] 75 54 3 :=
  cov_slice q13 (q13_42) _ _ _ _ 121 1 (by decide +kernel)
    (sub13_42)

theorem cov13_11_10_4 : Cov q13 [11, 10, 4] 75 53 4 :=
  cov_slice q13 (q13_42) _ _ _ _ 122 4 (by decide +kernel)
    (sub13_42)

theorem cov13_11_10_5 : Cov q13 [11, 10, 5] 75 52 5 :=
  cov_slice q13 (q13_42) _ _ _ _ 126 28 (by decide +kernel)
    (sub13_42)

theorem cov13_11_10_6 : Cov q13 [11, 10, 6] 75 51 6 :=
  cov_slice q13 (q13_42) _ _ _ _ 154 101 (by decide +kernel)
    (sub13_42)

theorem cov13_11_10_7 : Cov q13 [11, 10, 7] 75 50 7 :=
  cov_slice q13 (q13_42 ++ q13_43) _ _ _ _ 255 247 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_42 x) (sub13_43 x))

theorem cov13_11_10_8_3 : Cov q13 [11, 10, 8, 3] 74 46 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_11_10_8_4 : Cov q13 [11, 10, 8, 4] 74 45 4 :=
  cov_slice q13 (q13_43) _ _ _ _ 102 4 (by decide +kernel)
    (sub13_43)

theorem cov13_11_10_8_5 : Cov q13 [11, 10, 8, 5] 74 44 5 :=
  cov_slice q13 (q13_43) _ _ _ _ 106 21 (by decide +kernel)
    (sub13_43)

theorem cov13_11_10_8_6 : Cov q13 [11, 10, 8, 6] 74 43 6 :=
  cov_slice q13 (q13_43) _ _ _ _ 127 63 (by decide +kernel)
    (sub13_43)

theorem cov13_11_10_8_7 : Cov q13 [11, 10, 8, 7] 74 42 7 :=
  cov_slice q13 (q13_43) _ _ _ _ 190 144 (by decide +kernel)
    (sub13_43)

theorem cov13_11_10_8_8 : Cov q13 [11, 10, 8, 8] 74 41 8 :=
  cov_slice q13 (q13_43 ++ q13_44) _ _ _ _ 334 245 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_43 x) (sub13_44 x))

theorem cov13_11_10_8 : Cov q13 [11, 10, 8] 75 49 8 :=
  cov_split q13 _ 74 49 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_11_10_8_3
    · exact cov13_11_10_8_4
    · exact cov13_11_10_8_5
    · exact cov13_11_10_8_6
    · exact cov13_11_10_8_7
    · exact cov13_11_10_8_8)

theorem cov13_11_10_9_3 : Cov q13 [11, 10, 9, 3] 74 45 3 :=
  cov_slice q13 (q13_44) _ _ _ _ 179 1 (by decide +kernel)
    (sub13_44)

theorem cov13_11_10_9_4 : Cov q13 [11, 10, 9, 4] 74 44 4 :=
  cov_slice q13 (q13_44) _ _ _ _ 180 4 (by decide +kernel)
    (sub13_44)

theorem cov13_11_10_9_5 : Cov q13 [11, 10, 9, 5] 74 43 5 :=
  cov_slice q13 (q13_44) _ _ _ _ 184 20 (by decide +kernel)
    (sub13_44)

theorem cov13_11_10_9_6 : Cov q13 [11, 10, 9, 6] 74 42 6 :=
  cov_slice q13 (q13_44) _ _ _ _ 204 63 (by decide +kernel)
    (sub13_44)

theorem cov13_11_10_9_7 : Cov q13 [11, 10, 9, 7] 74 41 7 :=
  cov_slice q13 (q13_44) _ _ _ _ 267 131 (by decide +kernel)
    (sub13_44)

theorem cov13_11_10_9_8 : Cov q13 [11, 10, 9, 8] 74 40 8 :=
  cov_slice q13 (q13_44 ++ q13_45) _ _ _ _ 398 227 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_44 x) (sub13_45 x))

theorem cov13_11_10_9_9 : Cov q13 [11, 10, 9, 9] 74 39 9 :=
  cov_slice q13 (q13_45 ++ q13_46) _ _ _ _ 225 325 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_45 x) (sub13_46 x))

theorem cov13_11_10_9 : Cov q13 [11, 10, 9] 75 48 9 :=
  cov_split q13 _ 74 48 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_11_10_9_3
    · exact cov13_11_10_9_4
    · exact cov13_11_10_9_5
    · exact cov13_11_10_9_6
    · exact cov13_11_10_9_7
    · exact cov13_11_10_9_8
    · exact cov13_11_10_9_9)

theorem cov13_11_10_10_3 : Cov q13 [11, 10, 10, 3] 74 44 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_11_10_10_4 : Cov q13 [11, 10, 10, 4] 74 43 4 :=
  cov_slice q13 (q13_46) _ _ _ _ 150 4 (by decide +kernel)
    (sub13_46)

theorem cov13_11_10_10_5 : Cov q13 [11, 10, 10, 5] 74 42 5 :=
  cov_slice q13 (q13_46) _ _ _ _ 154 19 (by decide +kernel)
    (sub13_46)

theorem cov13_11_10_10_6 : Cov q13 [11, 10, 10, 6] 74 41 6 :=
  cov_slice q13 (q13_46) _ _ _ _ 173 56 (by decide +kernel)
    (sub13_46)

theorem cov13_11_10_10_7 : Cov q13 [11, 10, 10, 7] 74 40 7 :=
  cov_slice q13 (q13_46) _ _ _ _ 229 123 (by decide +kernel)
    (sub13_46)

theorem cov13_11_10_10_8 : Cov q13 [11, 10, 10, 8] 74 39 8 :=
  cov_slice q13 (q13_46 ++ q13_47) _ _ _ _ 352 206 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_46 x) (sub13_47 x))

theorem cov13_11_10_10_9 : Cov q13 [11, 10, 10, 9] 74 38 9 :=
  cov_slice q13 (q13_47 ++ q13_48) _ _ _ _ 158 290 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_47 x) (sub13_48 x))

theorem cov13_11_10_10_10 : Cov q13 [11, 10, 10, 10] 74 37 10 :=
  cov_slice q13 (q13_48 ++ q13_49) _ _ _ _ 48 360 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_48 x) (sub13_49 x))

theorem cov13_11_10_10 : Cov q13 [11, 10, 10] 75 47 10 :=
  cov_split q13 _ 74 47 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_11_10_10_3
    · exact cov13_11_10_10_4
    · exact cov13_11_10_10_5
    · exact cov13_11_10_10_6
    · exact cov13_11_10_10_7
    · exact cov13_11_10_10_8
    · exact cov13_11_10_10_9
    · exact cov13_11_10_10_10)

theorem cov13_11_10 : Cov q13 [11, 10] 76 57 10 :=
  cov_split q13 _ 75 57 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_11_10_3
    · exact cov13_11_10_4
    · exact cov13_11_10_5
    · exact cov13_11_10_6
    · exact cov13_11_10_7
    · exact cov13_11_10_8
    · exact cov13_11_10_9
    · exact cov13_11_10_10)

theorem cov13_11_11_3 : Cov q13 [11, 11, 3] 75 53 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_11_11_4 : Cov q13 [11, 11, 4] 75 52 4 :=
  cov_slice q13 (q13_49) _ _ _ _ 8 5 (by decide +kernel)
    (sub13_49)

theorem cov13_11_11_5 : Cov q13 [11, 11, 5] 75 51 5 :=
  cov_slice q13 (q13_49) _ _ _ _ 13 27 (by decide +kernel)
    (sub13_49)

theorem cov13_11_11_6 : Cov q13 [11, 11, 6] 75 50 6 :=
  cov_slice q13 (q13_49) _ _ _ _ 40 94 (by decide +kernel)
    (sub13_49)

theorem cov13_11_11_7 : Cov q13 [11, 11, 7] 75 49 7 :=
  cov_slice q13 (q13_49) _ _ _ _ 134 232 (by decide +kernel)
    (sub13_49)

theorem cov13_11_11_8_3 : Cov q13 [11, 11, 8, 3] 74 45 3 :=
  cov_slice q13 (q13_49) _ _ _ _ 366 1 (by decide +kernel)
    (sub13_49)

theorem cov13_11_11_8_4 : Cov q13 [11, 11, 8, 4] 74 44 4 :=
  cov_slice q13 (q13_49) _ _ _ _ 367 4 (by decide +kernel)
    (sub13_49)

theorem cov13_11_11_8_5 : Cov q13 [11, 11, 8, 5] 74 43 5 :=
  cov_slice q13 (q13_49) _ _ _ _ 371 20 (by decide +kernel)
    (sub13_49)

theorem cov13_11_11_8_6 : Cov q13 [11, 11, 8, 6] 74 42 6 :=
  cov_slice q13 (q13_49 ++ q13_50) _ _ _ _ 391 63 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_49 x) (sub13_50 x))

theorem cov13_11_11_8_7 : Cov q13 [11, 11, 8, 7] 74 41 7 :=
  cov_slice q13 (q13_50) _ _ _ _ 54 131 (by decide +kernel)
    (sub13_50)

theorem cov13_11_11_8_8 : Cov q13 [11, 11, 8, 8] 74 40 8 :=
  cov_slice q13 (q13_50 ++ q13_51) _ _ _ _ 185 227 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_50 x) (sub13_51 x))

theorem cov13_11_11_8 : Cov q13 [11, 11, 8] 75 48 8 :=
  cov_split q13 _ 74 48 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_11_11_8_3
    · exact cov13_11_11_8_4
    · exact cov13_11_11_8_5
    · exact cov13_11_11_8_6
    · exact cov13_11_11_8_7
    · exact cov13_11_11_8_8)

theorem cov13_11_11_9_3 : Cov q13 [11, 11, 9, 3] 74 44 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_11_11_9_4 : Cov q13 [11, 11, 9, 4] 74 43 4 :=
  cov_slice q13 (q13_51) _ _ _ _ 12 4 (by decide +kernel)
    (sub13_51)

theorem cov13_11_11_9_5 : Cov q13 [11, 11, 9, 5] 74 42 5 :=
  cov_slice q13 (q13_51) _ _ _ _ 16 19 (by decide +kernel)
    (sub13_51)

theorem cov13_11_11_9_6 : Cov q13 [11, 11, 9, 6] 74 41 6 :=
  cov_slice q13 (q13_51) _ _ _ _ 35 56 (by decide +kernel)
    (sub13_51)

theorem cov13_11_11_9_7 : Cov q13 [11, 11, 9, 7] 74 40 7 :=
  cov_slice q13 (q13_51) _ _ _ _ 91 123 (by decide +kernel)
    (sub13_51)

theorem cov13_11_11_9_8 : Cov q13 [11, 11, 9, 8] 74 39 8 :=
  cov_slice q13 (q13_51 ++ q13_52) _ _ _ _ 214 206 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_51 x) (sub13_52 x))

theorem cov13_11_11_9_9 : Cov q13 [11, 11, 9, 9] 74 38 9 :=
  cov_slice q13 (q13_52) _ _ _ _ 20 290 (by decide +kernel)
    (sub13_52)

theorem cov13_11_11_9 : Cov q13 [11, 11, 9] 75 47 9 :=
  cov_split q13 _ 74 47 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_11_11_9_3
    · exact cov13_11_11_9_4
    · exact cov13_11_11_9_5
    · exact cov13_11_11_9_6
    · exact cov13_11_11_9_7
    · exact cov13_11_11_9_8
    · exact cov13_11_11_9_9)

theorem cov13_11_11_10_3 : Cov q13 [11, 11, 10, 3] 74 43 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_11_11_10_4 : Cov q13 [11, 11, 10, 4] 74 42 4 :=
  cov_slice q13 (q13_52) _ _ _ _ 310 4 (by decide +kernel)
    (sub13_52)

theorem cov13_11_11_10_5 : Cov q13 [11, 11, 10, 5] 74 41 5 :=
  cov_slice q13 (q13_52) _ _ _ _ 314 18 (by decide +kernel)
    (sub13_52)

theorem cov13_11_11_10_6 : Cov q13 [11, 11, 10, 6] 74 40 6 :=
  cov_slice q13 (q13_52) _ _ _ _ 332 54 (by decide +kernel)
    (sub13_52)

theorem cov13_11_11_10_7 : Cov q13 [11, 11, 10, 7] 74 39 7 :=
  cov_slice q13 (q13_52 ++ q13_53) _ _ _ _ 386 114 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_52 x) (sub13_53 x))

theorem cov13_11_11_10_8 : Cov q13 [11, 11, 10, 8] 74 38 8 :=
  cov_slice q13 (q13_53) _ _ _ _ 100 188 (by decide +kernel)
    (sub13_53)

theorem cov13_11_11_10_9 : Cov q13 [11, 11, 10, 9] 74 37 9 :=
  cov_slice q13 (q13_53 ++ q13_54) _ _ _ _ 288 260 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_53 x) (sub13_54 x))

theorem cov13_11_11_10_10 : Cov q13 [11, 11, 10, 10] 74 36 10 :=
  cov_slice q13 (q13_54 ++ q13_55) _ _ _ _ 148 324 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_54 x) (sub13_55 x))

theorem cov13_11_11_10 : Cov q13 [11, 11, 10] 75 46 10 :=
  cov_split q13 _ 74 46 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_11_11_10_3
    · exact cov13_11_11_10_4
    · exact cov13_11_11_10_5
    · exact cov13_11_11_10_6
    · exact cov13_11_11_10_7
    · exact cov13_11_11_10_8
    · exact cov13_11_11_10_9
    · exact cov13_11_11_10_10)

theorem cov13_11_11_11_3 : Cov q13 [11, 11, 11, 3] 74 42 3 :=
  cov_slice q13 (q13_55) _ _ _ _ 72 1 (by decide +kernel)
    (sub13_55)

theorem cov13_11_11_11_4 : Cov q13 [11, 11, 11, 4] 74 41 4 :=
  cov_slice q13 (q13_55) _ _ _ _ 73 3 (by decide +kernel)
    (sub13_55)

theorem cov13_11_11_11_5 : Cov q13 [11, 11, 11, 5] 74 40 5 :=
  cov_slice q13 (q13_55) _ _ _ _ 76 18 (by decide +kernel)
    (sub13_55)

theorem cov13_11_11_11_6 : Cov q13 [11, 11, 11, 6] 74 39 6 :=
  cov_slice q13 (q13_55) _ _ _ _ 94 52 (by decide +kernel)
    (sub13_55)

theorem cov13_11_11_11_7 : Cov q13 [11, 11, 11, 7] 74 38 7 :=
  cov_slice q13 (q13_55) _ _ _ _ 146 104 (by decide +kernel)
    (sub13_55)

theorem cov13_11_11_11_8 : Cov q13 [11, 11, 11, 8] 74 37 8 :=
  cov_slice q13 (q13_55 ++ q13_56) _ _ _ _ 250 169 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_55 x) (sub13_56 x))

theorem cov13_11_11_11_9 : Cov q13 [11, 11, 11, 9] 74 36 9 :=
  cov_slice q13 (q13_56) _ _ _ _ 19 238 (by decide +kernel)
    (sub13_56)

theorem cov13_11_11_11_10 : Cov q13 [11, 11, 11, 10] 74 35 10 :=
  cov_slice q13 (q13_56 ++ q13_57) _ _ _ _ 257 283 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_56 x) (sub13_57 x))

theorem cov13_11_11_11_11 : Cov q13 [11, 11, 11, 11] 74 34 11 :=
  cov_slice q13 (q13_57 ++ q13_58) _ _ _ _ 140 315 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_57 x) (sub13_58 x))

theorem cov13_11_11_11 : Cov q13 [11, 11, 11] 75 45 11 :=
  cov_split q13 _ 74 45 11 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_11_11_11_3
    · exact cov13_11_11_11_4
    · exact cov13_11_11_11_5
    · exact cov13_11_11_11_6
    · exact cov13_11_11_11_7
    · exact cov13_11_11_11_8
    · exact cov13_11_11_11_9
    · exact cov13_11_11_11_10
    · exact cov13_11_11_11_11)

theorem cov13_11_11 : Cov q13 [11, 11] 76 56 11 :=
  cov_split q13 _ 75 56 11 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_11_11_3
    · exact cov13_11_11_4
    · exact cov13_11_11_5
    · exact cov13_11_11_6
    · exact cov13_11_11_7
    · exact cov13_11_11_8
    · exact cov13_11_11_9
    · exact cov13_11_11_10
    · exact cov13_11_11_11)

theorem cov13_11 : Cov q13 [11] 77 67 11 :=
  cov_split q13 _ 76 67 11 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_11_3
    · exact cov13_11_4
    · exact cov13_11_5
    · exact cov13_11_6
    · exact cov13_11_7
    · exact cov13_11_8
    · exact cov13_11_9
    · exact cov13_11_10
    · exact cov13_11_11)

theorem cov13_12_3 : Cov q13 [12, 3] 76 63 3 :=
  cov_slice q13 (q13_58) _ _ _ _ 55 1 (by decide +kernel)
    (sub13_58)

theorem cov13_12_4 : Cov q13 [12, 4] 76 62 4 :=
  cov_slice q13 (q13_58) _ _ _ _ 56 5 (by decide +kernel)
    (sub13_58)

theorem cov13_12_5 : Cov q13 [12, 5] 76 61 5 :=
  cov_slice q13 (q13_58) _ _ _ _ 61 37 (by decide +kernel)
    (sub13_58)

theorem cov13_12_6 : Cov q13 [12, 6] 76 60 6 :=
  cov_slice q13 (q13_58) _ _ _ _ 98 155 (by decide +kernel)
    (sub13_58)

theorem cov13_12_7_3 : Cov q13 [12, 7, 3] 75 56 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_12_7_4 : Cov q13 [12, 7, 4] 75 55 4 :=
  cov_slice q13 (q13_58) _ _ _ _ 253 5 (by decide +kernel)
    (sub13_58)

theorem cov13_12_7_5 : Cov q13 [12, 7, 5] 75 54 5 :=
  cov_slice q13 (q13_58) _ _ _ _ 258 30 (by decide +kernel)
    (sub13_58)

theorem cov13_12_7_6 : Cov q13 [12, 7, 6] 75 53 6 :=
  cov_slice q13 (q13_58) _ _ _ _ 288 108 (by decide +kernel)
    (sub13_58)

theorem cov13_12_7_7 : Cov q13 [12, 7, 7] 75 52 7 :=
  cov_slice q13 (q13_58 ++ q13_59) _ _ _ _ 396 282 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_58 x) (sub13_59 x))

theorem cov13_12_7 : Cov q13 [12, 7] 76 59 7 :=
  cov_split q13 _ 75 59 7 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl
    · exact cov13_12_7_3
    · exact cov13_12_7_4
    · exact cov13_12_7_5
    · exact cov13_12_7_6
    · exact cov13_12_7_7)

theorem cov13_12_8_3 : Cov q13 [12, 8, 3] 75 55 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_12_8_4 : Cov q13 [12, 8, 4] 75 54 4 :=
  cov_slice q13 (q13_59) _ _ _ _ 278 5 (by decide +kernel)
    (sub13_59)

theorem cov13_12_8_5 : Cov q13 [12, 8, 5] 75 53 5 :=
  cov_slice q13 (q13_59) _ _ _ _ 283 29 (by decide +kernel)
    (sub13_59)

theorem cov13_12_8_6 : Cov q13 [12, 8, 6] 75 52 6 :=
  cov_slice q13 (q13_59 ++ q13_60) _ _ _ _ 312 104 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_59 x) (sub13_60 x))

theorem cov13_12_8_7 : Cov q13 [12, 8, 7] 75 51 7 :=
  cov_slice q13 (q13_60) _ _ _ _ 16 265 (by decide +kernel)
    (sub13_60)

theorem cov13_12_8_8_3 : Cov q13 [12, 8, 8, 3] 74 47 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_12_8_8_4 : Cov q13 [12, 8, 8, 4] 74 46 4 :=
  cov_slice q13 (q13_60) _ _ _ _ 281 4 (by decide +kernel)
    (sub13_60)

theorem cov13_12_8_8_5 : Cov q13 [12, 8, 8, 5] 74 45 5 :=
  cov_slice q13 (q13_60) _ _ _ _ 285 22 (by decide +kernel)
    (sub13_60)

theorem cov13_12_8_8_6 : Cov q13 [12, 8, 8, 6] 74 44 6 :=
  cov_slice q13 (q13_60) _ _ _ _ 307 68 (by decide +kernel)
    (sub13_60)

theorem cov13_12_8_8_7 : Cov q13 [12, 8, 8, 7] 74 43 7 :=
  cov_slice q13 (q13_60 ++ q13_61) _ _ _ _ 375 153 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_60 x) (sub13_61 x))

theorem cov13_12_8_8_8 : Cov q13 [12, 8, 8, 8] 74 42 8 :=
  cov_slice q13 (q13_61) _ _ _ _ 128 271 (by decide +kernel)
    (sub13_61)

theorem cov13_12_8_8 : Cov q13 [12, 8, 8] 75 50 8 :=
  cov_split q13 _ 74 50 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_12_8_8_3
    · exact cov13_12_8_8_4
    · exact cov13_12_8_8_5
    · exact cov13_12_8_8_6
    · exact cov13_12_8_8_7
    · exact cov13_12_8_8_8)

theorem cov13_12_8 : Cov q13 [12, 8] 76 58 8 :=
  cov_split q13 _ 75 58 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_12_8_3
    · exact cov13_12_8_4
    · exact cov13_12_8_5
    · exact cov13_12_8_6
    · exact cov13_12_8_7
    · exact cov13_12_8_8)

theorem cov13_12_9_3 : Cov q13 [12, 9, 3] 75 54 3 :=
  cov_slice q13 (q13_61) _ _ _ _ 399 1 (by decide +kernel)
    (sub13_61)

theorem cov13_12_9_4 : Cov q13 [12, 9, 4] 75 53 4 :=
  cov_slice q13 (q13_62) _ _ _ _ 0 4 (by decide +kernel)
    (sub13_62)

theorem cov13_12_9_5 : Cov q13 [12, 9, 5] 75 52 5 :=
  cov_slice q13 (q13_62) _ _ _ _ 4 28 (by decide +kernel)
    (sub13_62)

theorem cov13_12_9_6 : Cov q13 [12, 9, 6] 75 51 6 :=
  cov_slice q13 (q13_62) _ _ _ _ 32 101 (by decide +kernel)
    (sub13_62)

theorem cov13_12_9_7 : Cov q13 [12, 9, 7] 75 50 7 :=
  cov_slice q13 (q13_62) _ _ _ _ 133 247 (by decide +kernel)
    (sub13_62)

theorem cov13_12_9_8_3 : Cov q13 [12, 9, 8, 3] 74 46 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_12_9_8_4 : Cov q13 [12, 9, 8, 4] 74 45 4 :=
  cov_slice q13 (q13_62) _ _ _ _ 380 4 (by decide +kernel)
    (sub13_62)

theorem cov13_12_9_8_5 : Cov q13 [12, 9, 8, 5] 74 44 5 :=
  cov_slice q13 (q13_62 ++ q13_63) _ _ _ _ 384 21 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_62 x) (sub13_63 x))

theorem cov13_12_9_8_6 : Cov q13 [12, 9, 8, 6] 74 43 6 :=
  cov_slice q13 (q13_63) _ _ _ _ 5 63 (by decide +kernel)
    (sub13_63)

theorem cov13_12_9_8_7 : Cov q13 [12, 9, 8, 7] 74 42 7 :=
  cov_slice q13 (q13_63) _ _ _ _ 68 144 (by decide +kernel)
    (sub13_63)

theorem cov13_12_9_8_8 : Cov q13 [12, 9, 8, 8] 74 41 8 :=
  cov_slice q13 (q13_63 ++ q13_64) _ _ _ _ 212 245 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_63 x) (sub13_64 x))

theorem cov13_12_9_8 : Cov q13 [12, 9, 8] 75 49 8 :=
  cov_split q13 _ 74 49 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_12_9_8_3
    · exact cov13_12_9_8_4
    · exact cov13_12_9_8_5
    · exact cov13_12_9_8_6
    · exact cov13_12_9_8_7
    · exact cov13_12_9_8_8)

theorem cov13_12_9_9_3 : Cov q13 [12, 9, 9, 3] 74 45 3 :=
  cov_slice q13 (q13_64) _ _ _ _ 57 1 (by decide +kernel)
    (sub13_64)

theorem cov13_12_9_9_4 : Cov q13 [12, 9, 9, 4] 74 44 4 :=
  cov_slice q13 (q13_64) _ _ _ _ 58 4 (by decide +kernel)
    (sub13_64)

theorem cov13_12_9_9_5 : Cov q13 [12, 9, 9, 5] 74 43 5 :=
  cov_slice q13 (q13_64) _ _ _ _ 62 20 (by decide +kernel)
    (sub13_64)

theorem cov13_12_9_9_6 : Cov q13 [12, 9, 9, 6] 74 42 6 :=
  cov_slice q13 (q13_64) _ _ _ _ 82 63 (by decide +kernel)
    (sub13_64)

theorem cov13_12_9_9_7 : Cov q13 [12, 9, 9, 7] 74 41 7 :=
  cov_slice q13 (q13_64) _ _ _ _ 145 131 (by decide +kernel)
    (sub13_64)

theorem cov13_12_9_9_8 : Cov q13 [12, 9, 9, 8] 74 40 8 :=
  cov_slice q13 (q13_64 ++ q13_65) _ _ _ _ 276 227 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_64 x) (sub13_65 x))

theorem cov13_12_9_9_9 : Cov q13 [12, 9, 9, 9] 74 39 9 :=
  cov_slice q13 (q13_65 ++ q13_66) _ _ _ _ 103 325 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_65 x) (sub13_66 x))

theorem cov13_12_9_9 : Cov q13 [12, 9, 9] 75 48 9 :=
  cov_split q13 _ 74 48 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_12_9_9_3
    · exact cov13_12_9_9_4
    · exact cov13_12_9_9_5
    · exact cov13_12_9_9_6
    · exact cov13_12_9_9_7
    · exact cov13_12_9_9_8
    · exact cov13_12_9_9_9)

theorem cov13_12_9 : Cov q13 [12, 9] 76 57 9 :=
  cov_split q13 _ 75 57 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_12_9_3
    · exact cov13_12_9_4
    · exact cov13_12_9_5
    · exact cov13_12_9_6
    · exact cov13_12_9_7
    · exact cov13_12_9_8
    · exact cov13_12_9_9)

theorem cov13_12_10_3 : Cov q13 [12, 10, 3] 75 53 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_12_10_4 : Cov q13 [12, 10, 4] 75 52 4 :=
  cov_slice q13 (q13_66) _ _ _ _ 28 5 (by decide +kernel)
    (sub13_66)

theorem cov13_12_10_5 : Cov q13 [12, 10, 5] 75 51 5 :=
  cov_slice q13 (q13_66) _ _ _ _ 33 27 (by decide +kernel)
    (sub13_66)

theorem cov13_12_10_6 : Cov q13 [12, 10, 6] 75 50 6 :=
  cov_slice q13 (q13_66) _ _ _ _ 60 94 (by decide +kernel)
    (sub13_66)

theorem cov13_12_10_7 : Cov q13 [12, 10, 7] 75 49 7 :=
  cov_slice q13 (q13_66) _ _ _ _ 154 232 (by decide +kernel)
    (sub13_66)

theorem cov13_12_10_8_3 : Cov q13 [12, 10, 8, 3] 74 45 3 :=
  cov_slice q13 (q13_66) _ _ _ _ 386 1 (by decide +kernel)
    (sub13_66)

theorem cov13_12_10_8_4 : Cov q13 [12, 10, 8, 4] 74 44 4 :=
  cov_slice q13 (q13_66) _ _ _ _ 387 4 (by decide +kernel)
    (sub13_66)

theorem cov13_12_10_8_5 : Cov q13 [12, 10, 8, 5] 74 43 5 :=
  cov_slice q13 (q13_66 ++ q13_67) _ _ _ _ 391 20 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_66 x) (sub13_67 x))

theorem cov13_12_10_8_6 : Cov q13 [12, 10, 8, 6] 74 42 6 :=
  cov_slice q13 (q13_67) _ _ _ _ 11 63 (by decide +kernel)
    (sub13_67)

theorem cov13_12_10_8_7 : Cov q13 [12, 10, 8, 7] 74 41 7 :=
  cov_slice q13 (q13_67) _ _ _ _ 74 131 (by decide +kernel)
    (sub13_67)

theorem cov13_12_10_8_8 : Cov q13 [12, 10, 8, 8] 74 40 8 :=
  cov_slice q13 (q13_67 ++ q13_68) _ _ _ _ 205 227 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_67 x) (sub13_68 x))

theorem cov13_12_10_8 : Cov q13 [12, 10, 8] 75 48 8 :=
  cov_split q13 _ 74 48 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_12_10_8_3
    · exact cov13_12_10_8_4
    · exact cov13_12_10_8_5
    · exact cov13_12_10_8_6
    · exact cov13_12_10_8_7
    · exact cov13_12_10_8_8)

theorem cov13_12_10_9_3 : Cov q13 [12, 10, 9, 3] 74 44 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_12_10_9_4 : Cov q13 [12, 10, 9, 4] 74 43 4 :=
  cov_slice q13 (q13_68) _ _ _ _ 32 4 (by decide +kernel)
    (sub13_68)

theorem cov13_12_10_9_5 : Cov q13 [12, 10, 9, 5] 74 42 5 :=
  cov_slice q13 (q13_68) _ _ _ _ 36 19 (by decide +kernel)
    (sub13_68)

theorem cov13_12_10_9_6 : Cov q13 [12, 10, 9, 6] 74 41 6 :=
  cov_slice q13 (q13_68) _ _ _ _ 55 56 (by decide +kernel)
    (sub13_68)

theorem cov13_12_10_9_7 : Cov q13 [12, 10, 9, 7] 74 40 7 :=
  cov_slice q13 (q13_68) _ _ _ _ 111 123 (by decide +kernel)
    (sub13_68)

theorem cov13_12_10_9_8 : Cov q13 [12, 10, 9, 8] 74 39 8 :=
  cov_slice q13 (q13_68 ++ q13_69) _ _ _ _ 234 206 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_68 x) (sub13_69 x))

theorem cov13_12_10_9_9 : Cov q13 [12, 10, 9, 9] 74 38 9 :=
  cov_slice q13 (q13_69) _ _ _ _ 40 290 (by decide +kernel)
    (sub13_69)

theorem cov13_12_10_9 : Cov q13 [12, 10, 9] 75 47 9 :=
  cov_split q13 _ 74 47 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_12_10_9_3
    · exact cov13_12_10_9_4
    · exact cov13_12_10_9_5
    · exact cov13_12_10_9_6
    · exact cov13_12_10_9_7
    · exact cov13_12_10_9_8
    · exact cov13_12_10_9_9)

theorem cov13_12_10_10_3 : Cov q13 [12, 10, 10, 3] 74 43 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_12_10_10_4 : Cov q13 [12, 10, 10, 4] 74 42 4 :=
  cov_slice q13 (q13_69) _ _ _ _ 330 4 (by decide +kernel)
    (sub13_69)

theorem cov13_12_10_10_5 : Cov q13 [12, 10, 10, 5] 74 41 5 :=
  cov_slice q13 (q13_69) _ _ _ _ 334 18 (by decide +kernel)
    (sub13_69)

theorem cov13_12_10_10_6 : Cov q13 [12, 10, 10, 6] 74 40 6 :=
  cov_slice q13 (q13_69 ++ q13_70) _ _ _ _ 352 54 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_69 x) (sub13_70 x))

theorem cov13_12_10_10_7 : Cov q13 [12, 10, 10, 7] 74 39 7 :=
  cov_slice q13 (q13_70) _ _ _ _ 6 114 (by decide +kernel)
    (sub13_70)

theorem cov13_12_10_10_8 : Cov q13 [12, 10, 10, 8] 74 38 8 :=
  cov_slice q13 (q13_70) _ _ _ _ 120 188 (by decide +kernel)
    (sub13_70)

theorem cov13_12_10_10_9 : Cov q13 [12, 10, 10, 9] 74 37 9 :=
  cov_slice q13 (q13_70 ++ q13_71) _ _ _ _ 308 260 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_70 x) (sub13_71 x))

theorem cov13_12_10_10_10 : Cov q13 [12, 10, 10, 10] 74 36 10 :=
  cov_slice q13 (q13_71 ++ q13_72) _ _ _ _ 168 324 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_71 x) (sub13_72 x))

theorem cov13_12_10_10 : Cov q13 [12, 10, 10] 75 46 10 :=
  cov_split q13 _ 74 46 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_12_10_10_3
    · exact cov13_12_10_10_4
    · exact cov13_12_10_10_5
    · exact cov13_12_10_10_6
    · exact cov13_12_10_10_7
    · exact cov13_12_10_10_8
    · exact cov13_12_10_10_9
    · exact cov13_12_10_10_10)

theorem cov13_12_10 : Cov q13 [12, 10] 76 56 10 :=
  cov_split q13 _ 75 56 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_12_10_3
    · exact cov13_12_10_4
    · exact cov13_12_10_5
    · exact cov13_12_10_6
    · exact cov13_12_10_7
    · exact cov13_12_10_8
    · exact cov13_12_10_9
    · exact cov13_12_10_10)

theorem cov13_12_11_3 : Cov q13 [12, 11, 3] 75 52 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_12_11_4 : Cov q13 [12, 11, 4] 75 51 4 :=
  cov_slice q13 (q13_72) _ _ _ _ 92 5 (by decide +kernel)
    (sub13_72)

theorem cov13_12_11_5 : Cov q13 [12, 11, 5] 75 50 5 :=
  cov_slice q13 (q13_72) _ _ _ _ 97 26 (by decide +kernel)
    (sub13_72)

theorem cov13_12_11_6 : Cov q13 [12, 11, 6] 75 49 6 :=
  cov_slice q13 (q13_72) _ _ _ _ 123 88 (by decide +kernel)
    (sub13_72)

theorem cov13_12_11_7 : Cov q13 [12, 11, 7] 75 48 7 :=
  cov_slice q13 (q13_72 ++ q13_73) _ _ _ _ 211 219 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_72 x) (sub13_73 x))

theorem cov13_12_11_8_3 : Cov q13 [12, 11, 8, 3] 74 44 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_12_11_8_4 : Cov q13 [12, 11, 8, 4] 74 43 4 :=
  cov_slice q13 (q13_73) _ _ _ _ 30 4 (by decide +kernel)
    (sub13_73)

theorem cov13_12_11_8_5 : Cov q13 [12, 11, 8, 5] 74 42 5 :=
  cov_slice q13 (q13_73) _ _ _ _ 34 19 (by decide +kernel)
    (sub13_73)

theorem cov13_12_11_8_6 : Cov q13 [12, 11, 8, 6] 74 41 6 :=
  cov_slice q13 (q13_73) _ _ _ _ 53 56 (by decide +kernel)
    (sub13_73)

theorem cov13_12_11_8_7 : Cov q13 [12, 11, 8, 7] 74 40 7 :=
  cov_slice q13 (q13_73) _ _ _ _ 109 123 (by decide +kernel)
    (sub13_73)

theorem cov13_12_11_8_8 : Cov q13 [12, 11, 8, 8] 74 39 8 :=
  cov_slice q13 (q13_73 ++ q13_74) _ _ _ _ 232 206 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_73 x) (sub13_74 x))

theorem cov13_12_11_8 : Cov q13 [12, 11, 8] 75 47 8 :=
  cov_split q13 _ 74 47 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_12_11_8_3
    · exact cov13_12_11_8_4
    · exact cov13_12_11_8_5
    · exact cov13_12_11_8_6
    · exact cov13_12_11_8_7
    · exact cov13_12_11_8_8)

theorem cov13_12_11_9_3 : Cov q13 [12, 11, 9, 3] 74 43 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_12_11_9_4 : Cov q13 [12, 11, 9, 4] 74 42 4 :=
  cov_slice q13 (q13_74) _ _ _ _ 38 4 (by decide +kernel)
    (sub13_74)

theorem cov13_12_11_9_5 : Cov q13 [12, 11, 9, 5] 74 41 5 :=
  cov_slice q13 (q13_74) _ _ _ _ 42 18 (by decide +kernel)
    (sub13_74)

theorem cov13_12_11_9_6 : Cov q13 [12, 11, 9, 6] 74 40 6 :=
  cov_slice q13 (q13_74) _ _ _ _ 60 54 (by decide +kernel)
    (sub13_74)

theorem cov13_12_11_9_7 : Cov q13 [12, 11, 9, 7] 74 39 7 :=
  cov_slice q13 (q13_74) _ _ _ _ 114 114 (by decide +kernel)
    (sub13_74)

theorem cov13_12_11_9_8 : Cov q13 [12, 11, 9, 8] 74 38 8 :=
  cov_slice q13 (q13_74 ++ q13_75) _ _ _ _ 228 188 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_74 x) (sub13_75 x))

theorem cov13_12_11_9_9 : Cov q13 [12, 11, 9, 9] 74 37 9 :=
  cov_slice q13 (q13_75) _ _ _ _ 16 260 (by decide +kernel)
    (sub13_75)

theorem cov13_12_11_9 : Cov q13 [12, 11, 9] 75 46 9 :=
  cov_split q13 _ 74 46 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_12_11_9_3
    · exact cov13_12_11_9_4
    · exact cov13_12_11_9_5
    · exact cov13_12_11_9_6
    · exact cov13_12_11_9_7
    · exact cov13_12_11_9_8
    · exact cov13_12_11_9_9)

theorem cov13_12_11_10_3 : Cov q13 [12, 11, 10, 3] 74 42 3 :=
  cov_slice q13 (q13_75) _ _ _ _ 276 1 (by decide +kernel)
    (sub13_75)

theorem cov13_12_11_10_4 : Cov q13 [12, 11, 10, 4] 74 41 4 :=
  cov_slice q13 (q13_75) _ _ _ _ 277 3 (by decide +kernel)
    (sub13_75)

theorem cov13_12_11_10_5 : Cov q13 [12, 11, 10, 5] 74 40 5 :=
  cov_slice q13 (q13_75) _ _ _ _ 280 18 (by decide +kernel)
    (sub13_75)

theorem cov13_12_11_10_6 : Cov q13 [12, 11, 10, 6] 74 39 6 :=
  cov_slice q13 (q13_75) _ _ _ _ 298 52 (by decide +kernel)
    (sub13_75)

theorem cov13_12_11_10_7 : Cov q13 [12, 11, 10, 7] 74 38 7 :=
  cov_slice q13 (q13_75 ++ q13_76) _ _ _ _ 350 104 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_75 x) (sub13_76 x))

theorem cov13_12_11_10_8 : Cov q13 [12, 11, 10, 8] 74 37 8 :=
  cov_slice q13 (q13_76) _ _ _ _ 54 169 (by decide +kernel)
    (sub13_76)

theorem cov13_12_11_10_9 : Cov q13 [12, 11, 10, 9] 74 36 9 :=
  cov_slice q13 (q13_76 ++ q13_77) _ _ _ _ 223 238 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_76 x) (sub13_77 x))

theorem cov13_12_11_10_10 : Cov q13 [12, 11, 10, 10] 74 35 10 :=
  cov_slice q13 (q13_77) _ _ _ _ 61 283 (by decide +kernel)
    (sub13_77)

theorem cov13_12_11_10 : Cov q13 [12, 11, 10] 75 45 10 :=
  cov_split q13 _ 74 45 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_12_11_10_3
    · exact cov13_12_11_10_4
    · exact cov13_12_11_10_5
    · exact cov13_12_11_10_6
    · exact cov13_12_11_10_7
    · exact cov13_12_11_10_8
    · exact cov13_12_11_10_9
    · exact cov13_12_11_10_10)

theorem cov13_12_11_11_3 : Cov q13 [12, 11, 11, 3] 74 41 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_12_11_11_4 : Cov q13 [12, 11, 11, 4] 74 40 4 :=
  cov_slice q13 (q13_77) _ _ _ _ 344 4 (by decide +kernel)
    (sub13_77)

theorem cov13_12_11_11_5 : Cov q13 [12, 11, 11, 5] 74 39 5 :=
  cov_slice q13 (q13_77) _ _ _ _ 348 17 (by decide +kernel)
    (sub13_77)

theorem cov13_12_11_11_6 : Cov q13 [12, 11, 11, 6] 74 38 6 :=
  cov_slice q13 (q13_77 ++ q13_78) _ _ _ _ 365 47 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_77 x) (sub13_78 x))

theorem cov13_12_11_11_7 : Cov q13 [12, 11, 11, 7] 74 37 7 :=
  cov_slice q13 (q13_78) _ _ _ _ 12 96 (by decide +kernel)
    (sub13_78)

theorem cov13_12_11_11_8 : Cov q13 [12, 11, 11, 8] 74 36 8 :=
  cov_slice q13 (q13_78) _ _ _ _ 108 157 (by decide +kernel)
    (sub13_78)

theorem cov13_12_11_11_9 : Cov q13 [12, 11, 11, 9] 74 35 9 :=
  cov_slice q13 (q13_78 ++ q13_79) _ _ _ _ 265 209 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_78 x) (sub13_79 x))

theorem cov13_12_11_11_10 : Cov q13 [12, 11, 11, 10] 74 34 10 :=
  cov_slice q13 (q13_79) _ _ _ _ 74 253 (by decide +kernel)
    (sub13_79)

theorem cov13_12_11_11_11 : Cov q13 [12, 11, 11, 11] 74 33 11 :=
  cov_slice q13 (q13_79 ++ q13_80) _ _ _ _ 327 276 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_79 x) (sub13_80 x))

theorem cov13_12_11_11 : Cov q13 [12, 11, 11] 75 44 11 :=
  cov_split q13 _ 74 44 11 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_12_11_11_3
    · exact cov13_12_11_11_4
    · exact cov13_12_11_11_5
    · exact cov13_12_11_11_6
    · exact cov13_12_11_11_7
    · exact cov13_12_11_11_8
    · exact cov13_12_11_11_9
    · exact cov13_12_11_11_10
    · exact cov13_12_11_11_11)

theorem cov13_12_11 : Cov q13 [12, 11] 76 55 11 :=
  cov_split q13 _ 75 55 11 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_12_11_3
    · exact cov13_12_11_4
    · exact cov13_12_11_5
    · exact cov13_12_11_6
    · exact cov13_12_11_7
    · exact cov13_12_11_8
    · exact cov13_12_11_9
    · exact cov13_12_11_10
    · exact cov13_12_11_11)

theorem cov13_12_12_3 : Cov q13 [12, 12, 3] 75 51 3 :=
  cov_slice q13 (q13_80) _ _ _ _ 203 1 (by decide +kernel)
    (sub13_80)

theorem cov13_12_12_4 : Cov q13 [12, 12, 4] 75 50 4 :=
  cov_slice q13 (q13_80) _ _ _ _ 204 4 (by decide +kernel)
    (sub13_80)

theorem cov13_12_12_5 : Cov q13 [12, 12, 5] 75 49 5 :=
  cov_slice q13 (q13_80) _ _ _ _ 208 25 (by decide +kernel)
    (sub13_80)

theorem cov13_12_12_6 : Cov q13 [12, 12, 6] 75 48 6 :=
  cov_slice q13 (q13_80) _ _ _ _ 233 88 (by decide +kernel)
    (sub13_80)

theorem cov13_12_12_7 : Cov q13 [12, 12, 7] 75 47 7 :=
  cov_slice q13 (q13_80 ++ q13_81) _ _ _ _ 321 202 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_80 x) (sub13_81 x))

theorem cov13_12_12_8 : Cov q13 [12, 12, 8] 75 46 8 :=
  cov_slice q13 (q13_81 ++ q13_82) _ _ _ _ 123 378 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_81 x) (sub13_82 x))

theorem cov13_12_12_9_3 : Cov q13 [12, 12, 9, 3] 74 42 3 :=
  cov_slice q13 (q13_82) _ _ _ _ 101 1 (by decide +kernel)
    (sub13_82)

theorem cov13_12_12_9_4 : Cov q13 [12, 12, 9, 4] 74 41 4 :=
  cov_slice q13 (q13_82) _ _ _ _ 102 3 (by decide +kernel)
    (sub13_82)

theorem cov13_12_12_9_5 : Cov q13 [12, 12, 9, 5] 74 40 5 :=
  cov_slice q13 (q13_82) _ _ _ _ 105 18 (by decide +kernel)
    (sub13_82)

theorem cov13_12_12_9_6 : Cov q13 [12, 12, 9, 6] 74 39 6 :=
  cov_slice q13 (q13_82) _ _ _ _ 123 52 (by decide +kernel)
    (sub13_82)

theorem cov13_12_12_9_7 : Cov q13 [12, 12, 9, 7] 74 38 7 :=
  cov_slice q13 (q13_82) _ _ _ _ 175 104 (by decide +kernel)
    (sub13_82)

theorem cov13_12_12_9_8 : Cov q13 [12, 12, 9, 8] 74 37 8 :=
  cov_slice q13 (q13_82 ++ q13_83) _ _ _ _ 279 169 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_82 x) (sub13_83 x))

theorem cov13_12_12_9_9 : Cov q13 [12, 12, 9, 9] 74 36 9 :=
  cov_slice q13 (q13_83) _ _ _ _ 48 238 (by decide +kernel)
    (sub13_83)

theorem cov13_12_12_9 : Cov q13 [12, 12, 9] 75 45 9 :=
  cov_split q13 _ 74 45 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_12_12_9_3
    · exact cov13_12_12_9_4
    · exact cov13_12_12_9_5
    · exact cov13_12_12_9_6
    · exact cov13_12_12_9_7
    · exact cov13_12_12_9_8
    · exact cov13_12_12_9_9)

theorem cov13_12_12_10_3 : Cov q13 [12, 12, 10, 3] 74 41 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_12_12_10_4 : Cov q13 [12, 12, 10, 4] 74 40 4 :=
  cov_slice q13 (q13_83) _ _ _ _ 286 4 (by decide +kernel)
    (sub13_83)

theorem cov13_12_12_10_5 : Cov q13 [12, 12, 10, 5] 74 39 5 :=
  cov_slice q13 (q13_83) _ _ _ _ 290 17 (by decide +kernel)
    (sub13_83)

theorem cov13_12_12_10_6 : Cov q13 [12, 12, 10, 6] 74 38 6 :=
  cov_slice q13 (q13_83) _ _ _ _ 307 47 (by decide +kernel)
    (sub13_83)

theorem cov13_12_12_10_7 : Cov q13 [12, 12, 10, 7] 74 37 7 :=
  cov_slice q13 (q13_83 ++ q13_84) _ _ _ _ 354 96 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_83 x) (sub13_84 x))

theorem cov13_12_12_10_8 : Cov q13 [12, 12, 10, 8] 74 36 8 :=
  cov_slice q13 (q13_84) _ _ _ _ 50 157 (by decide +kernel)
    (sub13_84)

theorem cov13_12_12_10_9 : Cov q13 [12, 12, 10, 9] 74 35 9 :=
  cov_slice q13 (q13_84 ++ q13_85) _ _ _ _ 207 209 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_84 x) (sub13_85 x))

theorem cov13_12_12_10_10 : Cov q13 [12, 12, 10, 10] 74 34 10 :=
  cov_slice q13 (q13_85) _ _ _ _ 16 253 (by decide +kernel)
    (sub13_85)

theorem cov13_12_12_10 : Cov q13 [12, 12, 10] 75 44 10 :=
  cov_split q13 _ 74 44 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_12_12_10_3
    · exact cov13_12_12_10_4
    · exact cov13_12_12_10_5
    · exact cov13_12_12_10_6
    · exact cov13_12_12_10_7
    · exact cov13_12_12_10_8
    · exact cov13_12_12_10_9
    · exact cov13_12_12_10_10)

theorem cov13_12_12_11_3 : Cov q13 [12, 12, 11, 3] 74 40 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_12_12_11_4 : Cov q13 [12, 12, 11, 4] 74 39 4 :=
  cov_slice q13 (q13_85) _ _ _ _ 269 4 (by decide +kernel)
    (sub13_85)

theorem cov13_12_12_11_5 : Cov q13 [12, 12, 11, 5] 74 38 5 :=
  cov_slice q13 (q13_85) _ _ _ _ 273 16 (by decide +kernel)
    (sub13_85)

theorem cov13_12_12_11_6 : Cov q13 [12, 12, 11, 6] 74 37 6 :=
  cov_slice q13 (q13_85) _ _ _ _ 289 43 (by decide +kernel)
    (sub13_85)

theorem cov13_12_12_11_7 : Cov q13 [12, 12, 11, 7] 74 36 7 :=
  cov_slice q13 (q13_85 ++ q13_86) _ _ _ _ 332 90 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_85 x) (sub13_86 x))

theorem cov13_12_12_11_8 : Cov q13 [12, 12, 11, 8] 74 35 8 :=
  cov_slice q13 (q13_86) _ _ _ _ 22 140 (by decide +kernel)
    (sub13_86)

theorem cov13_12_12_11_9 : Cov q13 [12, 12, 11, 9] 74 34 9 :=
  cov_slice q13 (q13_86) _ _ _ _ 162 187 (by decide +kernel)
    (sub13_86)

theorem cov13_12_12_11_10 : Cov q13 [12, 12, 11, 10] 74 33 10 :=
  cov_slice q13 (q13_86 ++ q13_87) _ _ _ _ 349 223 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_86 x) (sub13_87 x))

theorem cov13_12_12_11_11 : Cov q13 [12, 12, 11, 11] 74 32 11 :=
  cov_slice q13 (q13_87 ++ q13_88) _ _ _ _ 172 241 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_87 x) (sub13_88 x))

theorem cov13_12_12_11 : Cov q13 [12, 12, 11] 75 43 11 :=
  cov_split q13 _ 74 43 11 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_12_12_11_3
    · exact cov13_12_12_11_4
    · exact cov13_12_12_11_5
    · exact cov13_12_12_11_6
    · exact cov13_12_12_11_7
    · exact cov13_12_12_11_8
    · exact cov13_12_12_11_9
    · exact cov13_12_12_11_10
    · exact cov13_12_12_11_11)

theorem cov13_12_12_12_3 : Cov q13 [12, 12, 12, 3] 74 39 3 :=
  cov_slice q13 (q13_88) _ _ _ _ 13 1 (by decide +kernel)
    (sub13_88)

theorem cov13_12_12_12_4 : Cov q13 [12, 12, 12, 4] 74 38 4 :=
  cov_slice q13 (q13_88) _ _ _ _ 14 3 (by decide +kernel)
    (sub13_88)

theorem cov13_12_12_12_5 : Cov q13 [12, 12, 12, 5] 74 37 5 :=
  cov_slice q13 (q13_88) _ _ _ _ 17 15 (by decide +kernel)
    (sub13_88)

theorem cov13_12_12_12_6 : Cov q13 [12, 12, 12, 6] 74 36 6 :=
  cov_slice q13 (q13_88) _ _ _ _ 32 44 (by decide +kernel)
    (sub13_88)

theorem cov13_12_12_12_7 : Cov q13 [12, 12, 12, 7] 74 35 7 :=
  cov_slice q13 (q13_88) _ _ _ _ 76 81 (by decide +kernel)
    (sub13_88)

theorem cov13_12_12_12_8 : Cov q13 [12, 12, 12, 8] 74 34 8 :=
  cov_slice q13 (q13_88) _ _ _ _ 157 127 (by decide +kernel)
    (sub13_88)

theorem cov13_12_12_12_9 : Cov q13 [12, 12, 12, 9] 74 33 9 :=
  cov_slice q13 (q13_88 ++ q13_89) _ _ _ _ 284 169 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_88 x) (sub13_89 x))

theorem cov13_12_12_12_10 : Cov q13 [12, 12, 12, 10] 74 32 10 :=
  cov_slice q13 (q13_89) _ _ _ _ 53 196 (by decide +kernel)
    (sub13_89)

theorem cov13_12_12_12_11 : Cov q13 [12, 12, 12, 11] 74 31 11 :=
  cov_slice q13 (q13_89 ++ q13_90) _ _ _ _ 249 209 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_89 x) (sub13_90 x))

theorem cov13_12_12_12_12 : Cov q13 [12, 12, 12, 12] 74 30 12 :=
  cov_slice q13 (q13_90) _ _ _ _ 58 213 (by decide +kernel)
    (sub13_90)

theorem cov13_12_12_12 : Cov q13 [12, 12, 12] 75 42 12 :=
  cov_split q13 _ 74 42 12 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k
        = 12) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_12_12_12_3
    · exact cov13_12_12_12_4
    · exact cov13_12_12_12_5
    · exact cov13_12_12_12_6
    · exact cov13_12_12_12_7
    · exact cov13_12_12_12_8
    · exact cov13_12_12_12_9
    · exact cov13_12_12_12_10
    · exact cov13_12_12_12_11
    · exact cov13_12_12_12_12)

theorem cov13_12_12 : Cov q13 [12, 12] 76 54 12 :=
  cov_split q13 _ 75 54 12 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k
        = 12) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_12_12_3
    · exact cov13_12_12_4
    · exact cov13_12_12_5
    · exact cov13_12_12_6
    · exact cov13_12_12_7
    · exact cov13_12_12_8
    · exact cov13_12_12_9
    · exact cov13_12_12_10
    · exact cov13_12_12_11
    · exact cov13_12_12_12)

theorem cov13_12 : Cov q13 [12] 77 66 12 :=
  cov_split q13 _ 76 66 12 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k
        = 12) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_12_3
    · exact cov13_12_4
    · exact cov13_12_5
    · exact cov13_12_6
    · exact cov13_12_7
    · exact cov13_12_8
    · exact cov13_12_9
    · exact cov13_12_10
    · exact cov13_12_11
    · exact cov13_12_12)

theorem cov13_13_3 : Cov q13 [13, 3] 76 62 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_4 : Cov q13 [13, 4] 76 61 4 :=
  cov_slice q13 (q13_90) _ _ _ _ 271 5 (by decide +kernel)
    (sub13_90)

theorem cov13_13_5 : Cov q13 [13, 5] 76 60 5 :=
  cov_slice q13 (q13_90) _ _ _ _ 276 37 (by decide +kernel)
    (sub13_90)

theorem cov13_13_6 : Cov q13 [13, 6] 76 59 6 :=
  cov_slice q13 (q13_90 ++ q13_91) _ _ _ _ 313 143 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_90 x) (sub13_91 x))

theorem cov13_13_7_3 : Cov q13 [13, 7, 3] 75 55 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_7_4 : Cov q13 [13, 7, 4] 75 54 4 :=
  cov_slice q13 (q13_91) _ _ _ _ 56 5 (by decide +kernel)
    (sub13_91)

theorem cov13_13_7_5 : Cov q13 [13, 7, 5] 75 53 5 :=
  cov_slice q13 (q13_91) _ _ _ _ 61 29 (by decide +kernel)
    (sub13_91)

theorem cov13_13_7_6 : Cov q13 [13, 7, 6] 75 52 6 :=
  cov_slice q13 (q13_91) _ _ _ _ 90 104 (by decide +kernel)
    (sub13_91)

theorem cov13_13_7_7 : Cov q13 [13, 7, 7] 75 51 7 :=
  cov_slice q13 (q13_91 ++ q13_92) _ _ _ _ 194 265 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_91 x) (sub13_92 x))

theorem cov13_13_7 : Cov q13 [13, 7] 76 58 7 :=
  cov_split q13 _ 75 58 7 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_7_3
    · exact cov13_13_7_4
    · exact cov13_13_7_5
    · exact cov13_13_7_6
    · exact cov13_13_7_7)

theorem cov13_13_8_3 : Cov q13 [13, 8, 3] 75 54 3 :=
  cov_slice q13 (q13_92) _ _ _ _ 59 1 (by decide +kernel)
    (sub13_92)

theorem cov13_13_8_4 : Cov q13 [13, 8, 4] 75 53 4 :=
  cov_slice q13 (q13_92) _ _ _ _ 60 4 (by decide +kernel)
    (sub13_92)

theorem cov13_13_8_5 : Cov q13 [13, 8, 5] 75 52 5 :=
  cov_slice q13 (q13_92) _ _ _ _ 64 28 (by decide +kernel)
    (sub13_92)

theorem cov13_13_8_6 : Cov q13 [13, 8, 6] 75 51 6 :=
  cov_slice q13 (q13_92) _ _ _ _ 92 101 (by decide +kernel)
    (sub13_92)

theorem cov13_13_8_7 : Cov q13 [13, 8, 7] 75 50 7 :=
  cov_slice q13 (q13_92 ++ q13_93) _ _ _ _ 193 247 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_92 x) (sub13_93 x))

theorem cov13_13_8_8_3 : Cov q13 [13, 8, 8, 3] 74 46 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_8_8_4 : Cov q13 [13, 8, 8, 4] 74 45 4 :=
  cov_slice q13 (q13_93) _ _ _ _ 40 4 (by decide +kernel)
    (sub13_93)

theorem cov13_13_8_8_5 : Cov q13 [13, 8, 8, 5] 74 44 5 :=
  cov_slice q13 (q13_93) _ _ _ _ 44 21 (by decide +kernel)
    (sub13_93)

theorem cov13_13_8_8_6 : Cov q13 [13, 8, 8, 6] 74 43 6 :=
  cov_slice q13 (q13_93) _ _ _ _ 65 63 (by decide +kernel)
    (sub13_93)

theorem cov13_13_8_8_7 : Cov q13 [13, 8, 8, 7] 74 42 7 :=
  cov_slice q13 (q13_93) _ _ _ _ 128 144 (by decide +kernel)
    (sub13_93)

theorem cov13_13_8_8_8 : Cov q13 [13, 8, 8, 8] 74 41 8 :=
  cov_slice q13 (q13_93 ++ q13_94) _ _ _ _ 272 245 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_93 x) (sub13_94 x))

theorem cov13_13_8_8 : Cov q13 [13, 8, 8] 75 49 8 :=
  cov_split q13 _ 74 49 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_13_8_8_3
    · exact cov13_13_8_8_4
    · exact cov13_13_8_8_5
    · exact cov13_13_8_8_6
    · exact cov13_13_8_8_7
    · exact cov13_13_8_8_8)

theorem cov13_13_8 : Cov q13 [13, 8] 76 57 8 :=
  cov_split q13 _ 75 57 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_13_8_3
    · exact cov13_13_8_4
    · exact cov13_13_8_5
    · exact cov13_13_8_6
    · exact cov13_13_8_7
    · exact cov13_13_8_8)

theorem cov13_13_9_3 : Cov q13 [13, 9, 3] 75 53 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_9_4 : Cov q13 [13, 9, 4] 75 52 4 :=
  cov_slice q13 (q13_94) _ _ _ _ 117 5 (by decide +kernel)
    (sub13_94)

theorem cov13_13_9_5 : Cov q13 [13, 9, 5] 75 51 5 :=
  cov_slice q13 (q13_94) _ _ _ _ 122 27 (by decide +kernel)
    (sub13_94)

theorem cov13_13_9_6 : Cov q13 [13, 9, 6] 75 50 6 :=
  cov_slice q13 (q13_94) _ _ _ _ 149 94 (by decide +kernel)
    (sub13_94)

theorem cov13_13_9_7 : Cov q13 [13, 9, 7] 75 49 7 :=
  cov_slice q13 (q13_94 ++ q13_95) _ _ _ _ 243 232 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_94 x) (sub13_95 x))

theorem cov13_13_9_8_3 : Cov q13 [13, 9, 8, 3] 74 45 3 :=
  cov_slice q13 (q13_95) _ _ _ _ 75 1 (by decide +kernel)
    (sub13_95)

theorem cov13_13_9_8_4 : Cov q13 [13, 9, 8, 4] 74 44 4 :=
  cov_slice q13 (q13_95) _ _ _ _ 76 4 (by decide +kernel)
    (sub13_95)

theorem cov13_13_9_8_5 : Cov q13 [13, 9, 8, 5] 74 43 5 :=
  cov_slice q13 (q13_95) _ _ _ _ 80 20 (by decide +kernel)
    (sub13_95)

theorem cov13_13_9_8_6 : Cov q13 [13, 9, 8, 6] 74 42 6 :=
  cov_slice q13 (q13_95) _ _ _ _ 100 63 (by decide +kernel)
    (sub13_95)

theorem cov13_13_9_8_7 : Cov q13 [13, 9, 8, 7] 74 41 7 :=
  cov_slice q13 (q13_95) _ _ _ _ 163 131 (by decide +kernel)
    (sub13_95)

theorem cov13_13_9_8_8 : Cov q13 [13, 9, 8, 8] 74 40 8 :=
  cov_slice q13 (q13_95 ++ q13_96) _ _ _ _ 294 227 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_95 x) (sub13_96 x))

theorem cov13_13_9_8 : Cov q13 [13, 9, 8] 75 48 8 :=
  cov_split q13 _ 74 48 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_13_9_8_3
    · exact cov13_13_9_8_4
    · exact cov13_13_9_8_5
    · exact cov13_13_9_8_6
    · exact cov13_13_9_8_7
    · exact cov13_13_9_8_8)

theorem cov13_13_9_9_3 : Cov q13 [13, 9, 9, 3] 74 44 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_9_9_4 : Cov q13 [13, 9, 9, 4] 74 43 4 :=
  cov_slice q13 (q13_96) _ _ _ _ 121 4 (by decide +kernel)
    (sub13_96)

theorem cov13_13_9_9_5 : Cov q13 [13, 9, 9, 5] 74 42 5 :=
  cov_slice q13 (q13_96) _ _ _ _ 125 19 (by decide +kernel)
    (sub13_96)

theorem cov13_13_9_9_6 : Cov q13 [13, 9, 9, 6] 74 41 6 :=
  cov_slice q13 (q13_96) _ _ _ _ 144 56 (by decide +kernel)
    (sub13_96)

theorem cov13_13_9_9_7 : Cov q13 [13, 9, 9, 7] 74 40 7 :=
  cov_slice q13 (q13_96) _ _ _ _ 200 123 (by decide +kernel)
    (sub13_96)

theorem cov13_13_9_9_8 : Cov q13 [13, 9, 9, 8] 74 39 8 :=
  cov_slice q13 (q13_96 ++ q13_97) _ _ _ _ 323 206 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_96 x) (sub13_97 x))

theorem cov13_13_9_9_9 : Cov q13 [13, 9, 9, 9] 74 38 9 :=
  cov_slice q13 (q13_97 ++ q13_98) _ _ _ _ 129 290 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_97 x) (sub13_98 x))

theorem cov13_13_9_9 : Cov q13 [13, 9, 9] 75 47 9 :=
  cov_split q13 _ 74 47 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_13_9_9_3
    · exact cov13_13_9_9_4
    · exact cov13_13_9_9_5
    · exact cov13_13_9_9_6
    · exact cov13_13_9_9_7
    · exact cov13_13_9_9_8
    · exact cov13_13_9_9_9)

theorem cov13_13_9 : Cov q13 [13, 9] 76 56 9 :=
  cov_split q13 _ 75 56 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_13_9_3
    · exact cov13_13_9_4
    · exact cov13_13_9_5
    · exact cov13_13_9_6
    · exact cov13_13_9_7
    · exact cov13_13_9_8
    · exact cov13_13_9_9)

theorem cov13_13_10_3 : Cov q13 [13, 10, 3] 75 52 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_10_4 : Cov q13 [13, 10, 4] 75 51 4 :=
  cov_slice q13 (q13_98) _ _ _ _ 19 5 (by decide +kernel)
    (sub13_98)

theorem cov13_13_10_5 : Cov q13 [13, 10, 5] 75 50 5 :=
  cov_slice q13 (q13_98) _ _ _ _ 24 26 (by decide +kernel)
    (sub13_98)

theorem cov13_13_10_6 : Cov q13 [13, 10, 6] 75 49 6 :=
  cov_slice q13 (q13_98) _ _ _ _ 50 88 (by decide +kernel)
    (sub13_98)

theorem cov13_13_10_7 : Cov q13 [13, 10, 7] 75 48 7 :=
  cov_slice q13 (q13_98) _ _ _ _ 138 219 (by decide +kernel)
    (sub13_98)

theorem cov13_13_10_8_3 : Cov q13 [13, 10, 8, 3] 74 44 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_10_8_4 : Cov q13 [13, 10, 8, 4] 74 43 4 :=
  cov_slice q13 (q13_98) _ _ _ _ 357 4 (by decide +kernel)
    (sub13_98)

theorem cov13_13_10_8_5 : Cov q13 [13, 10, 8, 5] 74 42 5 :=
  cov_slice q13 (q13_98) _ _ _ _ 361 19 (by decide +kernel)
    (sub13_98)

theorem cov13_13_10_8_6 : Cov q13 [13, 10, 8, 6] 74 41 6 :=
  cov_slice q13 (q13_98 ++ q13_99) _ _ _ _ 380 56 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_98 x) (sub13_99 x))

theorem cov13_13_10_8_7 : Cov q13 [13, 10, 8, 7] 74 40 7 :=
  cov_slice q13 (q13_99) _ _ _ _ 36 123 (by decide +kernel)
    (sub13_99)

theorem cov13_13_10_8_8 : Cov q13 [13, 10, 8, 8] 74 39 8 :=
  cov_slice q13 (q13_99) _ _ _ _ 159 206 (by decide +kernel)
    (sub13_99)

theorem cov13_13_10_8 : Cov q13 [13, 10, 8] 75 47 8 :=
  cov_split q13 _ 74 47 8 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact cov13_13_10_8_3
    · exact cov13_13_10_8_4
    · exact cov13_13_10_8_5
    · exact cov13_13_10_8_6
    · exact cov13_13_10_8_7
    · exact cov13_13_10_8_8)

theorem cov13_13_10_9_3 : Cov q13 [13, 10, 9, 3] 74 43 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_10_9_4 : Cov q13 [13, 10, 9, 4] 74 42 4 :=
  cov_slice q13 (q13_99) _ _ _ _ 365 4 (by decide +kernel)
    (sub13_99)

theorem cov13_13_10_9_5 : Cov q13 [13, 10, 9, 5] 74 41 5 :=
  cov_slice q13 (q13_99) _ _ _ _ 369 18 (by decide +kernel)
    (sub13_99)

theorem cov13_13_10_9_6 : Cov q13 [13, 10, 9, 6] 74 40 6 :=
  cov_slice q13 (q13_99 ++ q13_100) _ _ _ _ 387 54 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_99 x) (sub13_100 x))

theorem cov13_13_10_9_7 : Cov q13 [13, 10, 9, 7] 74 39 7 :=
  cov_slice q13 (q13_100) _ _ _ _ 41 114 (by decide +kernel)
    (sub13_100)

theorem cov13_13_10_9_8 : Cov q13 [13, 10, 9, 8] 74 38 8 :=
  cov_slice q13 (q13_100) _ _ _ _ 155 188 (by decide +kernel)
    (sub13_100)

theorem cov13_13_10_9_9 : Cov q13 [13, 10, 9, 9] 74 37 9 :=
  cov_slice q13 (q13_100 ++ q13_101) _ _ _ _ 343 260 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_100 x) (sub13_101 x))

theorem cov13_13_10_9 : Cov q13 [13, 10, 9] 75 46 9 :=
  cov_split q13 _ 74 46 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_13_10_9_3
    · exact cov13_13_10_9_4
    · exact cov13_13_10_9_5
    · exact cov13_13_10_9_6
    · exact cov13_13_10_9_7
    · exact cov13_13_10_9_8
    · exact cov13_13_10_9_9)

theorem cov13_13_10_10_3 : Cov q13 [13, 10, 10, 3] 74 42 3 :=
  cov_slice q13 (q13_101) _ _ _ _ 203 1 (by decide +kernel)
    (sub13_101)

theorem cov13_13_10_10_4 : Cov q13 [13, 10, 10, 4] 74 41 4 :=
  cov_slice q13 (q13_101) _ _ _ _ 204 3 (by decide +kernel)
    (sub13_101)

theorem cov13_13_10_10_5 : Cov q13 [13, 10, 10, 5] 74 40 5 :=
  cov_slice q13 (q13_101) _ _ _ _ 207 18 (by decide +kernel)
    (sub13_101)

theorem cov13_13_10_10_6 : Cov q13 [13, 10, 10, 6] 74 39 6 :=
  cov_slice q13 (q13_101) _ _ _ _ 225 52 (by decide +kernel)
    (sub13_101)

theorem cov13_13_10_10_7 : Cov q13 [13, 10, 10, 7] 74 38 7 :=
  cov_slice q13 (q13_101) _ _ _ _ 277 104 (by decide +kernel)
    (sub13_101)

theorem cov13_13_10_10_8 : Cov q13 [13, 10, 10, 8] 74 37 8 :=
  cov_slice q13 (q13_101 ++ q13_102) _ _ _ _ 381 169 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_101 x) (sub13_102 x))

theorem cov13_13_10_10_9 : Cov q13 [13, 10, 10, 9] 74 36 9 :=
  cov_slice q13 (q13_102) _ _ _ _ 150 238 (by decide +kernel)
    (sub13_102)

theorem cov13_13_10_10_10 : Cov q13 [13, 10, 10, 10] 74 35 10 :=
  cov_slice q13 (q13_102 ++ q13_103) _ _ _ _ 388 283 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_102 x) (sub13_103 x))

theorem cov13_13_10_10 : Cov q13 [13, 10, 10] 75 45 10 :=
  cov_split q13 _ 74 45 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_10_10_3
    · exact cov13_13_10_10_4
    · exact cov13_13_10_10_5
    · exact cov13_13_10_10_6
    · exact cov13_13_10_10_7
    · exact cov13_13_10_10_8
    · exact cov13_13_10_10_9
    · exact cov13_13_10_10_10)

theorem cov13_13_10 : Cov q13 [13, 10] 76 55 10 :=
  cov_split q13 _ 75 55 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_10_3
    · exact cov13_13_10_4
    · exact cov13_13_10_5
    · exact cov13_13_10_6
    · exact cov13_13_10_7
    · exact cov13_13_10_8
    · exact cov13_13_10_9
    · exact cov13_13_10_10)

theorem cov13_13_11_3 : Cov q13 [13, 11, 3] 75 51 3 :=
  cov_slice q13 (q13_103) _ _ _ _ 271 1 (by decide +kernel)
    (sub13_103)

theorem cov13_13_11_4 : Cov q13 [13, 11, 4] 75 50 4 :=
  cov_slice q13 (q13_103) _ _ _ _ 272 4 (by decide +kernel)
    (sub13_103)

theorem cov13_13_11_5 : Cov q13 [13, 11, 5] 75 49 5 :=
  cov_slice q13 (q13_103) _ _ _ _ 276 25 (by decide +kernel)
    (sub13_103)

theorem cov13_13_11_6 : Cov q13 [13, 11, 6] 75 48 6 :=
  cov_slice q13 (q13_103) _ _ _ _ 301 88 (by decide +kernel)
    (sub13_103)

theorem cov13_13_11_7 : Cov q13 [13, 11, 7] 75 47 7 :=
  cov_slice q13 (q13_103 ++ q13_104) _ _ _ _ 389 202 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_103 x) (sub13_104 x))

theorem cov13_13_11_8 : Cov q13 [13, 11, 8] 75 46 8 :=
  cov_slice q13 (q13_104 ++ q13_105) _ _ _ _ 191 378 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_104 x) (sub13_105 x))

theorem cov13_13_11_9_3 : Cov q13 [13, 11, 9, 3] 74 42 3 :=
  cov_slice q13 (q13_105) _ _ _ _ 169 1 (by decide +kernel)
    (sub13_105)

theorem cov13_13_11_9_4 : Cov q13 [13, 11, 9, 4] 74 41 4 :=
  cov_slice q13 (q13_105) _ _ _ _ 170 3 (by decide +kernel)
    (sub13_105)

theorem cov13_13_11_9_5 : Cov q13 [13, 11, 9, 5] 74 40 5 :=
  cov_slice q13 (q13_105) _ _ _ _ 173 18 (by decide +kernel)
    (sub13_105)

theorem cov13_13_11_9_6 : Cov q13 [13, 11, 9, 6] 74 39 6 :=
  cov_slice q13 (q13_105) _ _ _ _ 191 52 (by decide +kernel)
    (sub13_105)

theorem cov13_13_11_9_7 : Cov q13 [13, 11, 9, 7] 74 38 7 :=
  cov_slice q13 (q13_105) _ _ _ _ 243 104 (by decide +kernel)
    (sub13_105)

theorem cov13_13_11_9_8 : Cov q13 [13, 11, 9, 8] 74 37 8 :=
  cov_slice q13 (q13_105 ++ q13_106) _ _ _ _ 347 169 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_105 x) (sub13_106 x))

theorem cov13_13_11_9_9 : Cov q13 [13, 11, 9, 9] 74 36 9 :=
  cov_slice q13 (q13_106) _ _ _ _ 116 238 (by decide +kernel)
    (sub13_106)

theorem cov13_13_11_9 : Cov q13 [13, 11, 9] 75 45 9 :=
  cov_split q13 _ 74 45 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_13_11_9_3
    · exact cov13_13_11_9_4
    · exact cov13_13_11_9_5
    · exact cov13_13_11_9_6
    · exact cov13_13_11_9_7
    · exact cov13_13_11_9_8
    · exact cov13_13_11_9_9)

theorem cov13_13_11_10_3 : Cov q13 [13, 11, 10, 3] 74 41 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_11_10_4 : Cov q13 [13, 11, 10, 4] 74 40 4 :=
  cov_slice q13 (q13_106) _ _ _ _ 354 4 (by decide +kernel)
    (sub13_106)

theorem cov13_13_11_10_5 : Cov q13 [13, 11, 10, 5] 74 39 5 :=
  cov_slice q13 (q13_106) _ _ _ _ 358 17 (by decide +kernel)
    (sub13_106)

theorem cov13_13_11_10_6 : Cov q13 [13, 11, 10, 6] 74 38 6 :=
  cov_slice q13 (q13_106 ++ q13_107) _ _ _ _ 375 47 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_106 x) (sub13_107 x))

theorem cov13_13_11_10_7 : Cov q13 [13, 11, 10, 7] 74 37 7 :=
  cov_slice q13 (q13_107) _ _ _ _ 22 96 (by decide +kernel)
    (sub13_107)

theorem cov13_13_11_10_8 : Cov q13 [13, 11, 10, 8] 74 36 8 :=
  cov_slice q13 (q13_107) _ _ _ _ 118 157 (by decide +kernel)
    (sub13_107)

theorem cov13_13_11_10_9 : Cov q13 [13, 11, 10, 9] 74 35 9 :=
  cov_slice q13 (q13_107 ++ q13_108) _ _ _ _ 275 209 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_107 x) (sub13_108 x))

theorem cov13_13_11_10_10 : Cov q13 [13, 11, 10, 10] 74 34 10 :=
  cov_slice q13 (q13_108) _ _ _ _ 84 253 (by decide +kernel)
    (sub13_108)

theorem cov13_13_11_10 : Cov q13 [13, 11, 10] 75 44 10 :=
  cov_split q13 _ 74 44 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_11_10_3
    · exact cov13_13_11_10_4
    · exact cov13_13_11_10_5
    · exact cov13_13_11_10_6
    · exact cov13_13_11_10_7
    · exact cov13_13_11_10_8
    · exact cov13_13_11_10_9
    · exact cov13_13_11_10_10)

theorem cov13_13_11_11_3 : Cov q13 [13, 11, 11, 3] 74 40 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_11_11_4 : Cov q13 [13, 11, 11, 4] 74 39 4 :=
  cov_slice q13 (q13_108) _ _ _ _ 337 4 (by decide +kernel)
    (sub13_108)

theorem cov13_13_11_11_5 : Cov q13 [13, 11, 11, 5] 74 38 5 :=
  cov_slice q13 (q13_108) _ _ _ _ 341 16 (by decide +kernel)
    (sub13_108)

theorem cov13_13_11_11_6 : Cov q13 [13, 11, 11, 6] 74 37 6 :=
  cov_slice q13 (q13_108) _ _ _ _ 357 43 (by decide +kernel)
    (sub13_108)

theorem cov13_13_11_11_7 : Cov q13 [13, 11, 11, 7] 74 36 7 :=
  cov_slice q13 (q13_109) _ _ _ _ 0 90 (by decide +kernel)
    (sub13_109)

theorem cov13_13_11_11_8 : Cov q13 [13, 11, 11, 8] 74 35 8 :=
  cov_slice q13 (q13_109) _ _ _ _ 90 140 (by decide +kernel)
    (sub13_109)

theorem cov13_13_11_11_9 : Cov q13 [13, 11, 11, 9] 74 34 9 :=
  cov_slice q13 (q13_109 ++ q13_110) _ _ _ _ 230 187 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_109 x) (sub13_110 x))

theorem cov13_13_11_11_10 : Cov q13 [13, 11, 11, 10] 74 33 10 :=
  cov_slice q13 (q13_110) _ _ _ _ 17 223 (by decide +kernel)
    (sub13_110)

theorem cov13_13_11_11_11 : Cov q13 [13, 11, 11, 11] 74 32 11 :=
  cov_slice q13 (q13_110 ++ q13_111) _ _ _ _ 240 241 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_110 x) (sub13_111 x))

theorem cov13_13_11_11 : Cov q13 [13, 11, 11] 75 43 11 :=
  cov_split q13 _ 74 43 11 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_11_11_3
    · exact cov13_13_11_11_4
    · exact cov13_13_11_11_5
    · exact cov13_13_11_11_6
    · exact cov13_13_11_11_7
    · exact cov13_13_11_11_8
    · exact cov13_13_11_11_9
    · exact cov13_13_11_11_10
    · exact cov13_13_11_11_11)

theorem cov13_13_11 : Cov q13 [13, 11] 76 54 11 :=
  cov_split q13 _ 75 54 11 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_11_3
    · exact cov13_13_11_4
    · exact cov13_13_11_5
    · exact cov13_13_11_6
    · exact cov13_13_11_7
    · exact cov13_13_11_8
    · exact cov13_13_11_9
    · exact cov13_13_11_10
    · exact cov13_13_11_11)

theorem cov13_13_12_3 : Cov q13 [13, 12, 3] 75 50 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_12_4 : Cov q13 [13, 12, 4] 75 49 4 :=
  cov_slice q13 (q13_111) _ _ _ _ 81 4 (by decide +kernel)
    (sub13_111)

theorem cov13_13_12_5 : Cov q13 [13, 12, 5] 75 48 5 :=
  cov_slice q13 (q13_111) _ _ _ _ 85 25 (by decide +kernel)
    (sub13_111)

theorem cov13_13_12_6 : Cov q13 [13, 12, 6] 75 47 6 :=
  cov_slice q13 (q13_111) _ _ _ _ 110 79 (by decide +kernel)
    (sub13_111)

theorem cov13_13_12_7 : Cov q13 [13, 12, 7] 75 46 7 :=
  cov_slice q13 (q13_111) _ _ _ _ 189 190 (by decide +kernel)
    (sub13_111)

theorem cov13_13_12_8 : Cov q13 [13, 12, 8] 75 45 8 :=
  cov_slice q13 (q13_111 ++ q13_112) _ _ _ _ 379 347 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_111 x) (sub13_112 x))

theorem cov13_13_12_9_3 : Cov q13 [13, 12, 9, 3] 74 41 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_12_9_4 : Cov q13 [13, 12, 9, 4] 74 40 4 :=
  cov_slice q13 (q13_112) _ _ _ _ 326 4 (by decide +kernel)
    (sub13_112)

theorem cov13_13_12_9_5 : Cov q13 [13, 12, 9, 5] 74 39 5 :=
  cov_slice q13 (q13_112) _ _ _ _ 330 17 (by decide +kernel)
    (sub13_112)

theorem cov13_13_12_9_6 : Cov q13 [13, 12, 9, 6] 74 38 6 :=
  cov_slice q13 (q13_112) _ _ _ _ 347 47 (by decide +kernel)
    (sub13_112)

theorem cov13_13_12_9_7 : Cov q13 [13, 12, 9, 7] 74 37 7 :=
  cov_slice q13 (q13_112 ++ q13_113) _ _ _ _ 394 96 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_112 x) (sub13_113 x))

theorem cov13_13_12_9_8 : Cov q13 [13, 12, 9, 8] 74 36 8 :=
  cov_slice q13 (q13_113) _ _ _ _ 90 157 (by decide +kernel)
    (sub13_113)

theorem cov13_13_12_9_9 : Cov q13 [13, 12, 9, 9] 74 35 9 :=
  cov_slice q13 (q13_113 ++ q13_114) _ _ _ _ 247 209 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_113 x) (sub13_114 x))

theorem cov13_13_12_9 : Cov q13 [13, 12, 9] 75 44 9 :=
  cov_split q13 _ 74 44 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_13_12_9_3
    · exact cov13_13_12_9_4
    · exact cov13_13_12_9_5
    · exact cov13_13_12_9_6
    · exact cov13_13_12_9_7
    · exact cov13_13_12_9_8
    · exact cov13_13_12_9_9)

theorem cov13_13_12_10_3 : Cov q13 [13, 12, 10, 3] 74 40 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_12_10_4 : Cov q13 [13, 12, 10, 4] 74 39 4 :=
  cov_slice q13 (q13_114) _ _ _ _ 56 4 (by decide +kernel)
    (sub13_114)

theorem cov13_13_12_10_5 : Cov q13 [13, 12, 10, 5] 74 38 5 :=
  cov_slice q13 (q13_114) _ _ _ _ 60 16 (by decide +kernel)
    (sub13_114)

theorem cov13_13_12_10_6 : Cov q13 [13, 12, 10, 6] 74 37 6 :=
  cov_slice q13 (q13_114) _ _ _ _ 76 43 (by decide +kernel)
    (sub13_114)

theorem cov13_13_12_10_7 : Cov q13 [13, 12, 10, 7] 74 36 7 :=
  cov_slice q13 (q13_114) _ _ _ _ 119 90 (by decide +kernel)
    (sub13_114)

theorem cov13_13_12_10_8 : Cov q13 [13, 12, 10, 8] 74 35 8 :=
  cov_slice q13 (q13_114) _ _ _ _ 209 140 (by decide +kernel)
    (sub13_114)

theorem cov13_13_12_10_9 : Cov q13 [13, 12, 10, 9] 74 34 9 :=
  cov_slice q13 (q13_114 ++ q13_115) _ _ _ _ 349 187 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_114 x) (sub13_115 x))

theorem cov13_13_12_10_10 : Cov q13 [13, 12, 10, 10] 74 33 10 :=
  cov_slice q13 (q13_115) _ _ _ _ 136 223 (by decide +kernel)
    (sub13_115)

theorem cov13_13_12_10 : Cov q13 [13, 12, 10] 75 43 10 :=
  cov_split q13 _ 74 43 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_12_10_3
    · exact cov13_13_12_10_4
    · exact cov13_13_12_10_5
    · exact cov13_13_12_10_6
    · exact cov13_13_12_10_7
    · exact cov13_13_12_10_8
    · exact cov13_13_12_10_9
    · exact cov13_13_12_10_10)

theorem cov13_13_12_11_3 : Cov q13 [13, 12, 11, 3] 74 39 3 :=
  cov_slice q13 (q13_115) _ _ _ _ 359 1 (by decide +kernel)
    (sub13_115)

theorem cov13_13_12_11_4 : Cov q13 [13, 12, 11, 4] 74 38 4 :=
  cov_slice q13 (q13_115) _ _ _ _ 360 3 (by decide +kernel)
    (sub13_115)

theorem cov13_13_12_11_5 : Cov q13 [13, 12, 11, 5] 74 37 5 :=
  cov_slice q13 (q13_115) _ _ _ _ 363 15 (by decide +kernel)
    (sub13_115)

theorem cov13_13_12_11_6 : Cov q13 [13, 12, 11, 6] 74 36 6 :=
  cov_slice q13 (q13_115 ++ q13_116) _ _ _ _ 378 44 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_115 x) (sub13_116 x))

theorem cov13_13_12_11_7 : Cov q13 [13, 12, 11, 7] 74 35 7 :=
  cov_slice q13 (q13_116) _ _ _ _ 22 81 (by decide +kernel)
    (sub13_116)

theorem cov13_13_12_11_8 : Cov q13 [13, 12, 11, 8] 74 34 8 :=
  cov_slice q13 (q13_116) _ _ _ _ 103 127 (by decide +kernel)
    (sub13_116)

theorem cov13_13_12_11_9 : Cov q13 [13, 12, 11, 9] 74 33 9 :=
  cov_slice q13 (q13_116) _ _ _ _ 230 169 (by decide +kernel)
    (sub13_116)

theorem cov13_13_12_11_10 : Cov q13 [13, 12, 11, 10] 74 32 10 :=
  cov_slice q13 (q13_116 ++ q13_117) _ _ _ _ 399 196 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_116 x) (sub13_117 x))

theorem cov13_13_12_11_11 : Cov q13 [13, 12, 11, 11] 74 31 11 :=
  cov_slice q13 (q13_117 ++ q13_118) _ _ _ _ 195 209 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_117 x) (sub13_118 x))

theorem cov13_13_12_11 : Cov q13 [13, 12, 11] 75 42 11 :=
  cov_split q13 _ 74 42 11 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_12_11_3
    · exact cov13_13_12_11_4
    · exact cov13_13_12_11_5
    · exact cov13_13_12_11_6
    · exact cov13_13_12_11_7
    · exact cov13_13_12_11_8
    · exact cov13_13_12_11_9
    · exact cov13_13_12_11_10
    · exact cov13_13_12_11_11)

theorem cov13_13_12_12_3 : Cov q13 [13, 12, 12, 3] 74 38 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_12_12_4 : Cov q13 [13, 12, 12, 4] 74 37 4 :=
  cov_slice q13 (q13_118) _ _ _ _ 4 3 (by decide +kernel)
    (sub13_118)

theorem cov13_13_12_12_5 : Cov q13 [13, 12, 12, 5] 74 36 5 :=
  cov_slice q13 (q13_118) _ _ _ _ 7 15 (by decide +kernel)
    (sub13_118)

theorem cov13_13_12_12_6 : Cov q13 [13, 12, 12, 6] 74 35 6 :=
  cov_slice q13 (q13_118) _ _ _ _ 22 38 (by decide +kernel)
    (sub13_118)

theorem cov13_13_12_12_7 : Cov q13 [13, 12, 12, 7] 74 34 7 :=
  cov_slice q13 (q13_118) _ _ _ _ 60 75 (by decide +kernel)
    (sub13_118)

theorem cov13_13_12_12_8 : Cov q13 [13, 12, 12, 8] 74 33 8 :=
  cov_slice q13 (q13_118) _ _ _ _ 135 114 (by decide +kernel)
    (sub13_118)

theorem cov13_13_12_12_9 : Cov q13 [13, 12, 12, 9] 74 32 9 :=
  cov_slice q13 (q13_118) _ _ _ _ 249 149 (by decide +kernel)
    (sub13_118)

theorem cov13_13_12_12_10 : Cov q13 [13, 12, 12, 10] 74 31 10 :=
  cov_slice q13 (q13_118 ++ q13_119) _ _ _ _ 398 171 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_118 x) (sub13_119 x))

theorem cov13_13_12_12_11 : Cov q13 [13, 12, 12, 11] 74 30 11 :=
  cov_slice q13 (q13_119) _ _ _ _ 169 184 (by decide +kernel)
    (sub13_119)

theorem cov13_13_12_12_12 : Cov q13 [13, 12, 12, 12] 74 29 12 :=
  cov_slice q13 (q13_119 ++ q13_120) _ _ _ _ 353 179 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_119 x) (sub13_120 x))

theorem cov13_13_12_12 : Cov q13 [13, 12, 12] 75 41 12 :=
  cov_split q13 _ 74 41 12 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k
        = 12) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_12_12_3
    · exact cov13_13_12_12_4
    · exact cov13_13_12_12_5
    · exact cov13_13_12_12_6
    · exact cov13_13_12_12_7
    · exact cov13_13_12_12_8
    · exact cov13_13_12_12_9
    · exact cov13_13_12_12_10
    · exact cov13_13_12_12_11
    · exact cov13_13_12_12_12)

theorem cov13_13_12 : Cov q13 [13, 12] 76 53 12 :=
  cov_split q13 _ 75 53 12 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k
        = 12) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_12_3
    · exact cov13_13_12_4
    · exact cov13_13_12_5
    · exact cov13_13_12_6
    · exact cov13_13_12_7
    · exact cov13_13_12_8
    · exact cov13_13_12_9
    · exact cov13_13_12_10
    · exact cov13_13_12_11
    · exact cov13_13_12_12)

theorem cov13_13_13_3 : Cov q13 [13, 13, 3] 75 49 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_13_4 : Cov q13 [13, 13, 4] 75 48 4 :=
  cov_slice q13 (q13_120) _ _ _ _ 132 5 (by decide +kernel)
    (sub13_120)

theorem cov13_13_13_5 : Cov q13 [13, 13, 5] 75 47 5 :=
  cov_slice q13 (q13_120) _ _ _ _ 137 23 (by decide +kernel)
    (sub13_120)

theorem cov13_13_13_6 : Cov q13 [13, 13, 6] 75 46 6 :=
  cov_slice q13 (q13_120) _ _ _ _ 160 76 (by decide +kernel)
    (sub13_120)

theorem cov13_13_13_7 : Cov q13 [13, 13, 7] 75 45 7 :=
  cov_slice q13 (q13_120 ++ q13_121) _ _ _ _ 236 178 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_120 x) (sub13_121 x))

theorem cov13_13_13_8 : Cov q13 [13, 13, 8] 75 44 8 :=
  cov_slice q13 (q13_121) _ _ _ _ 14 321 (by decide +kernel)
    (sub13_121)

theorem cov13_13_13_9_3 : Cov q13 [13, 13, 9, 3] 74 40 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_13_9_4 : Cov q13 [13, 13, 9, 4] 74 39 4 :=
  cov_slice q13 (q13_121) _ _ _ _ 335 4 (by decide +kernel)
    (sub13_121)

theorem cov13_13_13_9_5 : Cov q13 [13, 13, 9, 5] 74 38 5 :=
  cov_slice q13 (q13_121) _ _ _ _ 339 16 (by decide +kernel)
    (sub13_121)

theorem cov13_13_13_9_6 : Cov q13 [13, 13, 9, 6] 74 37 6 :=
  cov_slice q13 (q13_121) _ _ _ _ 355 43 (by decide +kernel)
    (sub13_121)

theorem cov13_13_13_9_7 : Cov q13 [13, 13, 9, 7] 74 36 7 :=
  cov_slice q13 (q13_121 ++ q13_122) _ _ _ _ 398 90 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_121 x) (sub13_122 x))

theorem cov13_13_13_9_8 : Cov q13 [13, 13, 9, 8] 74 35 8 :=
  cov_slice q13 (q13_122) _ _ _ _ 88 140 (by decide +kernel)
    (sub13_122)

theorem cov13_13_13_9_9 : Cov q13 [13, 13, 9, 9] 74 34 9 :=
  cov_slice q13 (q13_122 ++ q13_123) _ _ _ _ 228 187 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_122 x) (sub13_123 x))

theorem cov13_13_13_9 : Cov q13 [13, 13, 9] 75 43 9 :=
  cov_split q13 _ 74 43 9 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with rfl | rfl | rfl
        | rfl | rfl | rfl | rfl
    · exact cov13_13_13_9_3
    · exact cov13_13_13_9_4
    · exact cov13_13_13_9_5
    · exact cov13_13_13_9_6
    · exact cov13_13_13_9_7
    · exact cov13_13_13_9_8
    · exact cov13_13_13_9_9)

theorem cov13_13_13_10_3 : Cov q13 [13, 13, 10, 3] 74 39 3 :=
  cov_slice q13 (q13_123) _ _ _ _ 15 1 (by decide +kernel)
    (sub13_123)

theorem cov13_13_13_10_4 : Cov q13 [13, 13, 10, 4] 74 38 4 :=
  cov_slice q13 (q13_123) _ _ _ _ 16 3 (by decide +kernel)
    (sub13_123)

theorem cov13_13_13_10_5 : Cov q13 [13, 13, 10, 5] 74 37 5 :=
  cov_slice q13 (q13_123) _ _ _ _ 19 15 (by decide +kernel)
    (sub13_123)

theorem cov13_13_13_10_6 : Cov q13 [13, 13, 10, 6] 74 36 6 :=
  cov_slice q13 (q13_123) _ _ _ _ 34 44 (by decide +kernel)
    (sub13_123)

theorem cov13_13_13_10_7 : Cov q13 [13, 13, 10, 7] 74 35 7 :=
  cov_slice q13 (q13_123) _ _ _ _ 78 81 (by decide +kernel)
    (sub13_123)

theorem cov13_13_13_10_8 : Cov q13 [13, 13, 10, 8] 74 34 8 :=
  cov_slice q13 (q13_123) _ _ _ _ 159 127 (by decide +kernel)
    (sub13_123)

theorem cov13_13_13_10_9 : Cov q13 [13, 13, 10, 9] 74 33 9 :=
  cov_slice q13 (q13_123 ++ q13_124) _ _ _ _ 286 169 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_123 x) (sub13_124 x))

theorem cov13_13_13_10_10 : Cov q13 [13, 13, 10, 10] 74 32 10 :=
  cov_slice q13 (q13_124) _ _ _ _ 55 196 (by decide +kernel)
    (sub13_124)

theorem cov13_13_13_10 : Cov q13 [13, 13, 10] 75 42 10 :=
  cov_split q13 _ 74 42 10 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_13_10_3
    · exact cov13_13_13_10_4
    · exact cov13_13_13_10_5
    · exact cov13_13_13_10_6
    · exact cov13_13_13_10_7
    · exact cov13_13_13_10_8
    · exact cov13_13_13_10_9
    · exact cov13_13_13_10_10)

theorem cov13_13_13_11_3 : Cov q13 [13, 13, 11, 3] 74 38 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_13_11_4 : Cov q13 [13, 13, 11, 4] 74 37 4 :=
  cov_slice q13 (q13_124) _ _ _ _ 251 3 (by decide +kernel)
    (sub13_124)

theorem cov13_13_13_11_5 : Cov q13 [13, 13, 11, 5] 74 36 5 :=
  cov_slice q13 (q13_124) _ _ _ _ 254 15 (by decide +kernel)
    (sub13_124)

theorem cov13_13_13_11_6 : Cov q13 [13, 13, 11, 6] 74 35 6 :=
  cov_slice q13 (q13_124) _ _ _ _ 269 38 (by decide +kernel)
    (sub13_124)

theorem cov13_13_13_11_7 : Cov q13 [13, 13, 11, 7] 74 34 7 :=
  cov_slice q13 (q13_124) _ _ _ _ 307 75 (by decide +kernel)
    (sub13_124)

theorem cov13_13_13_11_8 : Cov q13 [13, 13, 11, 8] 74 33 8 :=
  cov_slice q13 (q13_124 ++ q13_125) _ _ _ _ 382 114 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_124 x) (sub13_125 x))

theorem cov13_13_13_11_9 : Cov q13 [13, 13, 11, 9] 74 32 9 :=
  cov_slice q13 (q13_125) _ _ _ _ 96 149 (by decide +kernel)
    (sub13_125)

theorem cov13_13_13_11_10 : Cov q13 [13, 13, 11, 10] 74 31 10 :=
  cov_slice q13 (q13_125 ++ q13_126) _ _ _ _ 245 171 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_125 x) (sub13_126 x))

theorem cov13_13_13_11_11 : Cov q13 [13, 13, 11, 11] 74 30 11 :=
  cov_slice q13 (q13_126) _ _ _ _ 16 184 (by decide +kernel)
    (sub13_126)

theorem cov13_13_13_11 : Cov q13 [13, 13, 11] 75 41 11 :=
  cov_split q13 _ 74 41 11 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_13_11_3
    · exact cov13_13_13_11_4
    · exact cov13_13_13_11_5
    · exact cov13_13_13_11_6
    · exact cov13_13_13_11_7
    · exact cov13_13_13_11_8
    · exact cov13_13_13_11_9
    · exact cov13_13_13_11_10
    · exact cov13_13_13_11_11)

theorem cov13_13_13_12_3 : Cov q13 [13, 13, 12, 3] 74 37 3 :=
  cov_slice q13 ([]) _ _ _ _ 0 0 (by decide +kernel)
    (fun x hx => by simp at hx)

theorem cov13_13_13_12_4 : Cov q13 [13, 13, 12, 4] 74 36 4 :=
  cov_slice q13 (q13_126) _ _ _ _ 200 4 (by decide +kernel)
    (sub13_126)

theorem cov13_13_13_12_5 : Cov q13 [13, 13, 12, 5] 74 35 5 :=
  cov_slice q13 (q13_126) _ _ _ _ 204 14 (by decide +kernel)
    (sub13_126)

theorem cov13_13_13_12_6 : Cov q13 [13, 13, 12, 6] 74 34 6 :=
  cov_slice q13 (q13_126) _ _ _ _ 218 36 (by decide +kernel)
    (sub13_126)

theorem cov13_13_13_12_7 : Cov q13 [13, 13, 12, 7] 74 33 7 :=
  cov_slice q13 (q13_126) _ _ _ _ 254 69 (by decide +kernel)
    (sub13_126)

theorem cov13_13_13_12_8 : Cov q13 [13, 13, 12, 8] 74 32 8 :=
  cov_slice q13 (q13_126 ++ q13_127) _ _ _ _ 323 104 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_126 x) (sub13_127 x))

theorem cov13_13_13_12_9 : Cov q13 [13, 13, 12, 9] 74 31 9 :=
  cov_slice q13 (q13_127) _ _ _ _ 27 131 (by decide +kernel)
    (sub13_127)

theorem cov13_13_13_12_10 : Cov q13 [13, 13, 12, 10] 74 30 10 :=
  cov_slice q13 (q13_127) _ _ _ _ 158 153 (by decide +kernel)
    (sub13_127)

theorem cov13_13_13_12_11 : Cov q13 [13, 13, 12, 11] 74 29 11 :=
  cov_slice q13 (q13_127 ++ q13_128) _ _ _ _ 311 157 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_127 x) (sub13_128 x))

theorem cov13_13_13_12_12 : Cov q13 [13, 13, 12, 12] 74 28 12 :=
  cov_slice q13 (q13_128) _ _ _ _ 68 156 (by decide +kernel)
    (sub13_128)

theorem cov13_13_13_12 : Cov q13 [13, 13, 12] 75 40 12 :=
  cov_split q13 _ 74 40 12 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k
        = 12) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_13_12_3
    · exact cov13_13_13_12_4
    · exact cov13_13_13_12_5
    · exact cov13_13_13_12_6
    · exact cov13_13_13_12_7
    · exact cov13_13_13_12_8
    · exact cov13_13_13_12_9
    · exact cov13_13_13_12_10
    · exact cov13_13_13_12_11
    · exact cov13_13_13_12_12)

theorem cov13_13_13_13_3 : Cov q13 [13, 13, 13, 3] 74 36 3 :=
  cov_slice q13 (q13_128) _ _ _ _ 224 1 (by decide +kernel)
    (sub13_128)

theorem cov13_13_13_13_4 : Cov q13 [13, 13, 13, 4] 74 35 4 :=
  cov_slice q13 (q13_128) _ _ _ _ 225 3 (by decide +kernel)
    (sub13_128)

theorem cov13_13_13_13_5 : Cov q13 [13, 13, 13, 5] 74 34 5 :=
  cov_slice q13 (q13_128) _ _ _ _ 228 13 (by decide +kernel)
    (sub13_128)

theorem cov13_13_13_13_6 : Cov q13 [13, 13, 13, 6] 74 33 6 :=
  cov_slice q13 (q13_128) _ _ _ _ 241 35 (by decide +kernel)
    (sub13_128)

theorem cov13_13_13_13_7 : Cov q13 [13, 13, 13, 7] 74 32 7 :=
  cov_slice q13 (q13_128) _ _ _ _ 276 62 (by decide +kernel)
    (sub13_128)

theorem cov13_13_13_13_8 : Cov q13 [13, 13, 13, 8] 74 31 8 :=
  cov_slice q13 (q13_128 ++ q13_129) _ _ _ _ 338 92 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_128 x) (sub13_129 x))

theorem cov13_13_13_13_9 : Cov q13 [13, 13, 13, 9] 74 30 9 :=
  cov_slice q13 (q13_129) _ _ _ _ 30 119 (by decide +kernel)
    (sub13_129)

theorem cov13_13_13_13_10 : Cov q13 [13, 13, 13, 10] 74 29 10 :=
  cov_slice q13 (q13_129) _ _ _ _ 149 130 (by decide +kernel)
    (sub13_129)

theorem cov13_13_13_13_11 : Cov q13 [13, 13, 13, 11] 74 28 11 :=
  cov_slice q13 (q13_129 ++ q13_130) _ _ _ _ 279 137 (by decide +kernel)
    (fun x hx => (List.mem_append.mp hx).elim (sub13_129 x) (sub13_130 x))

theorem cov13_13_13_13_12 : Cov q13 [13, 13, 13, 12] 74 27 12 :=
  cov_slice q13 (q13_130) _ _ _ _ 16 134 (by decide +kernel)
    (sub13_130)

theorem cov13_13_13_13_13 : Cov q13 [13, 13, 13, 13] 74 26 13 :=
  cov_slice q13 (q13_130) _ _ _ _ 150 123 (by decide +kernel)
    (sub13_130)

theorem cov13_13_13_13 : Cov q13 [13, 13, 13] 75 39 13 :=
  cov_split q13 _ 74 39 13 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k
        = 12 ∨ k = 13) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_13_13_3
    · exact cov13_13_13_13_4
    · exact cov13_13_13_13_5
    · exact cov13_13_13_13_6
    · exact cov13_13_13_13_7
    · exact cov13_13_13_13_8
    · exact cov13_13_13_13_9
    · exact cov13_13_13_13_10
    · exact cov13_13_13_13_11
    · exact cov13_13_13_13_12
    · exact cov13_13_13_13_13)

theorem cov13_13_13 : Cov q13 [13, 13] 76 52 13 :=
  cov_split q13 _ 75 52 13 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k
        = 12 ∨ k = 13) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_13_3
    · exact cov13_13_13_4
    · exact cov13_13_13_5
    · exact cov13_13_13_6
    · exact cov13_13_13_7
    · exact cov13_13_13_8
    · exact cov13_13_13_9
    · exact cov13_13_13_10
    · exact cov13_13_13_11
    · exact cov13_13_13_12
    · exact cov13_13_13_13)

theorem cov13_13 : Cov q13 [13] 77 65 13 :=
  cov_split q13 _ 76 65 13 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k
        = 12 ∨ k = 13) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_13_3
    · exact cov13_13_4
    · exact cov13_13_5
    · exact cov13_13_6
    · exact cov13_13_7
    · exact cov13_13_8
    · exact cov13_13_9
    · exact cov13_13_10
    · exact cov13_13_11
    · exact cov13_13_12
    · exact cov13_13_13)

theorem cov13_root : Cov q13 [] 78 78 13 :=
  cov_split q13 _ 77 78 13 (by decide) (fun k h1 h2 h3 => by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k
        = 12 ∨ k = 13) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov13_3
    · exact cov13_4
    · exact cov13_5
    · exact cov13_6
    · exact cov13_7
    · exact cov13_8
    · exact cov13_9
    · exact cov13_10
    · exact cov13_11
    · exact cov13_12
    · exact cov13_13)

theorem cover13 :
    ∀ p ∈ parts 3 (Nat.choose 13 2) (Nat.choose 13 2) 13, p ∈ q13 := by
  intro p hp
  rw [show Nat.choose 13 2 = 78 by decide] at hp
  simpa using cov13_root p hp

end AlspachConjecture
