module

/-
Portions (the popcount / bit-clearing bridge lemmas and the double count) are adapted from
`danielpuri1901/erdos-lean-formalization`, `proofs/witt24`, under the following license:

MIT License

Copyright (c) 2026 Daniel Puri

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

public import Mathlib

/-!
# The large Witt design `S(5, 8, 24)`

Upstream statement: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/Wikipedia/SteinerSystem.lean`, theorem
`SteinerSystems.steiner_system_5_8_24 : Nonempty S(5, 8, 24)`. The structure `SteinerSystem`, its
`S(t, k, n)` notation and the theorem signature are copied verbatim (the `@[category]`/`@[AMS]`
attributes are omitted; no other declaration of that file is needed here).

*References:* [Wikipedia](https://en.wikipedia.org/wiki/Steiner_system); E. Witt, *Über
Steinersche Systeme*, Abh. Math. Sem. Hamburg 12 (1938), 265–275.

## Route

The blocks are the `759` octads (weight-`8` words) of the extended binary Golay code, stored as
`24`-bit masks. The data were generated from the cyclic `[23, 12, 7]` Golay code with generator
`x¹¹ + x⁹ + x⁷ + x⁶ + x⁵ + x + 1`, extended by a parity bit; the Lean proof does not depend on that
origin. It checks, by kernel evaluation (`decide +kernel`, no `native_decide`):

* every mask has exactly `8` of its low `24` bits set;
* any two masks share at most `4` set bits (four "clear the lowest set bit" steps on `a &&& b`
  reach `0`), in `24` chunks of rows.

Then a double count finishes: distinct blocks meet in `≤ 4` points, so a `5`-set lies in at most
one block and the `5`-subsets of distinct blocks are disjoint; there are
`759 · C(8, 5) = 42504 = C(24, 5)` of them, so every `5`-set lies in exactly one block.

## Credit

The route (Golay octads as bit masks, a kernel-checked pairwise "meet in ≤ 4" test via repeated
lowest-bit clearing, popcount bridge, and the `759 · 56 = C(24, 5)` count) follows
`danielpuri1901/erdos-lean-formalization`, `proofs/witt24` (MIT License, Copyright (c) 2026
Daniel Puri). The octad list here was generated independently and the Lean text was rewritten for
this module; the popcount/bit-clearing bridge lemmas are adapted from that development.
-/

@[expose] public section

namespace SteinerSystems

/--
An $S(t, k, n)$-Steiner system is a collection of $k$-element subsets (called blocks) of
$\{0, \ldots, n-1\}$ such that every $t$-element subset is contained in exactly one block.

This is the standard notation from combinatorics, where:
- $n$ is the number of points
- $k$ is the block size
- $t$ is the covering parameter (every $t$-subset is in exactly one block)
-/
structure SteinerSystem (t k n : ℕ) where
  /-- The blocks of the Steiner system. -/
  blocks : Finset (Finset (Fin n))
  /-- Every block has exactly $k$ elements. -/
  block_card : ∀ B ∈ blocks, B.card = k
  /-- Every $t$-element subset is contained in exactly one block.
  Note: We use `.filter.card = 1` instead of `∃!` because `∃! B ∈ blocks, R ⊆ B` desugars to
  a quantifier over all `Finset (Fin n)`, which loses `Decidable` and breaks `native_decide`. -/
  cover_unique : ∀ R : Finset (Fin n), R.card = t → (blocks.filter (R ⊆ ·)).card = 1

/-- Notation for Steiner systems: `S(t, k, n)` denotes a Steiner system with
covering parameter `t`, block size `k`, and `n` points. -/
scoped notation "S(" t ", " k ", " n ")" => SteinerSystem t k n

end SteinerSystems

namespace WittDesignS5824FC

open Finset

/-- The `759` octads of the extended binary Golay code, as `24`-bit masks. -/
def octads : List ℕ := [
  7973, 8559, 15946, 17118, 25521, 31892, 34236, 39577,
  42195, 51042, 55367, 58893, 63784, 68472, 70749, 76311,
  79154, 84390, 87683, 92361, 102084, 102881, 110734, 117786,
  127568, 133589, 136944, 141498, 150283, 152622, 158308, 161089,
  167017, 168780, 175366, 176675, 184722, 197293, 204168, 205762,
  213107, 221468, 231185, 235572, 255136, 265359, 267178, 273888,
  275141, 282193, 282996, 290843, 297267, 300566, 305244, 316616,
  322178, 334034, 337560, 345385, 350732, 353350, 361035, 369444,
  375809, 376981, 394586, 402485, 408336, 411524, 415905, 426214,
  434569, 442936, 462370, 463111, 471144, 510272, 525883, 530718,
  534356, 538737, 541925, 547776, 550282, 557959, 564386, 565992,
  573785, 581686, 593219, 594534, 601132, 602889, 610488, 633232,
  641569, 644356, 659659, 667265, 668068, 675120, 676373, 690770,
  701464, 706700, 722070, 738888, 751618, 753962, 761925, 789172,
  791953, 804970, 813317, 816672, 823048, 823341, 831810, 852428,
  860323, 869138, 885872, 918369, 924740, 926222, 942288, 967683,
  985113, 1020544, 1051766, 1053523, 1060121, 1061436, 1068712, 1069453,
  1077474, 1083850, 1091749, 1095552, 1100564, 1102897, 1115918, 1120299,
  1123937, 1128772, 1131984, 1147570, 1163372, 1171715, 1181091, 1186438,
  1189068, 1202264, 1205778, 1212447, 1220976, 1229505, 1257617, 1264645,
  1266464, 1283138, 1288712, 1310969, 1319318, 1327655, 1334530, 1336136,
  1344837, 1350240, 1352746, 1379201, 1381540, 1402928, 1413400, 1444140,
  1447433, 1452099, 1477776, 1503236, 1507924, 1523850, 1575501, 1578344,
  1583906, 1586183, 1591443, 1609940, 1626634, 1633344, 1638709, 1646096,
  1646682, 1663620, 1672329, 1704856, 1720646, 1728553, 1738276, 1743105,
  1771744, 1836738, 1849480, 1852444, 1876497, 1884576, 1921089, 1935366,
  1970226, 2041088, 2099145, 2103532, 2107046, 2111875, 2114839, 2120242,
  2122872, 2130549, 2137424, 2138906, 2146475, 2154948, 2165937, 2167700,
  2183498, 2191104, 2191397, 2197773, 2201128, 2205794, 2231836, 2232633,
  2240598, 2247874, 2257544, 2263968, 2266245, 2287633, 2295140, 2300481,
  2302987, 2326744, 2343430, 2362182, 2364515, 2370089, 2372876, 2378136,
  2404528, 2411556, 2413313, 2424894, 2433361, 2441952, 2459010, 2491027,
  2506829, 2515234, 2529290, 2532928, 2566276, 2577424, 2621938, 2629789,
  2638636, 2645001, 2646595, 2655310, 2663713, 2669060, 2672272, 2689674,
  2700480, 2705492, 2723859, 2754599, 2758402, 2763080, 2805856, 2826800,
  2834817, 2888280, 2894866, 2904198, 2918593, 2950661, 2955552, 3006472,
  3015848, 3047700, 3151002, 3156688, 3164513, 3167812, 3172366, 3182083,
  3182886, 3190857, 3211463, 3219880, 3228185, 3253268, 3266688, 3277418,
  3285765, 3292192, 3293364, 3327240, 3344658, 3409712, 3414037, 3433601,
  3441292, 3457106, 3476552, 3486210, 3543488, 3637281, 3673476, 3674785,
  3698960, 3704888, 3752994, 3769152, 3802193, 3842178, 3870732, 3932427,
  3940452, 4082176, 4198290, 4198583, 4207064, 4214092, 4215401, 4221987,
  4223750, 4229678, 4232459, 4238145, 4240484, 4245744, 4261098, 4269445,
  4274848, 4277812, 4282641, 4292950, 4300857, 4309896, 4326983, 4331874,
  4335400, 4339725, 4342937, 4366996, 4374821, 4382208, 4382794, 4395546,
  4402256, 4411588, 4425859, 4457245, 4463672, 4465266, 4473283, 4481196,
  4490913, 4495748, 4515088, 4524133, 4527936, 4532490, 4575266, 4590280,
  4600962, 4605974, 4624465, 4653488, 4678145, 4686860, 4721065, 4724364,
  4729030, 4740178, 4745752, 4754453, 4756272, 4780161, 4784849, 4800527,
  4809056, 4823112, 4826626, 4849788, 4858131, 4866722, 4883904, 4918020,
  4920353, 4982054, 4987395, 4990025, 5013658, 5030468, 5058580, 5065856,
  5132552, 5154848, 5243876, 5250241, 5251723, 5259578, 5267541, 5277272,
  5290002, 5293190, 5310620, 5327426, 5338120, 5344544, 5345797, 5376561,
  5379348, 5400960, 5410984, 5439817, 5447718, 5509198, 5516804, 5517601,
  5526160, 5556233, 5571603, 5611712, 5653600, 5669634, 5776560, 5785345,
  5789732, 5800035, 5808396, 5837186, 5901322, 5911104, 6012944, 6031696,
  6095400, 6160517, 6293595, 6302004, 6305297, 6310533, 6313376, 6329026,
  6335624, 6344732, 6357795, 6364166, 6365772, 6381714, 6407233, 6422926,
  6430945, 6439760, 6456370, 6506536, 6533376, 6554836, 6571530, 6584384,
  6586728, 6594567, 6623369, 6654480, 6688001, 6689316, 6819424, 6820165,
  6828074, 6867202, 6882584, 6914212, 6953104, 6972420, 6980105, 7086976,
  7094321, 7274562, 7341101, 7346952, 7349570, 7373201, 7397920, 7409776,
  7491587, 7505988, 7538304, 7604386, 7684356, 7741464, 7864854, 7880904,
  7940097, 8164352, 8391395, 8394182, 8399756, 8402089, 8407101, 8410904,
  8415570, 8425594, 8433200, 8433941, 8441217, 8442532, 8454555, 8462580,
  8471365, 8477792, 8479274, 8487975, 8493826, 8496456, 8520502, 8526867,
  8528473, 8536552, 8544391, 8554122, 8566976, 8569940, 8587342, 8595745,
  8599044, 8604304, 8638473, 8652396, 8657225, 8660739, 8665126, 8668338,
  8684496, 8700174, 8708193, 8719636, 8720945, 8745344, 8751272, 8786076,
  8802882, 8809480, 8817157, 8820000, 8848577, 8888338, 8916184, 8925842,
  8932870, 8933667, 8941644, 8948068, 8951361, 8955915, 8980384, 8984709,
  9004049, 9011740, 9027778, 9045261, 9050664, 9053282, 9076913, 9102080,
  9113936, 9175127, 9183544, 9192073, 9217156, 9230352, 9245706, 9251392,
  9308546, 9388068, 9438869, 9443760, 9454667, 9463076, 9468417, 9470761,
  9477132, 9478726, 9494680, 9507528, 9514114, 9523222, 9537617, 9572160,
  9572453, 9580810, 9619490, 9634872, 9666948, 9701914, 9712720, 9717956,
  9736323, 9765218, 9773069, 9815552, 9839264, 9847057, 9961646, 9970113,
  9978480, 9995538, 10045704, 10072096, 10102804, 10114176, 10158595, 10226721,
  10228484, 10387528, 10489130, 10490383, 10497093, 10498912, 10506449, 10520726,
  10537544, 10548226, 10552914, 10565656, 10568844, 10592897, 10600752, 10626448,
  10634785, 10639620, 10649923, 10657836, 10686626, 10748325, 10755712, 10756298,
  10773012, 10781721, 10831875, 10850372, 10881136, 10945288, 11012881, 11015220,
  11036832, 11047304, 11075689, 11084038, 11141828, 11157530, 11242496, 11289920,
  11305506, 11415553, 11534684, 11542579, 11551618, 11568352, 11602468, 11605249,
  11667593, 11702800, 11755584, 11817000, 11839744, 11928582, 12064834, 12068360,
  12107781, 12386448, 12584305, 12589652, 12592158, 12605578, 12609216, 12615885,
  12624290, 12632595, 12652041, 12652844, 12660803, 12686480, 12707844, 12717220,
  12718977, 12742704, 12749080, 12797186, 12812896, 12855441, 12864288, 12866565,
  12880962, 12890632, 12911238, 12927064, 12976171, 12984644, 13108042, 13115941,
  13122816, 13123988, 13157416, 13174834, 13256769, 13275142, 13312136, 13373664,
  13467905, 13501968, 13633799, 13637154, 13641832, 13685056, 13706000, 13713569,
  13762770, 13779468, 13804545, 13895048, 13926452, 14096384, 14159897, 14191232,
  14222404, 14442498, 14680760, 14696550, 14704905, 14714628, 14719009, 14748096,
  14816328, 14821890, 14876693, 14946578, 15016992, 15122560, 15205507, 15245392,
  15290880, 15468556, 15741060, 15748112, 15826954, 15991361, 16384288]

/-- Number of set bits among the lowest `n` bits of `x`. -/
def bitCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 + bitCount n (x / 2)

/-- Clear the lowest set bit of `x`. -/
def dropLow (x : ℕ) : ℕ := x &&& (x - 1)

/-- `a` and `b` share at most four set bits. -/
def meetsSmall (a b : ℕ) : Bool := dropLow (dropLow (dropLow (dropLow (a &&& b)))) == 0

/-- Every octad has exactly eight of its low `24` bits set. -/
def weightsOK : Bool := octads.all fun m => bitCount 24 m == 8

/-- Row `i` of a list: its `i`-th entry meets every later entry in at most four bits. -/
def rowOKOf (l : List ℕ) (i : ℕ) : Bool :=
  match l.drop i with
  | [] => true
  | a :: t => t.all (meetsSmall a)

/-- Row `i` of the octad list. -/
def rowOK (i : ℕ) : Bool := rowOKOf octads i

/-- Rows `lo, …, lo + n - 1` of the octad list. -/
def rowsOK (lo n : ℕ) : Bool := (List.range' lo n).all rowOK

theorem rowsOK_sound {lo n : ℕ} (h : rowsOK lo n = true) (i : ℕ) (h1 : lo ≤ i)
    (h2 : i < lo + n) : rowOK i = true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨h1, h2⟩)

/-! ### Kernel checks -/

theorem weightsOK_true : weightsOK = true := by decide +kernel

theorem octads_length : octads.length = 759 := by decide +kernel

theorem rows_0_16 : rowsOK 0 16 = true := by decide +kernel

theorem rows_16_33 : rowsOK 16 17 = true := by decide +kernel

theorem rows_33_50 : rowsOK 33 17 = true := by decide +kernel

theorem rows_50_68 : rowsOK 50 18 = true := by decide +kernel

theorem rows_68_86 : rowsOK 68 18 = true := by decide +kernel

theorem rows_86_105 : rowsOK 86 19 = true := by decide +kernel

theorem rows_105_124 : rowsOK 105 19 = true := by decide +kernel

theorem rows_124_144 : rowsOK 124 20 = true := by decide +kernel

theorem rows_144_164 : rowsOK 144 20 = true := by decide +kernel

theorem rows_164_185 : rowsOK 164 21 = true := by decide +kernel

theorem rows_185_207 : rowsOK 185 22 = true := by decide +kernel

theorem rows_207_230 : rowsOK 207 23 = true := by decide +kernel

theorem rows_230_254 : rowsOK 230 24 = true := by decide +kernel

theorem rows_254_279 : rowsOK 254 25 = true := by decide +kernel

theorem rows_279_305 : rowsOK 279 26 = true := by decide +kernel

theorem rows_305_333 : rowsOK 305 28 = true := by decide +kernel

theorem rows_333_363 : rowsOK 333 30 = true := by decide +kernel

theorem rows_363_395 : rowsOK 363 32 = true := by decide +kernel

theorem rows_395_430 : rowsOK 395 35 = true := by decide +kernel

theorem rows_430_469 : rowsOK 430 39 = true := by decide +kernel

theorem rows_469_514 : rowsOK 469 45 = true := by decide +kernel

theorem rows_514_570 : rowsOK 514 56 = true := by decide +kernel

theorem rows_570_651 : rowsOK 570 81 = true := by decide +kernel

theorem rows_651_759 : rowsOK 651 108 = true := by decide +kernel

theorem all_rows (i : ℕ) (hi : i < 759) : rowOK i = true := by
  have : (0 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 33) ∨ (33 ≤ i ∧ i < 50) ∨ (50 ≤ i ∧ i < 68) ∨ (68 ≤ i ∧ i < 86) ∨ (86 ≤ i ∧ i < 105) ∨ (105 ≤ i ∧ i < 124) ∨ (124 ≤ i ∧ i < 144) ∨ (144 ≤ i ∧ i < 164) ∨ (164 ≤ i ∧ i < 185) ∨ (185 ≤ i ∧ i < 207) ∨ (207 ≤ i ∧ i < 230) ∨ (230 ≤ i ∧ i < 254) ∨ (254 ≤ i ∧ i < 279) ∨ (279 ≤ i ∧ i < 305) ∨ (305 ≤ i ∧ i < 333) ∨ (333 ≤ i ∧ i < 363) ∨ (363 ≤ i ∧ i < 395) ∨ (395 ≤ i ∧ i < 430) ∨ (430 ≤ i ∧ i < 469) ∨ (469 ≤ i ∧ i < 514) ∨ (514 ≤ i ∧ i < 570) ∨ (570 ≤ i ∧ i < 651) ∨ (651 ≤ i ∧ i < 759) := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact rowsOK_sound rows_0_16 i h.1 (by omega)
  · exact rowsOK_sound rows_16_33 i h.1 (by omega)
  · exact rowsOK_sound rows_33_50 i h.1 (by omega)
  · exact rowsOK_sound rows_50_68 i h.1 (by omega)
  · exact rowsOK_sound rows_68_86 i h.1 (by omega)
  · exact rowsOK_sound rows_86_105 i h.1 (by omega)
  · exact rowsOK_sound rows_105_124 i h.1 (by omega)
  · exact rowsOK_sound rows_124_144 i h.1 (by omega)
  · exact rowsOK_sound rows_144_164 i h.1 (by omega)
  · exact rowsOK_sound rows_164_185 i h.1 (by omega)
  · exact rowsOK_sound rows_185_207 i h.1 (by omega)
  · exact rowsOK_sound rows_207_230 i h.1 (by omega)
  · exact rowsOK_sound rows_230_254 i h.1 (by omega)
  · exact rowsOK_sound rows_254_279 i h.1 (by omega)
  · exact rowsOK_sound rows_279_305 i h.1 (by omega)
  · exact rowsOK_sound rows_305_333 i h.1 (by omega)
  · exact rowsOK_sound rows_333_363 i h.1 (by omega)
  · exact rowsOK_sound rows_363_395 i h.1 (by omega)
  · exact rowsOK_sound rows_395_430 i h.1 (by omega)
  · exact rowsOK_sound rows_430_469 i h.1 (by omega)
  · exact rowsOK_sound rows_469_514 i h.1 (by omega)
  · exact rowsOK_sound rows_514_570 i h.1 (by omega)
  · exact rowsOK_sound rows_570_651 i h.1 (by omega)
  · exact rowsOK_sound rows_651_759 i h.1 (by omega)


/-! ### From rows to pairwise -/

theorem pairwise_of_rows : ∀ l : List ℕ, (∀ i, i < l.length → rowOKOf l i = true) →
    l.Pairwise (fun a b => meetsSmall a b = true)
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
    refine List.Pairwise.cons ?_ (pairwise_of_rows t fun i hi => ?_)
    · have h0 := h 0 (by simp)
      simp only [rowOKOf, List.drop_zero, List.all_eq_true] at h0
      exact h0
    · have := h (i + 1) (by simp; omega)
      simpa [rowOKOf] using this

theorem octads_pairwise : octads.Pairwise (fun a b => meetsSmall a b = true) :=
  pairwise_of_rows octads fun i hi => all_rows i (octads_length ▸ hi)

/-! ### Bit masks as finsets -/

/-- The subset of `Fin 24` encoded by a mask. -/
def toFS (m : ℕ) : Finset (Fin 24) := univ.filter fun i => m.testBit i.val

theorem toFS_land (a b : ℕ) : toFS (a &&& b) = toFS a ∩ toFS b := by
  ext i
  simp [toFS]

theorem dropLow_odd {y : ℕ} (h : y % 2 = 1) : dropLow y = y - 1 := by
  unfold dropLow
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land]
  cases i with
  | zero =>
    have e : (y - 1) % 2 = 0 := by omega
    simp [Nat.testBit_zero, e]
  | succ k =>
    have e : (y - 1) / 2 = y / 2 := by omega
    rw [Nat.testBit_succ, Nat.testBit_succ, e, Bool.and_self]

theorem dropLow_even {y : ℕ} (h : y % 2 = 0) :
    dropLow y % 2 = 0 ∧ dropLow y / 2 = dropLow (y / 2) := by
  unfold dropLow
  constructor
  · have hb : (y &&& (y - 1)).testBit 0 = false := by
      rw [Nat.testBit_land]
      simp [Nat.testBit_zero, h]
    rw [Nat.testBit_zero] at hb
    simp only [decide_eq_false_iff_not] at hb
    omega
  · apply Nat.eq_of_testBit_eq
    intro i
    have e : (y - 1) / 2 = y / 2 - 1 := by omega
    rw [← Nat.testBit_succ, Nat.testBit_land, Nat.testBit_land, Nat.testBit_succ,
      Nat.testBit_succ, e]

theorem bitCount_dropLow (n y : ℕ) : bitCount n y ≤ bitCount n (dropLow y) + 1 := by
  induction n generalizing y with
  | zero => simp [bitCount]
  | succ n ih =>
    rw [bitCount, bitCount]
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · obtain ⟨h1, h2⟩ := dropLow_even h
      rw [h1, h2]
      have := ih (y / 2)
      omega
    · rw [dropLow_odd h]
      have e1 : (y - 1) % 2 = 0 := by omega
      have e2 : (y - 1) / 2 = y / 2 := by omega
      rw [e1, e2, h]
      omega

theorem bitCount_eq_sum (n x : ℕ) :
    bitCount n x = ∑ i : Fin n, if x.testBit i.val then 1 else 0 := by
  induction n generalizing x with
  | zero => simp [bitCount]
  | succ n ih =>
    rw [Fin.sum_univ_succ, bitCount, ih (x / 2)]
    congr 1
    · rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Nat.testBit_zero, h]
    · apply Finset.sum_congr rfl
      intro i _
      simp [Nat.testBit_succ]

theorem card_toFS (x : ℕ) : (toFS x).card = bitCount 24 x := by
  rw [bitCount_eq_sum, toFS, Finset.card_filter]

theorem card_toFS_le_four {x : ℕ} (h : dropLow (dropLow (dropLow (dropLow x))) = 0) :
    (toFS x).card ≤ 4 := by
  rw [card_toFS]
  have h1 := bitCount_dropLow 24 x
  have h2 := bitCount_dropLow 24 (dropLow x)
  have h3 := bitCount_dropLow 24 (dropLow (dropLow x))
  have h4 := bitCount_dropLow 24 (dropLow (dropLow (dropLow x)))
  have h5 : bitCount 24 0 = 0 := by decide
  rw [h, h5] at h4
  omega

/-! ### The blocks -/

/-- The `759` blocks, as a list. -/
def blockList : List (Finset (Fin 24)) := octads.map toFS

/-- The `759` blocks. -/
def blocks : Finset (Finset (Fin 24)) := blockList.toFinset

theorem blockList_pairwise : blockList.Pairwise fun B C => (B ∩ C).card ≤ 4 := by
  unfold blockList
  rw [List.pairwise_map]
  refine octads_pairwise.imp fun {a b} hab => ?_
  rw [← toFS_land]
  exact card_toFS_le_four (by simpa [meetsSmall] using hab)

theorem blocks_card_eight : ∀ B ∈ blocks, B.card = 8 := by
  intro B hB
  simp only [blocks, blockList, List.mem_toFinset, List.mem_map] at hB
  obtain ⟨m, hm, rfl⟩ := hB
  have := List.all_eq_true.mp weightsOK_true m hm
  simp only [beq_iff_eq] at this
  exact (card_toFS m).trans this

theorem blockList_nodup : blockList.Nodup := by
  refine blockList_pairwise.imp_of_mem ?_
  intro B C hB _ h heq
  subst heq
  have := blocks_card_eight B (List.mem_toFinset.mpr hB)
  rw [Finset.inter_self] at h
  omega

theorem blocks_card : blocks.card = 759 := by
  rw [blocks, List.toFinset_card_of_nodup blockList_nodup, blockList, List.length_map,
    octads_length]

theorem blocks_inter : ∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C → (B ∩ C).card ≤ 4 := by
  intro B hB C hC hne
  simp only [blocks, List.mem_toFinset] at hB hC
  have : Std.Symm fun B C : Finset (Fin 24) => (B ∩ C).card ≤ 4 :=
    ⟨fun _ _ h => by rwa [Finset.inter_comm]⟩
  exact blockList_pairwise.forall hB hC hne

/-! ### The double count -/

/-- `759` blocks of size `8` in a `24`-set that pairwise meet in at most `4` points cover every
`5`-set exactly once. -/
theorem cover_of_counts (bs : Finset (Finset (Fin 24))) (hcard : ∀ B ∈ bs, B.card = 8)
    (hinter : ∀ B ∈ bs, ∀ C ∈ bs, B ≠ C → (B ∩ C).card ≤ 4) (hnum : bs.card = 759) :
    ∀ R : Finset (Fin 24), R.card = 5 → (bs.filter (R ⊆ ·)).card = 1 := by
  intro R hR
  have hle : (bs.filter (R ⊆ ·)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro B hB C hC
    rw [Finset.mem_filter] at hB hC
    by_contra hne
    have h1 := hinter B hB.1 C hC.1 hne
    have := Finset.card_le_card (Finset.subset_inter hB.2 hC.2)
    omega
  have hdisj : (bs : Set (Finset (Fin 24))).PairwiseDisjoint (fun B => B.powersetCard 5) := by
    intro B hB C hC hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSB hSC
    rw [Finset.mem_powersetCard] at hSB hSC
    have h1 := hinter B hB C hC hne
    have := Finset.card_le_card (Finset.subset_inter hSB.1 hSC.1)
    omega
  have hU : bs.biUnion (fun B => B.powersetCard 5) = (univ : Finset (Fin 24)).powersetCard 5 := by
    apply Finset.eq_of_subset_of_card_le
    · intro S hS
      rw [Finset.mem_biUnion] at hS
      obtain ⟨B, _, hSB⟩ := hS
      rw [Finset.mem_powersetCard] at hSB ⊢
      exact ⟨Finset.subset_univ _, hSB.2⟩
    · rw [Finset.card_biUnion hdisj, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, Finset.sum_congr rfl (fun B hB => by
          rw [Finset.card_powersetCard, hcard B hB]), Finset.sum_const, hnum]
      decide
  have hR' : R ∈ bs.biUnion (fun B => B.powersetCard 5) := by
    rw [hU, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hR⟩
  rw [Finset.mem_biUnion] at hR'
  obtain ⟨B, hB, hRB⟩ := hR'
  rw [Finset.mem_powersetCard] at hRB
  have hpos : 0 < (bs.filter (R ⊆ ·)).card :=
    Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hRB.1⟩⟩
  omega

/-- The large Witt design. -/
def witt : SteinerSystems.SteinerSystem 5 8 24 where
  blocks := blocks
  block_card := blocks_card_eight
  cover_unique := cover_of_counts blocks blocks_card_eight blocks_inter blocks_card

end WittDesignS5824FC

namespace SteinerSystems

/--
**Existence of $S(5, 8, 24)$**: The large Witt design.

There exists a unique Steiner system $S(5, 8, 24)$, known as the large Witt design.
It was constructed by Witt (1938) and is closely related to the Mathieu group $M_{24}$.
This is one of only two known Steiner systems with $t = 5$.
-/
theorem steiner_system_5_8_24 : Nonempty S(5, 8, 24) :=
  ⟨WittDesignS5824FC.witt⟩

end SteinerSystems
