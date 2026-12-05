module

public import Mathlib

/-!
# Richards' incompatibility of the two Hardy–Littlewood conjectures

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Second_Hardy%E2%80%93Littlewood_conjecture);
[Ri74] Richards, Ian (1974). _On the Incompatibility of Two Conjectures Concerning Primes_.
Bull. Amer. Math. Soc. 80: 419–438.

Upstream statement: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/Wikipedia/HardyLittlewood.lean`, theorem
`not_first_and_secondHardyLittlewoodConjecture`. The definitions and the signature are copied
verbatim (the `@[category]`/`@[AMS]` attributes and the two open, `sorry`-valued conjectures are
omitted).

## Proof

The Hensley–Richards idea, with an explicit certificate of our own. `Incompatible.tupleL` is an
admissible 1411-tuple `0 = m₀ < ⋯ < m₁₄₁₀ = 11774` of even offsets (found by a greedy residue
sieve), while `π(11775) = 1409`.

* Admissibility: for every prime `3 ≤ q ≤ 1411` the list `Incompatible.missPairs` names a residue
  class mod `q` that the tuple misses; for `q > 1411` there are fewer than `q` offsets. Both the tuple
  facts and the count `π(11775) ≤ 1409` are checked by kernel `decide` (no `native_decide`).
* So every factor of the constant `C` is positive, and for `q > 11774` the factor is
  `(1 - K/q)/(1 - 1/q)^K` with `K = 1411`, whose logarithm is `O(K²/q²)`. The logarithms are
  summable, so `C = 2^1410 · exp(∑ log) > 0`. The integral `∫₂ⁿ dt / log^K t` is positive for
  `n ≥ 3`, so the first conjecture forbids `π_P` from vanishing identically: some prime
  constellation `p, p + m₁, …, p + m₁₄₁₀` exists (and `p ≥ 3`).
* With `x = p - 1`, `y = 11775`, the interval `(x, x + y]` contains the 1411 primes `p + mᵢ`, so
  `π(x + y) ≥ π(x) + 1411 > π(x) + π(y)`, contradicting the second conjecture.
-/

@[expose] public section

open Asymptotics Filter

open scoped Nat.Prime

namespace HardyLittlewood

/--
A prime constellation is a tuple $(p, p + m_1, \dots, p + m_k)$ such that the $m_i$ are
all positive even integers and every entry is a prime number.
-/
def IsPrimeConstellation {k : ℕ} (m : Fin k.succ → ℕ) (p : ℕ) : Prop :=
  m 0 = 0 ∧ (∀ i ≠ 0, 0 < m i ∧ Even (m i)) ∧ (∀ i, p + m i |>.Prime)

/--
A prime constellation is said to be admissible if its elements do not form a complete
set of residue classes with respect to any prime.
-/
def IsAdmissiblePrimeConstellation {k : ℕ} (m : Fin k.succ → ℕ) (p : ℕ) : Prop :=
  IsPrimeConstellation m p ∧ ∀ (q : ℕ), q.Prime → ¬(fun i => (p + m i : ZMod q)).Surjective

/--
The number of distinct residue classes amongst a tuple $(m_0, \dots, m_k)$ for a prime $q$.
-/
noncomputable def Nat.numResidues (q : ℕ) {k : ℕ} (m : Fin k.succ → ℕ) : ℕ :=
  Set.range (fun i => (m i : ZMod q)) |>.ncard

/--
For a given tuple $(m_1, \dots, m_k)$, this counts number of admissible
prime constellations $(p, p + m_1, \dots, p + m_k)$ where $p \leq n$.
-/
noncomputable def Nat.primeTupleCounting {k : ℕ} (m : Fin k.succ → ℕ) (n : ℕ) : ℕ :=
  open scoped Classical in
  Nat.count (IsAdmissiblePrimeConstellation m) n.succ

/--
The first Hardy–Littlewood conjecture for the tuple $(m_0, m_1, \dots, m_k)$: if $m_0 = 0$,
the $m_i$ ($i \neq 0$) are positive even integers, and the $m_i$ are pairwise distinct, then
$$
  \pi_P(n)\sim C_P\int_2^n\frac{dt}{\log^{k+1}t}.
$$
-/
def FirstHardyLittlewoodConjectureFor {k : ℕ} (m : Fin k.succ → ℕ) : Prop :=
  m 0 = 0 → (∀ i ≠ 0, Even (m i)) → Function.Injective m →
    let C : ℝ :=
      2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ
    let π_P : ℕ → ℝ := fun n => (Nat.primeTupleCounting m n : ℝ)
    π_P ~[atTop] fun n => C * ∫ t in (2)..n, 1 / t.log ^ k.succ

def SecondHardyLittlewoodConjectureFor (x y : ℕ) : Prop :=
  π (x + y) ≤ π x + π y


namespace Incompatible

/-- The offsets `0 = m₀ < m₁ < ⋯ < m₁₄₁₀ = 11774` (all even): an admissible 1411-tuple. -/
noncomputable def tupleL : List ℕ :=
  [0, 2, 6, 12, 14, 24, 26, 30, 44, 60, 62, 66, 74, 86, 90, 96, 102, 104, 110, 116,
  126, 132, 144, 146, 170, 180, 182, 210, 212, 216, 222, 224, 234, 236, 240, 264, 266, 282, 284, 290,
  294, 320, 336, 350, 354, 356, 360, 374, 380, 392, 396, 402, 404, 420, 426, 432, 434, 440, 444, 452,
  464, 474, 476, 492, 500, 504, 510, 522, 530, 534, 542, 546, 552, 576, 584, 594, 600, 602, 606, 614,
  630, 632, 642, 654, 662, 674, 686, 690, 702, 704, 710, 716, 720, 732, 740, 746, 756, 770, 776, 782,
  794, 810, 812, 822, 864, 866, 870, 872, 882, 884, 894, 900, 902, 914, 924, 926, 936, 944, 950, 966,
  972, 984, 986, 996, 1010, 1014, 1020, 1026, 1040, 1046, 1050, 1052, 1056, 1064, 1070, 1074, 1076, 1094, 1104, 1116,
  1122, 1124, 1130, 1134, 1136, 1140, 1152, 1166, 1196, 1200, 1202, 1214, 1224, 1232, 1244, 1272, 1284, 1290, 1302, 1316,
  1322, 1326, 1332, 1340, 1344, 1350, 1362, 1370, 1376, 1382, 1386, 1392, 1404, 1406, 1412, 1430, 1434, 1442, 1446, 1454,
  1460, 1470, 1482, 1490, 1496, 1512, 1514, 1536, 1542, 1544, 1556, 1560, 1566, 1574, 1592, 1596, 1610, 1620, 1622, 1626,
  1634, 1640, 1644, 1650, 1656, 1662, 1680, 1686, 1692, 1694, 1706, 1712, 1722, 1734, 1740, 1746, 1754, 1760, 1764, 1766,
  1782, 1784, 1794, 1796, 1802, 1812, 1820, 1824, 1826, 1830, 1832, 1844, 1854, 1860, 1872, 1886, 1890, 1910, 1916, 1920,
  1922, 1934, 1950, 1952, 1956, 1962, 1986, 1992, 1994, 2004, 2006, 2030, 2040, 2054, 2064, 2070, 2072, 2076, 2084, 2090,
  2096, 2102, 2114, 2124, 2130, 2156, 2162, 2172, 2174, 2186, 2190, 2196, 2202, 2216, 2226, 2240, 2244, 2250, 2264, 2270,
  2274, 2286, 2294, 2300, 2306, 2310, 2312, 2324, 2336, 2352, 2354, 2366, 2370, 2372, 2376, 2382, 2390, 2400, 2406, 2420,
  2424, 2432, 2442, 2450, 2462, 2466, 2480, 2484, 2492, 2504, 2510, 2526, 2534, 2544, 2546, 2574, 2576, 2580, 2582, 2600,
  2604, 2610, 2616, 2624, 2630, 2642, 2652, 2660, 2666, 2670, 2676, 2700, 2706, 2712, 2720, 2726, 2730, 2732, 2742, 2754,
  2756, 2762, 2774, 2786, 2790, 2796, 2820, 2834, 2840, 2844, 2846, 2852, 2856, 2862, 2876, 2882, 2886, 2900, 2910, 2912,
  2916, 2924, 2940, 2942, 2952, 2954, 2960, 2964, 2972, 2982, 2994, 3000, 3014, 3020, 3026, 3042, 3050, 3054, 3056, 3072,
  3084, 3086, 3096, 3110, 3122, 3126, 3146, 3164, 3170, 3174, 3180, 3182, 3204, 3206, 3210, 3212, 3216, 3224, 3236, 3240,
  3246, 3252, 3254, 3260, 3264, 3282, 3294, 3300, 3306, 3314, 3320, 3330, 3344, 3350, 3356, 3360, 3362, 3366, 3372, 3384,
  3390, 3392, 3402, 3414, 3416, 3422, 3432, 3434, 3444, 3446, 3456, 3474, 3476, 3492, 3512, 3516, 3534, 3542, 3554, 3560,
  3572, 3584, 3590, 3594, 3600, 3602, 3612, 3624, 3626, 3630, 3632, 3636, 3644, 3650, 3654, 3666, 3680, 3692, 3696, 3714,
  3716, 3720, 3722, 3726, 3740, 3752, 3756, 3762, 3770, 3776, 3780, 3782, 3786, 3792, 3800, 3806, 3810, 3822, 3824, 3852,
  3854, 3864, 3870, 3876, 3884, 3890, 3902, 3906, 3912, 3924, 3936, 3944, 3950, 3954, 3960, 3966, 3974, 3980, 3990, 3996,
  4002, 4004, 4010, 4022, 4046, 4052, 4056, 4064, 4100, 4104, 4112, 4130, 4134, 4140, 4142, 4160, 4164, 4172, 4176, 4182,
  4196, 4200, 4214, 4224, 4226, 4242, 4244, 4262, 4274, 4280, 4286, 4290, 4296, 4302, 4304, 4326, 4340, 4350, 4352, 4364,
  4370, 4382, 4386, 4400, 4416, 4422, 4430, 4434, 4436, 4452, 4464, 4470, 4472, 4494, 4496, 4500, 4512, 4514, 4524, 4536,
  4550, 4556, 4562, 4566, 4574, 4580, 4584, 4590, 4592, 4604, 4610, 4616, 4620, 4632, 4644, 4646, 4676, 4680, 4686, 4694,
  4704, 4706, 4710, 4722, 4724, 4734, 4736, 4742, 4766, 4770, 4772, 4776, 4794, 4800, 4802, 4812, 4814, 4820, 4836, 4844,
  4854, 4860, 4862, 4884, 4886, 4892, 4896, 4902, 4904, 4910, 4914, 4920, 4926, 4932, 4940, 4952, 4956, 4974, 4976, 4980,
  5000, 5016, 5022, 5024, 5040, 5046, 5052, 5054, 5060, 5084, 5094, 5100, 5102, 5112, 5120, 5124, 5126, 5144, 5150, 5166,
  5184, 5190, 5192, 5196, 5204, 5214, 5222, 5232, 5252, 5256, 5262, 5264, 5270, 5276, 5280, 5292, 5294, 5306, 5310, 5336,
  5340, 5352, 5360, 5364, 5366, 5372, 5396, 5420, 5432, 5436, 5456, 5460, 5472, 5484, 5492, 5516, 5520, 5540, 5556, 5562,
  5564, 5592, 5690, 5754, 5786, 5802, 5810, 5814, 5816, 5820, 5822, 5826, 5834, 5850, 5882, 5946, 6044, 6072, 6074, 6080,
  6092, 6096, 6116, 6120, 6132, 6144, 6152, 6164, 6176, 6180, 6200, 6204, 6212, 6216, 6240, 6270, 6272, 6276, 6284, 6296,
  6300, 6320, 6326, 6330, 6332, 6342, 6344, 6356, 6360, 6366, 6372, 6374, 6380, 6384, 6404, 6414, 6422, 6432, 6440, 6444,
  6446, 6452, 6470, 6480, 6486, 6492, 6510, 6512, 6516, 6524, 6534, 6536, 6542, 6552, 6564, 6576, 6582, 6584, 6596, 6606,
  6612, 6656, 6660, 6662, 6680, 6684, 6696, 6704, 6710, 6716, 6722, 6726, 6734, 6740, 6750, 6752, 6774, 6776, 6782, 6792,
  6800, 6816, 6822, 6824, 6834, 6836, 6842, 6846, 6860, 6866, 6870, 6894, 6902, 6912, 6914, 6926, 6930, 6932, 6942, 6944,
  6950, 6956, 6960, 6972, 6990, 7004, 7010, 7020, 7026, 7032, 7044, 7046, 7052, 7056, 7062, 7070, 7074, 7080, 7086, 7100,
  7104, 7112, 7122, 7124, 7136, 7140, 7142, 7154, 7164, 7166, 7172, 7184, 7200, 7202, 7206, 7220, 7230, 7236, 7250, 7254,
  7256, 7266, 7272, 7284, 7286, 7296, 7304, 7310, 7320, 7332, 7334, 7340, 7346, 7350, 7356, 7362, 7364, 7374, 7392, 7394,
  7406, 7410, 7412, 7436, 7440, 7454, 7460, 7464, 7472, 7476, 7502, 7506, 7524, 7532, 7536, 7542, 7544, 7550, 7572, 7574,
  7580, 7584, 7592, 7602, 7614, 7626, 7632, 7634, 7640, 7646, 7650, 7656, 7670, 7676, 7682, 7692, 7700, 7712, 7724, 7730,
  7734, 7746, 7752, 7760, 7766, 7772, 7784, 7800, 7814, 7826, 7830, 7836, 7844, 7850, 7854, 7856, 7866, 7874, 7880, 7884,
  7896, 7902, 7910, 7914, 7916, 7920, 7922, 7940, 7944, 7956, 7970, 7982, 7986, 7992, 8000, 8004, 8006, 8010, 8012, 8024,
  8034, 8036, 8042, 8052, 8064, 8066, 8070, 8076, 8082, 8094, 8102, 8120, 8124, 8126, 8144, 8160, 8162, 8180, 8190, 8192,
  8202, 8204, 8214, 8220, 8222, 8234, 8244, 8246, 8252, 8264, 8270, 8274, 8276, 8280, 8286, 8292, 8294, 8306, 8316, 8322,
  8330, 8336, 8342, 8354, 8372, 8376, 8382, 8384, 8390, 8400, 8406, 8412, 8420, 8424, 8426, 8430, 8432, 8454, 8456, 8462,
  8466, 8472, 8490, 8514, 8540, 8550, 8552, 8564, 8580, 8582, 8586, 8594, 8610, 8616, 8622, 8642, 8654, 8664, 8672, 8676,
  8682, 8684, 8690, 8694, 8696, 8712, 8714, 8720, 8724, 8726, 8736, 8750, 8754, 8760, 8774, 8780, 8784, 8792, 8796, 8804,
  8816, 8822, 8840, 8846, 8850, 8862, 8864, 8874, 8880, 8894, 8904, 8906, 8910, 8916, 8924, 8936, 8952, 8960, 8966, 8970,
  8976, 8984, 8994, 9002, 9012, 9020, 9026, 9032, 9036, 9044, 9054, 9056, 9060, 9062, 9072, 9090, 9092, 9110, 9126, 9132,
  9144, 9152, 9156, 9170, 9174, 9186, 9194, 9204, 9212, 9216, 9230, 9236, 9246, 9254, 9260, 9264, 9266, 9270, 9282, 9284,
  9300, 9312, 9324, 9326, 9336, 9342, 9350, 9362, 9366, 9372, 9384, 9392, 9396, 9410, 9420, 9434, 9440, 9446, 9450, 9462,
  9464, 9474, 9480, 9482, 9494, 9506, 9512, 9522, 9534, 9540, 9546, 9552, 9554, 9560, 9564, 9566, 9572, 9576, 9582, 9596,
  9606, 9620, 9630, 9632, 9642, 9644, 9650, 9674, 9680, 9684, 9686, 9702, 9714, 9716, 9726, 9746, 9750, 9776, 9782, 9792,
  9804, 9806, 9810, 9812, 9816, 9824, 9834, 9840, 9842, 9852, 9870, 9872, 9876, 9882, 9890, 9894, 9896, 9902, 9914, 9924,
  9930, 9942, 9944, 9950, 9956, 9980, 9984, 9986, 9992, 9996, 10002, 10010, 10014, 10016, 10022, 10026, 10040, 10044, 10062, 10070,
  10076, 10080, 10092, 10094, 10100, 10104, 10122, 10124, 10140, 10146, 10166, 10176, 10182, 10194, 10202, 10206, 10224, 10230, 10232, 10244,
  10250, 10254, 10260, 10266, 10274, 10286, 10292, 10296, 10304, 10310, 10314, 10322, 10334, 10346, 10352, 10356, 10364, 10370, 10380, 10386,
  10392, 10404, 10412, 10422, 10430, 10434, 10436, 10440, 10470, 10484, 10496, 10502, 10506, 10512, 10514, 10520, 10532, 10560, 10562, 10566,
  10572, 10580, 10584, 10586, 10590, 10596, 10604, 10610, 10616, 10622, 10626, 10640, 10650, 10652, 10664, 10670, 10692, 10700, 10710, 10712,
  10722, 10730, 10734, 10736, 10752, 10754, 10764, 10766, 10770, 10772, 10794, 10814, 10824, 10826, 10842, 10854, 10860, 10866, 10880, 10890,
  10896, 10904, 10916, 10920, 10926, 10932, 10934, 10946, 10950, 10962, 10974, 10976, 10982, 10994, 11004, 11006, 11022, 11030, 11034, 11036,
  11042, 11046, 11052, 11060, 11084, 11094, 11102, 11106, 11112, 11114, 11126, 11132, 11136, 11144, 11160, 11162, 11172, 11184, 11192, 11196,
  11202, 11204, 11210, 11216, 11232, 11234, 11244, 11256, 11262, 11276, 11280, 11282, 11286, 11310, 11316, 11324, 11342, 11346, 11352, 11354,
  11370, 11372, 11396, 11400, 11402, 11412, 11414, 11424, 11426, 11454, 11456, 11466, 11484, 11490, 11492, 11504, 11510, 11520, 11526, 11532,
  11534, 11540, 11546, 11550, 11562, 11570, 11574, 11576, 11610, 11612, 11622, 11630, 11634, 11636, 11652, 11654, 11672, 11682, 11690, 11696,
  11702, 11730, 11732, 11742, 11744, 11750, 11756, 11760, 11762, 11766, 11774]

/-- Missed residue classes, chunk 0. -/
noncomputable def missPairs0 : List (ℕ × ℕ) :=
  [(3, 1), (5, 3), (7, 1), (11, 10), (13, 7), (17, 4), (19, 4), (23, 22), (29, 18), (31, 21),
  (37, 9), (41, 37), (43, 13), (47, 37), (53, 41), (59, 36), (61, 23), (67, 56), (71, 67), (73, 51),
  (79, 51), (83, 8), (89, 33), (97, 95), (101, 61)]

/-- Missed residue classes, chunk 1. -/
noncomputable def missPairs1 : List (ℕ × ℕ) :=
  [(103, 50), (107, 40), (109, 41), (113, 7), (127, 1), (131, 64), (137, 98), (139, 34), (149, 64), (151, 97),
  (157, 10), (163, 147), (167, 145), (173, 55), (179, 113), (181, 84), (191, 142), (193, 70), (197, 122), (199, 152),
  (211, 148), (223, 72), (227, 161), (229, 115), (233, 15)]

/-- Missed residue classes, chunk 2. -/
noncomputable def missPairs2 : List (ℕ × ℕ) :=
  [(239, 85), (241, 93), (251, 78), (257, 189), (263, 154), (269, 237), (271, 249), (277, 220), (281, 82), (283, 232),
  (293, 4), (307, 34), (311, 310), (313, 291), (317, 207), (331, 184), (337, 101), (347, 331), (349, 128), (353, 209),
  (359, 165), (367, 301), (373, 303), (379, 313), (383, 131)]

/-- Missed residue classes, chunk 3. -/
noncomputable def missPairs3 : List (ℕ × ℕ) :=
  [(389, 385), (397, 267), (401, 230), (409, 217), (419, 270), (421, 164), (431, 128), (433, 195), (439, 407), (443, 412),
  (449, 54), (457, 188), (461, 178), (463, 158), (467, 28), (479, 27), (487, 19), (491, 5), (499, 167), (503, 55),
  (509, 7), (521, 245), (523, 160), (541, 245), (547, 4)]

/-- Missed residue classes, chunk 4. -/
noncomputable def missPairs4 : List (ℕ × ℕ) :=
  [(557, 34), (563, 89), (569, 35), (571, 73), (577, 45), (587, 64), (593, 67), (599, 37), (601, 3), (607, 32),
  (613, 20), (617, 28), (619, 45), (631, 18), (641, 119), (643, 20), (647, 48), (653, 7), (659, 21), (661, 31),
  (673, 32), (677, 19), (683, 83), (691, 8), (701, 77)]

/-- Missed residue classes, chunk 5. -/
noncomputable def missPairs5 : List (ℕ × ℕ) :=
  [(709, 21), (719, 18), (727, 17), (733, 21), (739, 3), (743, 16), (751, 4), (757, 5), (761, 7), (769, 16),
  (773, 1), (787, 8), (797, 1), (809, 9), (811, 7), (821, 9), (823, 17), (827, 9), (829, 1), (839, 3),
  (853, 3), (857, 22), (859, 18), (863, 16), (877, 19)]

/-- Missed residue classes, chunk 6. -/
noncomputable def missPairs6 : List (ℕ × ℕ) :=
  [(881, 5), (883, 4), (887, 11), (907, 13), (911, 17), (919, 1), (929, 16), (937, 11), (941, 7), (947, 9),
  (953, 15), (967, 35), (971, 9), (977, 13), (983, 7), (991, 8), (997, 1), (1009, 8), (1013, 5), (1019, 11),
  (1021, 4), (1031, 7), (1033, 20), (1039, 3), (1049, 10)]

/-- Missed residue classes, chunk 7. -/
noncomputable def missPairs7 : List (ℕ × ℕ) :=
  [(1051, 8), (1061, 4), (1063, 8), (1069, 13), (1087, 8), (1091, 7), (1093, 8), (1097, 1), (1103, 7), (1109, 1),
  (1117, 1), (1123, 9), (1129, 9), (1151, 17), (1153, 1), (1163, 9), (1171, 1), (1181, 1), (1187, 1), (1193, 1),
  (1201, 3), (1213, 4), (1217, 1), (1223, 7), (1229, 1)]

/-- Missed residue classes, chunk 8. -/
noncomputable def missPairs8 : List (ℕ × ℕ) :=
  [(1231, 7), (1237, 1), (1249, 1), (1259, 7), (1277, 1), (1279, 1), (1283, 4), (1289, 5), (1291, 1), (1297, 3),
  (1301, 13), (1303, 7), (1307, 5), (1319, 5), (1321, 9), (1327, 1), (1361, 3), (1367, 5), (1373, 4), (1381, 3),
  (1399, 1), (1409, 5)]

/-- For each prime `3 ≤ q ≤ 1411`, a residue class mod `q` missed by `tupleL`. -/
noncomputable def missPairs : List (ℕ × ℕ) :=
  missPairs0 ++ missPairs1 ++ missPairs2 ++ missPairs3 ++ missPairs4 ++ missPairs5 ++ missPairs6 ++ missPairs7 ++ missPairs8

/-- A Boolean primality filter that every prime passes (trial division by `2 ≤ d ≤ 108`). -/
def isPrimeB (x : ℕ) : Bool :=
  2 ≤ x && (List.range' 2 107).all (fun d => d == x || x % d != 0)

set_option maxRecDepth 100000 in
theorem len_tuple : tupleL.length = 1411 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chain_tuple : tupleL.IsChain (· < ·) := by decide +kernel

set_option maxRecDepth 100000 in
theorem even_tuple : (tupleL.all fun x => x % 2 == 0 && x ≤ 11774) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem miss_ok0 :
    (missPairs0.all fun p => decide (p.2 < p.1) && tupleL.all fun x => x % p.1 != p.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem miss_ok1 :
    (missPairs1.all fun p => decide (p.2 < p.1) && tupleL.all fun x => x % p.1 != p.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem miss_ok2 :
    (missPairs2.all fun p => decide (p.2 < p.1) && tupleL.all fun x => x % p.1 != p.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem miss_ok3 :
    (missPairs3.all fun p => decide (p.2 < p.1) && tupleL.all fun x => x % p.1 != p.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem miss_ok4 :
    (missPairs4.all fun p => decide (p.2 < p.1) && tupleL.all fun x => x % p.1 != p.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem miss_ok5 :
    (missPairs5.all fun p => decide (p.2 < p.1) && tupleL.all fun x => x % p.1 != p.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem miss_ok6 :
    (missPairs6.all fun p => decide (p.2 < p.1) && tupleL.all fun x => x % p.1 != p.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem miss_ok7 :
    (missPairs7.all fun p => decide (p.2 < p.1) && tupleL.all fun x => x % p.1 != p.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem miss_ok8 :
    (missPairs8.all fun p => decide (p.2 < p.1) && tupleL.all fun x => x % p.1 != p.2) = true := by
  decide +kernel

theorem miss_ok :
    (missPairs.all fun p => decide (p.2 < p.1) && tupleL.all fun x => x % p.1 != p.2) = true := by
  simp only [missPairs, List.all_append, miss_ok0, miss_ok1, miss_ok2, miss_ok3, miss_ok4, miss_ok5,
    miss_ok6, miss_ok7, miss_ok8, Bool.and_self]

set_option maxRecDepth 100000 in
theorem primes_in_pairs :
    ∀ q < 1412, 3 ≤ q → isPrimeB q = true → q ∈ missPairs.map Prod.fst := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem count_B : ((Finset.range 11776).filter (fun x => isPrimeB x = true)).card = 1409 := by
  decide +kernel

theorem isPrimeB_of_prime {x : ℕ} (hx : x.Prime) : isPrimeB x = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq]
  refine ⟨hx.two_le, fun d hd => ?_⟩
  rw [List.mem_range'_1] at hd
  by_cases h : d = x
  · exact Or.inl h
  · right
    intro h0
    have := hx.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0)
    omega

/-- `π(11775) ≤ 1409` (in fact `= 1409`). -/
theorem primeCounting_le : π 11775 ≤ 1409 := by
  have h : π 11775 = ((Finset.range 11776).filter (fun x => x.Prime)).card := by
    simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [h, ← count_B]
  refine Finset.card_le_card (fun x hx => ?_)
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, isPrimeB_of_prime hx.2⟩

/-- The tuple as a function on `Fin 1411`. -/
noncomputable def mT (i : Fin (Nat.succ 1410)) : ℕ := tupleL[i.1]'(by rw [len_tuple]; exact i.2)

theorem mT_mem (i : Fin (Nat.succ 1410)) : mT i ∈ tupleL := List.getElem_mem _

theorem mT_even_le (i : Fin (Nat.succ 1410)) : mT i % 2 = 0 ∧ mT i ≤ 11774 := by
  have := List.all_eq_true.1 even_tuple _ (mT_mem i)
  simpa using this

theorem mT_strictMono : StrictMono mT := by
  intro i j hij
  have hp := List.isChain_iff_pairwise.1 chain_tuple
  exact List.pairwise_iff_getElem.1 hp i.1 j.1 _ _ hij

theorem mT_zero : mT 0 = 0 := rfl

theorem mT_injective : Function.Injective mT := mT_strictMono.injective

theorem mT_pos {i : Fin (Nat.succ 1410)} (hi : i ≠ 0) : 0 < mT i := by
  rw [← mT_zero]
  exact mT_strictMono (Fin.pos_iff_ne_zero.2 hi)

theorem mT_even (i : Fin (Nat.succ 1410)) : Even (mT i) := Nat.even_iff.2 (mT_even_le i).1

theorem mT_lt (i : Fin (Nat.succ 1410)) : mT i < 11775 := by
  have := (mT_even_le i).2
  omega

theorem exists_missed {q : ℕ} (hp : q.Prime) (h3 : 3 ≤ q) (hq : q ≤ 1411) :
    ∃ r < q, ∀ i, mT i % q ≠ r := by
  have hmem : q ∈ missPairs.map Prod.fst :=
    primes_in_pairs q (by omega) h3 (isPrimeB_of_prime hp)
  obtain ⟨⟨q', r⟩, hpr, rfl⟩ := List.mem_map.1 hmem
  have h := List.all_eq_true.1 miss_ok _ hpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨r, h.1, fun i => h.2 _ (mT_mem i)⟩

theorem numResidues_lt {q : ℕ} (hp : q.Prime) (h3 : 3 ≤ q) : Nat.numResidues q mT < q := by
  have : NeZero q := ⟨by omega⟩
  unfold Nat.numResidues
  by_cases hq : q ≤ 1411
  · obtain ⟨r, hrq, hr⟩ := exists_missed hp h3 hq
    have hsub : Set.range (fun i => (mT i : ZMod q)) ⊂ Set.univ := by
      refine Set.ssubset_univ_iff.2 fun h => ?_
      have hr' : (r : ZMod q) ∈ Set.range (fun i => (mT i : ZMod q)) := h ▸ Set.mem_univ _
      obtain ⟨i, hi⟩ := hr'
      apply hr i
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hi
      rwa [Nat.mod_eq_of_lt hrq] at this
    calc _ < (Set.univ : Set (ZMod q)).ncard := Set.ncard_lt_ncard hsub
      _ = q := by rw [Set.ncard_univ, Nat.card_zmod]
  · calc _ ≤ (Set.univ : Set (Fin (Nat.succ 1410))).ncard := by
          rw [← Set.image_univ]
          exact Set.ncard_image_le
      _ = 1411 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ < q := by omega

theorem numResidues_eq {q : ℕ} (hq : 11774 < q) : Nat.numResidues q mT = 1411 := by
  have : NeZero q := ⟨by omega⟩
  unfold Nat.numResidues
  have hinj : Function.Injective (fun i => (mT i : ZMod q)) := by
    intro i j h
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rw [Nat.mod_eq_of_lt (by have := mT_lt i; omega),
      Nat.mod_eq_of_lt (by have := mT_lt j; omega)] at this
    exact mT_injective this
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The Euler factor of the constant `C` at `q`. -/
noncomputable def fac (q : ℕ) : ℝ :=
  (1 - (Nat.numResidues q mT : ℝ) / q) / (1 - 1 / q) ^ (Nat.succ 1410)

theorem fac_pos {q : ℕ} (hp : q.Prime) (h3 : 3 ≤ q) : 0 < fac q := by
  unfold fac
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 : ((Nat.numResidues q mT : ℕ) : ℝ) < q := by exact_mod_cast numResidues_lt hp h3
  apply div_pos
  · rw [sub_pos, div_lt_one hq]
    exact h1
  · apply pow_pos
    rw [sub_pos, div_lt_one hq]
    exact_mod_cast (by omega : 1 < q)

theorem abs_add_log_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    |x + Real.log (1 - x)| ≤ 2 * x ^ 2 := by
  have hx : |x| < 1 := by rw [abs_of_nonneg h0]; linarith
  have := Real.abs_log_sub_add_sum_range_le hx 1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, pow_one, div_one,
    abs_of_nonneg h0] at this
  calc _ ≤ x ^ 2 / (1 - x) := this
    _ ≤ 2 * x ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]

theorem abs_log_fac_le {q : ℕ} (hq : 11774 < q) :
    |Real.log (fac q)| ≤ 4 * 1411 ^ 2 * (1 / (q : ℝ) ^ 2) := by
  have hqR : (11774 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  unfold fac
  rw [numResidues_eq hq]
  push_cast
  set b : ℝ := 1 / (q : ℝ) with hb
  have hab : (1411 : ℝ) / q = 1411 * b := by rw [hb]; ring
  rw [hab]
  have hb0 : 0 ≤ b := by positivity
  have hb1 : 1411 * b ≤ 1 / 2 := by
    rw [hb, ← mul_div_assoc, mul_one, div_le_iff₀ hq0]; linarith
  have hpa : 0 < 1 - 1411 * b := by linarith
  have hpb : 0 < 1 - b := by linarith
  rw [Real.log_div hpa.ne' (pow_pos hpb _).ne', Real.log_pow]
  have e1 := abs_add_log_one_sub_le (by positivity) hb1
  have e2 := abs_add_log_one_sub_le hb0 (by linarith)
  have key : Real.log (1 - 1411 * b) - ((Nat.succ 1410 : ℕ) : ℝ) * Real.log (1 - b) =
      (1411 * b + Real.log (1 - 1411 * b)) - 1411 * (b + Real.log (1 - b)) := by
    push_cast; ring
  have hqb : 1 / (q : ℝ) ^ 2 = b ^ 2 := by rw [hb, div_pow, one_pow]
  rw [key, hqb]
  calc _ ≤ |1411 * b + Real.log (1 - 1411 * b)| + |1411 * (b + Real.log (1 - b))| :=
        abs_sub _ _
    _ ≤ 2 * (1411 * b) ^ 2 + 1411 * (2 * b ^ 2) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1411)]
        gcongr
    _ ≤ 4 * 1411 ^ 2 * b ^ 2 := by nlinarith [sq_nonneg b]

theorem tprod_pos : 0 < ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}), fac q := by
  have hpos : ∀ q : { q : ℕ // q.Prime ∧ 3 ≤ q}, 0 < fac q := fun q => fac_pos q.2.1 q.2.2
  have hsum : Summable fun q : { q : ℕ // q.Prime ∧ 3 ≤ q} => Real.log (fac q) := by
    have hg : Summable fun q : { q : ℕ // q.Prime ∧ 3 ≤ q} =>
        4 * 1411 ^ 2 * (1 / ((q : ℕ) : ℝ) ^ 2) :=
      ((Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective
        Subtype.val_injective).mul_left _
    refine Summable.of_norm_bounded_eventually hg ?_
    have hfin : {q : { q : ℕ // q.Prime ∧ 3 ≤ q} | ¬ (11774 < q.1)}.Finite := by
      refine ((Set.finite_Iic 11774).preimage Subtype.val_injective.injOn).subset ?_
      intro q hq
      exact not_lt.1 hq
    filter_upwards [Filter.eventually_cofinite.2 hfin] with q hq
    rw [Real.norm_eq_abs]
    exact abs_log_fac_le hq
  rw [← Real.rexp_tsum_eq_tprod hpos hsum]
  exact Real.exp_pos _

theorem integral_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < ∫ t in (2 : ℝ)..(n : ℝ), 1 / t.log ^ (Nat.succ 1410) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ hn'
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hn'.le]
    refine continuousOn_const.div ((Real.continuousOn_log.mono ?_).pow _) ?_
    · intro t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [ht.1]
    · intro t ht
      exact pow_ne_zero _ (Real.log_pos (by linarith [ht.1])).ne'
  · intro t ht
    exact one_div_pos.2 (pow_pos (Real.log_pos (by linarith [ht.1])) _)

/-- Under the first conjecture, the tuple `mT` has a prime constellation. -/
theorem exists_constellation (h1 : FirstHardyLittlewoodConjectureFor mT) :
    ∃ p, IsAdmissiblePrimeConstellation mT p := by
  have h := h1 mT_zero (fun i _ => mT_even i) mT_injective
  simp only at h
  by_contra hne
  simp only [not_exists] at hne
  have hzero : (fun n => (Nat.primeTupleCounting mT n : ℝ)) = fun _ => 0 := by
    funext n
    have h0 : Nat.primeTupleCounting mT n = 0 := by
      unfold Nat.primeTupleCounting
      classical
      convert Nat.count_of_forall_not (p := IsAdmissiblePrimeConstellation mT) (n := n.succ)
        (fun p _ => hne p)
    rw [h0, Nat.cast_zero]
  rw [hzero] at h
  have hev := Asymptotics.isEquivalent_zero_iff_eventually_zero.1 h.symm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have hval := hN (max N 3) (le_max_left _ _)
  simp only [Pi.zero_apply] at hval
  have hC : (0 : ℝ) < 2 ^ 1410 * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}), fac q :=
    mul_pos (by positivity) tprod_pos
  exact (mul_pos hC (integral_pos (le_max_right N 3))).ne' hval

end Incompatible

set_option linter.unusedVariables false in
/-- Richards [Ri74] showed that only one of the two Hardy-Littlewood conjectures can be true.

[Ri74] Richards, Ian (1974). _On the Incompatibility of Two Conjectures Concerning Primes_. Bull. Amer. Math. Soc. 80: 419–438.
-/
theorem not_first_and_secondHardyLittlewoodConjecture :
    (∀ {k : ℕ} (m : Fin k.succ → ℕ), FirstHardyLittlewoodConjectureFor m) →
      ¬(∀ {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y), SecondHardyLittlewoodConjectureFor x y) := by
  intro h1 h2
  obtain ⟨⟨-, -, hp⟩, -⟩ := (Incompatible.exists_constellation (h1 Incompatible.mT)).choose_spec
  set p := (Incompatible.exists_constellation (h1 Incompatible.mT)).choose
  have hp3 : 3 ≤ p := by
    have h0 := hp 0
    rw [Incompatible.mT_zero, add_zero] at h0
    have hle := h0.two_le
    by_contra hlt
    have hp2 : p = 2 := by omega
    have hev : Even (p + Incompatible.mT 1) := by
      rw [hp2]
      exact even_two.add (Incompatible.mT_even 1)
    have h2' := (hp 1).even_iff.1 hev
    have := Incompatible.mT_pos (i := 1) (by decide)
    omega
  have hsec := h2 (x := p - 1) (y := 11775) (by omega) (by norm_num)
  unfold SecondHardyLittlewoodConjectureFor at hsec
  have hpi : ∀ n, π n = Nat.count Nat.Prime (n + 1) := fun n => rfl
  have hy := Incompatible.primeCounting_le
  rw [hpi] at hy
  rw [hpi, hpi, hpi, show p - 1 + 11775 + 1 = p + 11775 by omega,
    show p - 1 + 1 = p by omega, Nat.count_add] at hsec
  have hlow : 1411 ≤ Nat.count (fun j => (p + j).Prime) 11775 := by
    rw [Nat.count_eq_card_filter_range]
    calc 1411 = (Finset.univ.image Incompatible.mT).card := by
          rw [Finset.card_image_of_injective _ Incompatible.mT_injective]
          simp
      _ ≤ _ := Finset.card_le_card (fun x hx => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Incompatible.mT_lt i), hp i⟩)
  omega

end HardyLittlewood
