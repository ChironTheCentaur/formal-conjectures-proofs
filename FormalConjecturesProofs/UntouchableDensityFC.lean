module

public import FormalConjecturesProofs.Erdos418CototientFC
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Untouchable numbers have lower density at least `0.06` (Chen–Zhao)

Target statement copied verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`
(identical on `main` 2026-12-08), `FormalConjectures/Wikipedia/UntouchableNumber.lean`:

* `UntouchableNumber.chen_zhao_untouchable_lower_density`:
  `(6 / 100 : ℝ) ≤ Set.lowerDensity {m : ℕ | m.IsUntouchable}`.

`Nat.IsUntouchable`, `Set.partialDensity` and `Set.lowerDensity` are reused from
`FormalConjecturesProofs.Erdos418CototientFC` (copied there verbatim from the same commit), as are
the Erdős 418 `sigma` lemmas (`sd`, `sigma_mul_le`, `IsRare`, `rare_small`, `primes_small`,
`cubes_small`, ...).

*References:*
- [Wikipedia: Untouchable number](https://en.wikipedia.org/wiki/Untouchable_number)
- P. Erdős (1973), *Elem. Math.* **28**, 83–86.
- W. D. Banks and F. Luca (2005), *Colloq. Math.* **103**, 27–32 (the `1/48` bound).
- Y.-G. Chen and Q.-Q. Zhao (2011), *Publ. Math. Debrecen* **78**, 439–442 (the `0.06` bound).

## Status: DONE (no hypotheses)

`chen_zhao_untouchable_lower_density` is proved with the upstream statement verbatim, Mathlib only,
standard axioms. The counting argument is first proved from `SigmaDvdAlmostAll q` for
`q ∈ {3, 5, 7, 11}` (almost every `n` has `q ∣ σ(n)`), as
`chen_zhao_untouchable_lower_density_of_sigmaDvdAlmostAll`; that hypothesis is then discharged for
every `q ≥ 1` (`sigmaDvdAlmostAll`):

* `not_summable_prime_inv_residueClass`: `Σ_{p ≡ a (q)} 1/p = ∞` for invertible `a`, derived from
  Mathlib's `LSeries_residueClass_lower_bound` (`Σ_{n ≡ a} Λ(n)/n^x ≥ φ(q)⁻¹/(x-1) - C`) by cutting
  a tail of size `< φ(q)⁻¹/2` and using `log p ≤ p^(x-1)/(x-1)`.
* `dvd_sigma_of_exact`: if a prime `p ≡ -1 (mod q)` divides `n` exactly then `q ∣ p + 1 ∣ σ(n)`.
* `sieve_count`: the `n < X` divisible exactly by no prime of a finite set `S` number at most
  `X ∏_{p ∈ S} (1 - (p-1)/p²) + ∏ p²` (Chinese remainder theorem, `crt_list`), and the product is
  at most `exp(-Σ_{p ∈ S} 1/(2p))`, which is arbitrarily small.

## Proof outline (own route; the Chen–Zhao paper was not accessible)

* Targets are `m < x` in the even classes `r (mod 4620)`, `4620 = 4·3·5·7·11`. If `m = s(n)`
  (`s = σ - id`) then (`preimage_cases`) either `n` is an odd square (`s` odd otherwise: `o(x)`
  preimages, as in Erdős 418), or `n` is even with `n < 2x` and: `4 ∤ σ(odd part)` (`IsRare`,
  `o(x)`), or some `q ∈ {3,5,7,11}` has `q ∤ σ(n)` (`o(x)` by the hypothesis), or
  `4620 ∣ σ(n)`, which forces `n ≡ -r (mod 4620)`.
* For `n` in a class `d (mod 4620)` (`d` even), `s(n) < x` gives `n < x·ρ/(1-ρ)` with
  `ρ = D/σ(D)`, `D = gcd(n, L')`, `L' = 2^8 3^4 5^3 7^2 11^2 13^2 ∏_{17≤p≤199} p`, since
  `σ(n)/n ≥ σ(D)/D` (`sigma_mul_le`). Grouping `n` by `n mod L'` and using
  `ρ/(1-ρ) ≤ Σ_{k=1}^{12} ρ^k + 3ρ^13` (`ρ ≤ 2/3`), the count is at most
  `x · Σ_k A_k(d) + L'` with `A_k(d)` the average of `ρ^k` over the residues of the class
  (`class_count`).
* `ρ^k` is multiplicative over the prime-power factors of `L'`, so by the Chinese remainder
  theorem (`crt_list`) `A_k(d)` is a product of 46 local averages (`AvgR_le`). These are bounded by
  `decide +kernel` against decimal constants (`bigProd_le`, `loc*_le`), and the total over the 26
  good residue types is checked by the kernel to be at least `0.06025` (`final_num`).
* Hence `#{untouchable m < x} ≥ 0.06025 x - o(x) - O(1)` (`untouchable_count`), and the lower
  density is at least `0.06`.

The certified sum is about `0.06044` with these parameters (the kernel checks `≥ 0.06025`; the
limit of this method with modulus `4620` is about `0.0607`). Banks–Luca's `1/48` is the same
argument with modulus `12` and `L' = 12`.
-/

@[expose] public section

open scoped ArithmeticFunction.sigma
open Finset Erdos418

namespace UntouchableNumber

/-! ### Data and the kernel-checked numeric certificate -/

/-- `g / σ(g)` for `g` a power of the prime `p`, as a rational: `g (p - 1) / (g p - 1)`. -/
def ratioQ (p g : ℕ) : ℚ := ((g : ℚ) * ((p : ℚ) - 1)) / ((g : ℚ) * p - 1)

/-- Local sum over residues `j < p^c` with `j ≡ a (mod m)` of `(g / σ g)^k`, `g = gcd(j, p^c)`. -/
def locSum (p c m a k : ℕ) : ℚ :=
  ∑ j ∈ range (p ^ c), if j % m = a then ratioQ p (Nat.gcd j (p ^ c)) ^ k else 0

/-- The primes `17 ≤ p ≤ 199`. -/
def bigPrimes : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
   109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

/-- Local data `(p, c, m)`: prime `p`, exponent cap `c` (modulus `p^c`), target modulus `m`. -/
def smallTs : List (ℕ × ℕ × ℕ) :=
  [(2, 8, 4), (3, 4, 3), (5, 3, 5), (7, 2, 7), (11, 2, 11), (13, 2, 1)]

def bigTs : List (ℕ × ℕ × ℕ) := bigPrimes.map fun p => (p, 1, 1)

def allTs : List (ℕ × ℕ × ℕ) := smallTs ++ bigTs

/-- The modulus `p^c` of a local datum. -/
def qOf (t : ℕ × ℕ × ℕ) : ℕ := t.1 ^ t.2.1

/-- The big period `L' = 2^8 3^4 5^3 7^2 11^2 13^2 ∏_{17 ≤ p ≤ 199} p`. -/
def Lp : ℕ := (allTs.map qOf).prod

/-- The target modulus `4620 = 4 · 3 · 5 · 7 · 11`. -/
def Mm : ℕ := 4620

/-- Local average of `(g/σ g)^k` at `t` in the class `d (mod m)`. -/
def locAvg (t : ℕ × ℕ × ℕ) (d k : ℕ) : ℚ := locSum t.1 t.2.1 t.2.2 (d % t.2.2) k / qOf t

/-- Product of the local averages over the big primes. -/
def bigProd (k : ℕ) : ℚ := (bigTs.map fun t => locAvg t 0 k).prod

/-- Kernel-checked decimal upper bounds (denominator `10^12`). -/
def chat : ℕ → ℚ
  | 1 => (984879652303 : ℚ) / 1000000000000
  | 2 => (970499762175 : ℚ) / 1000000000000
  | 3 => (956814612918 : ℚ) / 1000000000000
  | 4 => (943781806920 : ℚ) / 1000000000000
  | 5 => (931361991060 : ℚ) / 1000000000000
  | 6 => (919518607463 : ℚ) / 1000000000000
  | 7 => (908217667037 : ℚ) / 1000000000000
  | 8 => (897427543514 : ℚ) / 1000000000000
  | 9 => (887118785949 : ℚ) / 1000000000000
  | 10 => (877263947863 : ℚ) / 1000000000000
  | 11 => (867837431408 : ℚ) / 1000000000000
  | 12 => (858815345099 : ℚ) / 1000000000000
  | 13 => (850175373809 : ℚ) / 1000000000000
  | _ => 1

/-- Kernel-checked decimal upper bounds (denominator `10^12`). -/
def fhat0_2 : ℕ → ℚ
  | 1 => (136682184307 : ℚ) / 1000000000000
  | 2 => (74898637448 : ℚ) / 1000000000000
  | 3 => (41134326136 : ℚ) / 1000000000000
  | 4 => (22640121444 : ℚ) / 1000000000000
  | 5 => (12487337511 : ℚ) / 1000000000000
  | 6 => (6901576092 : ℚ) / 1000000000000
  | 7 => (3821930395 : ℚ) / 1000000000000
  | 8 => (2120511147 : ℚ) / 1000000000000
  | 9 => (1178657810 : ℚ) / 1000000000000
  | 10 => (656280692 : ℚ) / 1000000000000
  | 11 => (366025295 : ℚ) / 1000000000000
  | 12 => (204464018 : ℚ) / 1000000000000
  | 13 => (114385738 : ℚ) / 1000000000000
  | _ => 1

/-- Kernel-checked decimal upper bounds (denominator `10^12`). -/
def fhat0_3 : ℕ → ℚ
  | 1 => (242879847426 : ℚ) / 1000000000000
  | 2 => (177285367569 : ℚ) / 1000000000000
  | 3 => (129626234780 : ℚ) / 1000000000000
  | 4 => (94933703654 : ℚ) / 1000000000000
  | 5 => (69634368497 : ℚ) / 1000000000000
  | 6 => (51152911021 : ℚ) / 1000000000000
  | 7 => (37629482147 : ℚ) / 1000000000000
  | 8 => (27718206623 : ℚ) / 1000000000000
  | 9 => (20443215511 : ℚ) / 1000000000000
  | 10 => (15095560633 : ℚ) / 1000000000000
  | 11 => (11159243674 : ℚ) / 1000000000000
  | 12 => (8258024207 : ℚ) / 1000000000000
  | 13 => (6117089388 : ℚ) / 1000000000000
  | _ => 1

/-- Kernel-checked decimal upper bounds (denominator `10^12`). -/
def fhat0_5 : ℕ → ℚ
  | 1 => (165550041357 : ℚ) / 1000000000000
  | 2 => (137059189044 : ℚ) / 1000000000000
  | 3 => (113491908836 : ℚ) / 1000000000000
  | 4 => (93993504632 : ℚ) / 1000000000000
  | 5 => (77858371768 : ℚ) / 1000000000000
  | 6 => (64503854545 : ℚ) / 1000000000000
  | 7 => (53448712923 : ℚ) / 1000000000000
  | 8 => (44295381067 : ℚ) / 1000000000000
  | 9 => (36715346225 : ℚ) / 1000000000000
  | 10 => (30437096034 : ℚ) / 1000000000000
  | 11 => (25236180559 : ℚ) / 1000000000000
  | 12 => (20927015948 : ℚ) / 1000000000000
  | 13 => (17356122844 : ℚ) / 1000000000000
  | _ => 1

/-- Kernel-checked decimal upper bounds (denominator `10^12`). -/
def fhat0_7 : ℕ → ℚ
  | 1 => (124686716792 : ℚ) / 1000000000000
  | 2 => (108831563559 : ℚ) / 1000000000000
  | 3 => (94996102884 : ℚ) / 1000000000000
  | 4 => (82922568159 : ℚ) / 1000000000000
  | 5 => (72386158168 : ℚ) / 1000000000000
  | 6 => (63190811913 : ℚ) / 1000000000000
  | 7 => (55165526253 : ℚ) / 1000000000000
  | 8 => (48161146448 : ℚ) / 1000000000000
  | 9 => (42047568718 : ℚ) / 1000000000000
  | 10 => (36711301808 : ℚ) / 1000000000000
  | 11 => (32053341359 : ℚ) / 1000000000000
  | 12 => (27987316875 : ℚ) / 1000000000000
  | 13 => (24437876232 : ℚ) / 1000000000000
  | _ => 1

/-- Kernel-checked decimal upper bounds (denominator `10^12`). -/
def fhat0_11 : ℕ → ℚ
  | 1 => (83276372751 : ℚ) / 1000000000000
  | 2 => (76284853739 : ℚ) / 1000000000000
  | 3 => (69880636916 : ℚ) / 1000000000000
  | 4 => (64014358574 : ℚ) / 1000000000000
  | 5 => (58640806709 : ℚ) / 1000000000000
  | 6 => (53718571613 : ℚ) / 1000000000000
  | 7 => (49209725891 : ℚ) / 1000000000000
  | 8 => (45079531426 : ℚ) / 1000000000000
  | 9 => (41296171019 : ℚ) / 1000000000000
  | 10 => (37830502626 : ℚ) / 1000000000000
  | 11 => (34655834292 : ℚ) / 1000000000000
  | 12 => (31747718023 : ℚ) / 1000000000000
  | 13 => (29083761025 : ℚ) / 1000000000000
  | _ => 1

/-- Kernel-checked decimal upper bounds (denominator `10^12`). -/
def fhat0_13 : ℕ → ℚ
  | 1 => (994475469886 : ℚ) / 1000000000000
  | 2 => (989347846030 : ℚ) / 1000000000000
  | 3 => (984588602263 : ℚ) / 1000000000000
  | 4 => (980171263440 : ℚ) / 1000000000000
  | 5 => (976071257913 : ℚ) / 1000000000000
  | 6 => (972265780618 : ℚ) / 1000000000000
  | 7 => (968733666011 : ℚ) / 1000000000000
  | 8 => (965455270152 : ℚ) / 1000000000000
  | 9 => (962412361267 : ℚ) / 1000000000000
  | 10 => (959588018193 : ℚ) / 1000000000000
  | 11 => (956966536123 : ℚ) / 1000000000000
  | 12 => (954533339132 : ℚ) / 1000000000000
  | 13 => (952274899001 : ℚ) / 1000000000000
  | _ => 1

/-- Kernel-checked decimal upper bounds (denominator `10^12`). -/
def fhat1_2 : ℕ → ℚ
  | 1 => (166666666667 : ℚ) / 1000000000000
  | 2 => (111111111112 : ℚ) / 1000000000000
  | 3 => (74074074075 : ℚ) / 1000000000000
  | 4 => (49382716050 : ℚ) / 1000000000000
  | 5 => (32921810700 : ℚ) / 1000000000000
  | 6 => (21947873800 : ℚ) / 1000000000000
  | 7 => (14631915867 : ℚ) / 1000000000000
  | 8 => (9754610578 : ℚ) / 1000000000000
  | 9 => (6503073719 : ℚ) / 1000000000000
  | 10 => (4335382479 : ℚ) / 1000000000000
  | 11 => (2890254986 : ℚ) / 1000000000000
  | 12 => (1926836658 : ℚ) / 1000000000000
  | 13 => (1284557772 : ℚ) / 1000000000000
  | _ => 1

/-- Kernel-checked decimal upper bounds (denominator `10^12`). -/
def fhat1_3 : ℕ → ℚ
  | 1 => (333333333334 : ℚ) / 1000000000000
  | 2 => (333333333334 : ℚ) / 1000000000000
  | 3 => (333333333334 : ℚ) / 1000000000000
  | 4 => (333333333334 : ℚ) / 1000000000000
  | 5 => (333333333334 : ℚ) / 1000000000000
  | 6 => (333333333334 : ℚ) / 1000000000000
  | 7 => (333333333334 : ℚ) / 1000000000000
  | 8 => (333333333334 : ℚ) / 1000000000000
  | 9 => (333333333334 : ℚ) / 1000000000000
  | 10 => (333333333334 : ℚ) / 1000000000000
  | 11 => (333333333334 : ℚ) / 1000000000000
  | 12 => (333333333334 : ℚ) / 1000000000000
  | 13 => (333333333334 : ℚ) / 1000000000000
  | _ => 1

/-- Kernel-checked decimal upper bounds (denominator `10^12`). -/
def fhat1_5 : ℕ → ℚ
  | 1 => (200000000000 : ℚ) / 1000000000000
  | 2 => (200000000000 : ℚ) / 1000000000000
  | 3 => (200000000000 : ℚ) / 1000000000000
  | 4 => (200000000000 : ℚ) / 1000000000000
  | 5 => (200000000000 : ℚ) / 1000000000000
  | 6 => (200000000000 : ℚ) / 1000000000000
  | 7 => (200000000000 : ℚ) / 1000000000000
  | 8 => (200000000000 : ℚ) / 1000000000000
  | 9 => (200000000000 : ℚ) / 1000000000000
  | 10 => (200000000000 : ℚ) / 1000000000000
  | 11 => (200000000000 : ℚ) / 1000000000000
  | 12 => (200000000000 : ℚ) / 1000000000000
  | 13 => (200000000000 : ℚ) / 1000000000000
  | _ => 1

/-- Kernel-checked decimal upper bounds (denominator `10^12`). -/
def fhat1_7 : ℕ → ℚ
  | 1 => (142857142858 : ℚ) / 1000000000000
  | 2 => (142857142858 : ℚ) / 1000000000000
  | 3 => (142857142858 : ℚ) / 1000000000000
  | 4 => (142857142858 : ℚ) / 1000000000000
  | 5 => (142857142858 : ℚ) / 1000000000000
  | 6 => (142857142858 : ℚ) / 1000000000000
  | 7 => (142857142858 : ℚ) / 1000000000000
  | 8 => (142857142858 : ℚ) / 1000000000000
  | 9 => (142857142858 : ℚ) / 1000000000000
  | 10 => (142857142858 : ℚ) / 1000000000000
  | 11 => (142857142858 : ℚ) / 1000000000000
  | 12 => (142857142858 : ℚ) / 1000000000000
  | 13 => (142857142858 : ℚ) / 1000000000000
  | _ => 1

/-- Kernel-checked decimal upper bounds (denominator `10^12`). -/
def fhat1_11 : ℕ → ℚ
  | 1 => (90909090910 : ℚ) / 1000000000000
  | 2 => (90909090910 : ℚ) / 1000000000000
  | 3 => (90909090910 : ℚ) / 1000000000000
  | 4 => (90909090910 : ℚ) / 1000000000000
  | 5 => (90909090910 : ℚ) / 1000000000000
  | 6 => (90909090910 : ℚ) / 1000000000000
  | 7 => (90909090910 : ℚ) / 1000000000000
  | 8 => (90909090910 : ℚ) / 1000000000000
  | 9 => (90909090910 : ℚ) / 1000000000000
  | 10 => (90909090910 : ℚ) / 1000000000000
  | 11 => (90909090910 : ℚ) / 1000000000000
  | 12 => (90909090910 : ℚ) / 1000000000000
  | 13 => (90909090910 : ℚ) / 1000000000000
  | _ => 1

/-- Residue-type codes whose bound beats `1/4620`. -/
def goodCodes : List ℕ := [2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31]


theorem bigProd_le : ∀ k < 14, 1 ≤ k → bigProd k ≤ chat k := by decide +kernel

theorem loc2_le : ∀ k < 14, 1 ≤ k → ∀ a < 4, a % 2 = 0 →
    locSum 2 8 4 a k / 256 ≤ if a = 0 then fhat0_2 k else fhat1_2 k := by decide +kernel
theorem loc3_le : ∀ k < 14, 1 ≤ k → ∀ a < 3,
    locSum 3 4 3 a k / 81 ≤ if a = 0 then fhat0_3 k else fhat1_3 k := by decide +kernel
theorem loc5_le : ∀ k < 14, 1 ≤ k → ∀ a < 5,
    locSum 5 3 5 a k / 125 ≤ if a = 0 then fhat0_5 k else fhat1_5 k := by decide +kernel
theorem loc7_le : ∀ k < 14, 1 ≤ k → ∀ a < 7,
    locSum 7 2 7 a k / 49 ≤ if a = 0 then fhat0_7 k else fhat1_7 k := by decide +kernel
theorem loc11_le : ∀ k < 14, 1 ≤ k → ∀ a < 11,
    locSum 11 2 11 a k / 121 ≤ if a = 0 then fhat0_11 k else fhat1_11 k := by decide +kernel
theorem loc13_le : ∀ k < 14, 1 ≤ k →
    locSum 13 2 1 0 k / 169 ≤ fhat0_13 k := by decide +kernel

/-- The bound `B̂(d, k)` on the `k`-th moment average in the class `d (mod 4620)`. -/
def BhatD (d k : ℕ) : ℚ :=
  (if d % 4 = 0 then fhat0_2 k else fhat1_2 k) * (if d % 3 = 0 then fhat0_3 k else fhat1_3 k) *
    (if d % 5 = 0 then fhat0_5 k else fhat1_5 k) * (if d % 7 = 0 then fhat0_7 k else fhat1_7 k) *
    (if d % 11 = 0 then fhat0_11 k else fhat1_11 k) * fhat0_13 k * chat k

/-- Residue type of `d`: which of `4, 3, 5, 7, 11` divide it. -/
def code (d : ℕ) : ℕ :=
  (if d % 4 = 0 then 1 else 0) + (if d % 3 = 0 then 2 else 0) + (if d % 5 = 0 then 4 else 0) +
    (if d % 7 = 0 then 8 else 0) + (if d % 11 = 0 then 16 else 0)

/-- `B̂` by type code. -/
def Bhat (t k : ℕ) : ℚ :=
  (if t % 2 = 1 then fhat0_2 k else fhat1_2 k) * (if t / 2 % 2 = 1 then fhat0_3 k else fhat1_3 k) *
    (if t / 4 % 2 = 1 then fhat0_5 k else fhat1_5 k) *
    (if t / 8 % 2 = 1 then fhat0_7 k else fhat1_7 k) *
    (if t / 16 % 2 = 1 then fhat0_11 k else fhat1_11 k) * fhat0_13 k * chat k

def Btot (t : ℕ) : ℚ := ∑ k ∈ range 12, Bhat t (k + 1) + 3 * Bhat t 13

theorem BhatD_eq (d k : ℕ) : BhatD d k = Bhat (code d) k := by
  unfold BhatD Bhat code
  by_cases h4 : d % 4 = 0 <;> by_cases h3 : d % 3 = 0 <;> by_cases h5 : d % 5 = 0 <;>
    by_cases h7 : d % 7 = 0 <;> by_cases h11 : d % 11 = 0 <;> simp [h4, h3, h5, h7, h11]

/-- The target residues: even `r` whose partner class `d = -r (mod 4620)` has a good type. -/
def goodSet : Finset ℕ :=
  (range 4620).filter fun r => r % 2 = 0 ∧ code ((4620 - r) % 4620) ∈ goodCodes

set_option maxRecDepth 200000 in
theorem final_num : (6025 : ℚ) / 100000 ≤ ∑ t ∈ goodSet.image (fun r => code ((4620 - r) % 4620)),
    ((goodSet.filter fun r => code ((4620 - r) % 4620) = t).card : ℚ) * (1 / 4620 - Btot t) := by
  decide +kernel

theorem allTs_pairwise : (allTs.map qOf).Pairwise Nat.Coprime := by decide +kernel

theorem allTs_prime : ∀ t ∈ allTs, t.1.Prime := by
  simp only [allTs, smallTs, bigTs, bigPrimes, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro t (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    norm_num

theorem allTs_m : ∀ t ∈ allTs, t.2.2 ∣ Mm ∧ t.2.2 ∣ qOf t := by decide +kernel

theorem Mm_dvd_Lp : Mm ∣ Lp := by decide +kernel

theorem two_dvd_Lp : 2 ∣ Lp := by decide +kernel

theorem Lp_pos : 0 < Lp := by decide +kernel


/-! ### Chinese remainder sums -/

theorem crt_sum {a b : ℕ} (h : Nat.Coprime a b) (F : ℕ → ℕ → ℝ) :
    ∑ ρ ∈ range (a * b), F (ρ % a) (ρ % b) = ∑ i ∈ range a, ∑ j ∈ range b, F i j := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun ρ => (ρ % a, ρ % b))
    (fun ij => (Nat.chineseRemainder h ij.1 ij.2 : ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro ρ _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha), mem_range.mpr (Nat.mod_lt _ hb)⟩
  · intro ij _
    exact mem_range.mpr (Nat.chineseRemainder_lt_mul h ij.1 ij.2 ha.ne' hb.ne')
  · intro ρ hρ
    rw [mem_range] at hρ
    have h1 := (Nat.chineseRemainder h (ρ % a) (ρ % b)).prop
    have hm : (Nat.chineseRemainder h (ρ % a) (ρ % b) : ℕ) ≡ ρ [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨h1.1.trans (Nat.mod_modEq ρ a), h1.2.trans (Nat.mod_modEq ρ b)⟩
    have hlt := Nat.chineseRemainder_lt_mul h (ρ % a) (ρ % b) ha.ne' hb.ne'
    unfold Nat.ModEq at hm
    rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hρ] at hm
  · intro ij hij
    rw [mem_product, mem_range, mem_range] at hij
    obtain ⟨h1a, h1b⟩ := (Nat.chineseRemainder h ij.1 ij.2).prop
    have e1 : (Nat.chineseRemainder h ij.1 ij.2 : ℕ) % a = ij.1 := by
      have := h1a; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hij.1]
    have e2 : (Nat.chineseRemainder h ij.1 ij.2 : ℕ) % b = ij.2 := by
      have := h1b; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hij.2]
    simp only [e1, e2]
  · intro ρ _
    rfl

theorem crt_list {ι : Type*} (ts : List ι) (qf : ι → ℕ) (hpw : (ts.map qf).Pairwise Nat.Coprime)
    (w : ι → ℕ → ℝ) :
    ∑ ρ ∈ range (ts.map qf).prod, (ts.map fun t => w t (ρ % qf t)).prod =
      (ts.map fun t => ∑ j ∈ range (qf t), w t j).prod := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.pairwise_cons] at hpw
    have hcop : Nat.Coprime (qf t) (ts.map qf).prod :=
      Nat.coprime_list_prod_right_iff.mpr hpw.1
    simp only [List.map_cons, List.prod_cons]
    set G : ℕ → ℝ := fun r => (ts.map fun t' => w t' (r % qf t')).prod with hG
    have hρ : ∀ ρ, (ts.map fun t' => w t' (ρ % qf t')).prod = G (ρ % (ts.map qf).prod) := by
      intro ρ
      simp only [hG]
      congr 1
      apply List.map_congr_left
      intro t' ht'
      rw [Nat.mod_mod_of_dvd ρ (List.dvd_prod (List.mem_map_of_mem ht'))]
    simp_rw [hρ]
    rw [crt_sum hcop (fun i j => w t i * G j), ← ih hpw.2, Finset.sum_mul_sum]

/-! ### The ratio `n / σ(n)` -/

/-- `n / σ(n)` as a real number. -/
noncomputable def ratR (n : ℕ) : ℝ := (n : ℝ) / (σ 1 n : ℝ)

theorem ratR_mul {a b : ℕ} (h : Nat.Coprime a b) : ratR (a * b) = ratR a * ratR b := by
  unfold ratR
  rw [sigma_mul_coprime h]
  push_cast
  rw [mul_div_mul_comm]

theorem ratR_gcd_prod (ts : List (ℕ × ℕ × ℕ)) (hpw : (ts.map qOf).Pairwise Nat.Coprime) (ρ : ℕ) :
    ratR (Nat.gcd ρ (ts.map qOf).prod) = (ts.map fun t => ratR (Nat.gcd ρ (qOf t))).prod := by
  induction ts with
  | nil => simp [ratR]
  | cons t ts ih =>
    simp only [List.map_cons, List.pairwise_cons] at hpw
    have hcop : Nat.Coprime (qOf t) (ts.map qOf).prod :=
      Nat.coprime_list_prod_right_iff.mpr hpw.1
    simp only [List.map_cons, List.prod_cons]
    rw [Nat.Coprime.gcd_mul ρ hcop, ← ih hpw.2]
    apply ratR_mul
    exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right _ _) hcop)

theorem ratR_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ratR (p ^ e) = ((ratioQ p (p ^ e) : ℚ) : ℝ) := by
  unfold ratR ratioQ
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hgeom := geom_sum_mul (p : ℝ) (e + 1)
  push_cast
  have hS : (∑ i ∈ range (e + 1), (p : ℝ) ^ i) = ((p : ℝ) ^ (e + 1) - 1) / ((p : ℝ) - 1) := by
    rw [eq_div_iff (by linarith), hgeom]
  rw [hS, pow_succ]
  have h2 : (0 : ℝ) < (p : ℝ) ^ e * p - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ e := one_le_pow₀ hp1.le
    nlinarith
  field_simp

theorem ratR_gcd_pow {p : ℕ} (hp : p.Prime) (j c : ℕ) :
    ratR (Nat.gcd j (p ^ c)) = ((ratioQ p (Nat.gcd j (p ^ c)) : ℚ) : ℝ) := by
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right j (p ^ c))
  rw [he, ratR_prime_pow hp]

theorem ratR_nonneg (n : ℕ) : 0 ≤ ratR n := by unfold ratR; positivity

/-- For even `D > 0`, `D / σ(D) ≤ 2/3`. -/
theorem ratR_le_of_even {D : ℕ} (hD : 0 < D) (h2 : 2 ∣ D) : ratR D ≤ 2 / 3 := by
  obtain ⟨c, rfl⟩ := h2
  have h := sigma_mul_le 2 c
  rw [sigma_two] at h
  unfold ratR
  have hc : 0 < c := by omega
  have hpos : (0 : ℝ) < (σ 1 (2 * c) : ℝ) := by
    have : (3 : ℝ) * c ≤ σ 1 (2 * c) := by exact_mod_cast h
    have : (0 : ℝ) < c := by exact_mod_cast hc
    linarith
  rw [div_le_iff₀ hpos]
  have : (3 : ℝ) * c ≤ σ 1 (2 * c) := by exact_mod_cast h
  push_cast
  linarith


/-! ### Moment averages over a class `d (mod 4620)` -/

theorem list_prod_map_pow {ι : Type*} (l : List ι) (f : ι → ℝ) (k : ℕ) :
    (l.map fun t => f t ^ k).prod = (l.map f).prod ^ k := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih, mul_pow]

theorem list_prod_map_div {ι : Type*} (l : List ι) (f g : ι → ℝ) :
    (l.map fun t => f t / g t).prod = (l.map f).prod / (l.map g).prod := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih, mul_div_mul_comm]

theorem ratioQ_nonneg {p g : ℕ} (hp : 1 ≤ p) (hg : 1 ≤ g) : 0 ≤ ratioQ p g := by
  unfold ratioQ
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hg' : (1 : ℚ) ≤ g := by exact_mod_cast hg
  apply div_nonneg
  · apply mul_nonneg <;> linarith
  · nlinarith

theorem locSum_nonneg {p c m a k : ℕ} (hp : 1 ≤ p) : 0 ≤ locSum p c m a k := by
  unfold locSum
  apply sum_nonneg
  intro j _
  split_ifs
  · exact pow_nonneg (ratioQ_nonneg hp (Nat.gcd_pos_of_pos_right _ (by positivity))) _
  · exact le_refl 0

theorem locAvg_nonneg {t : ℕ × ℕ × ℕ} (ht : 1 ≤ t.1) (d k : ℕ) : 0 ≤ locAvg t d k := by
  unfold locAvg
  exact div_nonneg (locSum_nonneg ht) (by unfold qOf; positivity)

/-- The `k`-th moment average of `D / σ(D)`, `D = gcd(ρ, L')`, over `ρ < L'` with
`ρ ≡ d (mod 4620)`. -/
noncomputable def AvgR (d k : ℕ) : ℝ :=
  (1 / (Lp : ℝ)) * ∑ ρ ∈ (range Lp).filter (fun ρ => ρ % Mm = d), ratR (Nat.gcd ρ Lp) ^ k

theorem gcd_mod_eq (ρ q : ℕ) : Nat.gcd (ρ % q) q = Nat.gcd ρ q := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem AvgR_le (d k : ℕ) : AvgR d k ≤ ((allTs.map fun t => locAvg t d k).prod : ℚ) := by
  set w : ℕ × ℕ × ℕ → ℕ → ℝ := fun t j =>
    (if j % t.2.2 = d % t.2.2 then 1 else 0) * ratR (Nat.gcd j (qOf t)) ^ k with hw
  have hw0 : ∀ t j, 0 ≤ w t j := fun t j => by
    simp only [hw]; split_ifs <;> simp [pow_nonneg (ratR_nonneg _)]
  have step1 : ∑ ρ ∈ (range Lp).filter (fun ρ => ρ % Mm = d), ratR (Nat.gcd ρ Lp) ^ k ≤
      ∑ ρ ∈ range Lp, (allTs.map fun t => w t (ρ % qOf t)).prod := by
    rw [sum_filter]
    apply sum_le_sum
    intro ρ _
    split_ifs with hρ
    · apply le_of_eq
      have hmap : (allTs.map fun t => w t (ρ % qOf t)) =
          (allTs.map fun t => ratR (Nat.gcd ρ (qOf t)) ^ k) := by
        apply List.map_congr_left
        intro t ht
        obtain ⟨hmM, hmq⟩ := allTs_m t ht
        have hcls : ρ % qOf t % t.2.2 = d % t.2.2 := by
          rw [Nat.mod_mod_of_dvd _ hmq, ← hρ, Nat.mod_mod_of_dvd _ hmM]
        simp only [hw, hcls, ite_true, one_mul, gcd_mod_eq]
      rw [hmap, list_prod_map_pow, ← ratR_gcd_prod allTs allTs_pairwise ρ]
      rfl
    · exact List.prod_nonneg (by
        intro a ha
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp ha
        exact hw0 _ _)
  have step2 := crt_list allTs qOf allTs_pairwise w
  have hloc : ∀ t ∈ allTs, ∑ j ∈ range (qOf t), w t j =
      ((locSum t.1 t.2.1 t.2.2 (d % t.2.2) k : ℚ) : ℝ) := by
    intro t ht
    have hp := allTs_prime t ht
    unfold locSum
    push_cast
    apply sum_congr rfl
    intro j _
    simp only [hw]
    split_ifs
    · rw [one_mul]
      unfold qOf
      rw [ratR_gcd_pow hp, Rat.cast_pow]
    · simp
  have hLp : (Lp : ℝ) = (allTs.map fun t => (qOf t : ℝ)).prod := by
    unfold Lp
    rw [Nat.cast_list_prod, List.map_map]
    rfl
  unfold AvgR
  calc (1 / (Lp : ℝ)) * ∑ ρ ∈ (range Lp).filter (fun ρ => ρ % Mm = d), ratR (Nat.gcd ρ Lp) ^ k
      ≤ (1 / (Lp : ℝ)) * ∑ ρ ∈ range Lp, (allTs.map fun t => w t (ρ % qOf t)).prod :=
        mul_le_mul_of_nonneg_left step1 (by positivity)
    _ = (1 / (Lp : ℝ)) * (allTs.map fun t => ∑ j ∈ range (qOf t), w t j).prod := by
        rw [← step2]; rfl
    _ = (1 / (Lp : ℝ)) *
          (allTs.map fun t => ((locSum t.1 t.2.1 t.2.2 (d % t.2.2) k : ℚ) : ℝ)).prod := by
        rw [List.map_congr_left hloc]
    _ = ((allTs.map fun t => locAvg t d k).prod : ℚ) := by
        rw [hLp, one_div_mul_eq_div, ← list_prod_map_div, Rat.cast_list_prod, List.map_map]
        apply congrArg List.prod
        apply List.map_congr_left
        intro t _
        simp [locAvg]


theorem allTs_prod_eq (d k : ℕ) : (allTs.map fun t => locAvg t d k).prod =
    locSum 2 8 4 (d % 4) k / 256 * (locSum 3 4 3 (d % 3) k / 81) * (locSum 5 3 5 (d % 5) k / 125) *
      (locSum 7 2 7 (d % 7) k / 49) * (locSum 11 2 11 (d % 11) k / 121) *
      (locSum 13 2 1 0 k / 169) * bigProd k := by
  have hbig : (bigTs.map fun t => locAvg t d k) = (bigTs.map fun t => locAvg t 0 k) := by
    apply List.map_congr_left
    intro t ht
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp ht
    simp [locAvg, Nat.mod_one]
  unfold allTs bigProd
  rw [List.map_append, List.prod_append, hbig]
  simp only [smallTs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, locAvg, qOf,
    Nat.mod_one]
  push_cast
  ring

theorem le_mul_le {a b c e : ℚ} (h1 : a ≤ b) (h2 : c ≤ e) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * e := mul_le_mul h1 h2 hc (ha.trans h1)

theorem AvgR_le_Bhat (d k : ℕ) (hd : d % 2 = 0) (hk1 : 1 ≤ k) (hk : k < 14) :
    AvgR d k ≤ (Bhat (code d) k : ℝ) := by
  refine (AvgR_le d k).trans ?_
  rw [← BhatD_eq]
  apply Rat.cast_le.mpr
  rw [allTs_prod_eq]
  have n2 : 0 ≤ locSum 2 8 4 (d % 4) k / 256 := div_nonneg (locSum_nonneg (by norm_num)) (by norm_num)
  have n3 : 0 ≤ locSum 3 4 3 (d % 3) k / 81 := div_nonneg (locSum_nonneg (by norm_num)) (by norm_num)
  have n5 : 0 ≤ locSum 5 3 5 (d % 5) k / 125 := div_nonneg (locSum_nonneg (by norm_num)) (by norm_num)
  have n7 : 0 ≤ locSum 7 2 7 (d % 7) k / 49 := div_nonneg (locSum_nonneg (by norm_num)) (by norm_num)
  have n11 : 0 ≤ locSum 11 2 11 (d % 11) k / 121 :=
    div_nonneg (locSum_nonneg (by norm_num)) (by norm_num)
  have n13 : 0 ≤ locSum 13 2 1 0 k / 169 := div_nonneg (locSum_nonneg (by norm_num)) (by norm_num)
  have nb : 0 ≤ bigProd k := by
    unfold bigProd
    apply List.prod_nonneg
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    apply locAvg_nonneg
    have : p ∈ bigPrimes := hp
    simp only [bigPrimes, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  have b2 := loc2_le k hk hk1 (d % 4) (Nat.mod_lt _ (by norm_num)) (by omega)
  have b3 := loc3_le k hk hk1 (d % 3) (Nat.mod_lt _ (by norm_num))
  have b5 := loc5_le k hk hk1 (d % 5) (Nat.mod_lt _ (by norm_num))
  have b7 := loc7_le k hk hk1 (d % 7) (Nat.mod_lt _ (by norm_num))
  have b11 := loc11_le k hk hk1 (d % 11) (Nat.mod_lt _ (by norm_num))
  have b13 := loc13_le k hk hk1
  have bb := bigProd_le k hk hk1
  unfold BhatD
  exact le_mul_le (le_mul_le (le_mul_le (le_mul_le (le_mul_le (le_mul_le b2 b3 n2 n3) b5
    (mul_nonneg n2 n3) n5) b7 (by positivity) n7) b11 (by positivity) n11) b13 (by positivity) n13)
    bb (by positivity) nb


/-! ### Counting one class `n ≡ d (mod 4620)` with `s(n) < x` -/

theorem card_mod_lt (L ρ X : ℕ) (hL : 0 < L) (Y : ℝ) (hY : 0 ≤ Y) :
    (((range X).filter (fun n => n % L = ρ ∧ (n : ℝ) < Y)).card : ℝ) ≤ Y / L + 1 := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hc : ((range X).filter (fun n => n % L = ρ ∧ (n : ℝ) < Y)).card ≤
      (range (⌊Y / L⌋₊ + 1)).card := by
    apply card_le_card_of_injOn (fun n => n / L)
    · intro n hn
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn
      simp only [coe_range, Set.mem_Iio]
      have : ((n / L : ℕ) : ℝ) ≤ Y / L :=
        (Nat.cast_div_le).trans (div_le_div_of_nonneg_right hn.2.2.le hLr.le)
      have := Nat.le_floor this
      omega
    · intro a ha b hb hab
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb
      simp only at hab
      rw [← Nat.div_add_mod a L, ← Nat.div_add_mod b L, hab, ha.2.1, hb.2.1]
  rw [card_range] at hc
  have h1 : (((range X).filter (fun n => n % L = ρ ∧ (n : ℝ) < Y)).card : ℝ) ≤
      ((⌊Y / L⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hc
  have h2 : (⌊Y / L⌋₊ : ℝ) ≤ Y / L := Nat.floor_le (by positivity)
  push_cast at h1
  linarith

theorem geom_bound (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 2 / 3) :
    r / (1 - r) ≤ ∑ k ∈ range 12, r ^ (k + 1) + 3 * r ^ 13 := by
  rw [div_le_iff₀ (by linarith)]
  have hs : ∑ k ∈ range 12, r ^ (k + 1) = r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + r ^ 6 + r ^ 7 +
      r ^ 8 + r ^ 9 + r ^ 10 + r ^ 11 + r ^ 12 := by
    simp only [sum_range_succ, sum_range_zero]; ring
  rw [hs]
  have key : (r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + r ^ 6 + r ^ 7 + r ^ 8 + r ^ 9 + r ^ 10 + r ^ 11 +
      r ^ 12 + 3 * r ^ 13) * (1 - r) = r + r ^ 13 * (2 - 3 * r) := by ring
  have : 0 ≤ r ^ 13 * (2 - 3 * r) := mul_nonneg (pow_nonneg h0 _) (by linarith)
  nlinarith [key]

theorem class_count (d : ℕ) (hd : d % 2 = 0) (x : ℝ) (hx : 0 < x) (X : ℕ) :
    (((range X).filter (fun n => n % Mm = d ∧ (sd n : ℝ) < x)).card : ℝ) ≤
      x * (Btot (code d) : ℝ) + Lp := by
  classical
  set R := (range Lp).filter (fun ρ => ρ % Mm = d) with hR
  set rr : ℕ → ℝ := fun ρ => ratR (Nat.gcd ρ Lp) with hrr
  have hLp0 : 0 < Lp := Lp_pos
  have hLpr : (0 : ℝ) < Lp := by exact_mod_cast hLp0
  have hev : ∀ ρ, ρ % Mm = d → 2 ∣ ρ := by
    intro ρ h
    have : ρ % 2 = 0 := by
      rw [← Nat.mod_mod_of_dvd ρ (show 2 ∣ Mm by unfold Mm; norm_num), h, hd]
    omega
  have hr23 : ∀ ρ, ρ % Mm = d → rr ρ ≤ 2 / 3 := by
    intro ρ h
    exact ratR_le_of_even (Nat.gcd_pos_of_pos_right _ hLp0)
      (Nat.dvd_gcd (hev ρ h) two_dvd_Lp)
  have hsub : (range X).filter (fun n => n % Mm = d ∧ (sd n : ℝ) < x) ⊆
      R.biUnion (fun ρ => (range X).filter
        (fun n => n % Lp = ρ ∧ (n : ℝ) < x * (rr ρ / (1 - rr ρ)))) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    have hnX := hn.1
    have hnd := hn.2.1
    have hsx := hn.2.2
    rw [mem_biUnion]
    have hρd : n % Lp % Mm = d := by rw [Nat.mod_mod_of_dvd _ Mm_dvd_Lp, hnd]
    refine ⟨n % Lp, ?_, ?_⟩
    · rw [hR, mem_filter, mem_range]; exact ⟨Nat.mod_lt _ hLp0, hρd⟩
    rw [mem_filter, mem_range]
    refine ⟨hnX, rfl, ?_⟩
    have hgcd : Nat.gcd (n % Lp) Lp = Nat.gcd n Lp := gcd_mod_eq n Lp
    simp only [hrr, hgcd]
    set D := Nat.gcd n Lp with hD
    have hD0 : 0 < D := Nat.gcd_pos_of_pos_right _ hLp0
    have hr := hr23 (n % Lp) hρd
    simp only [hrr, hgcd] at hr
    -- `σ(D) n ≤ σ(n) D`
    have hσ : σ 1 D * n ≤ σ 1 n * D := by
      have h := sigma_mul_le D (n / D)
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n Lp)] at h
      calc σ 1 D * n = σ 1 D * (n / D) * D := by
            rw [mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left n Lp)]
        _ ≤ σ 1 n * D := Nat.mul_le_mul_right _ h
    have hsn := sd_add_self n
    have hσD : (0 : ℝ) < σ 1 D := by
      have : D ≤ σ 1 D := by
        rw [ArithmeticFunction.sigma_one_apply]
        exact Finset.single_le_sum (f := fun i => i) (by simp)
          (Nat.mem_divisors_self D hD0.ne')
      exact_mod_cast (show 0 < σ 1 D by omega)
    have hσr : (σ 1 D : ℝ) * n ≤ ((sd n : ℝ) + n) * D := by
      have : (σ 1 D * n : ℕ) ≤ (sd n + n) * D := by rw [hsn]; exact hσ
      exact_mod_cast this
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
    unfold ratR
    unfold ratR at hr
    have h1r : 0 < 1 - (D : ℝ) / σ 1 D := by linarith
    have hsD : (0 : ℝ) < σ 1 D - D := by
      have : (D : ℝ) / σ 1 D < 1 := by linarith
      rw [div_lt_one hσD] at this; linarith
    have key : (n : ℝ) * (σ 1 D - D) < x * D := by nlinarith
    have e : x * ((D : ℝ) / σ 1 D / (1 - (D : ℝ) / σ 1 D)) = x * D / (σ 1 D - D) := by
      have h1 : (σ 1 D : ℝ) ≠ 0 := hσD.ne'
      have h2 : (σ 1 D : ℝ) - D ≠ 0 := hsD.ne'
      field_simp
    rw [e, lt_div_iff₀ hsD]
    linarith
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hcR : (((range X).filter (fun n => n % Mm = d ∧ (sd n : ℝ) < x)).card : ℝ) ≤
      ∑ ρ ∈ R, ((((range X).filter
        (fun n => n % Lp = ρ ∧ (n : ℝ) < x * (rr ρ / (1 - rr ρ)))).card : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hterm : ∀ ρ ∈ R, ((((range X).filter
        (fun n => n % Lp = ρ ∧ (n : ℝ) < x * (rr ρ / (1 - rr ρ)))).card : ℕ) : ℝ) ≤
      x / Lp * (∑ k ∈ range 12, rr ρ ^ (k + 1) + 3 * rr ρ ^ 13) + 1 := by
    intro ρ hρ
    simp only [hR, mem_filter] at hρ
    have h0 : 0 ≤ rr ρ := ratR_nonneg _
    have h23 := hr23 ρ hρ.2
    have hY : 0 ≤ x * (rr ρ / (1 - rr ρ)) :=
      mul_nonneg hx.le (div_nonneg h0 (by linarith))
    refine (card_mod_lt Lp ρ X hLp0 _ hY).trans ?_
    have := geom_bound (rr ρ) h0 h23
    have : x * (rr ρ / (1 - rr ρ)) / Lp ≤
        x / Lp * (∑ k ∈ range 12, rr ρ ^ (k + 1) + 3 * rr ρ ^ 13) := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_comm] at hsum
  simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
  have hAvg : ∀ k, x / Lp * ∑ ρ ∈ R, rr ρ ^ k = x * AvgR d k := by
    intro k
    unfold AvgR
    rw [hR]
    simp only [hrr]
    ring
  have hB : ∀ k, 1 ≤ k → k < 14 → AvgR d k ≤ (Bhat (code d) k : ℝ) :=
    fun k hk1 hk => AvgR_le_Bhat d k hd hk1 hk
  have hRc : (R.card : ℝ) ≤ Lp := by
    have : R.card ≤ Lp := (card_filter_le _ _).trans (card_range _).le
    exact_mod_cast this
  have hBt : x * (∑ k ∈ range 12, AvgR d (k + 1) + 3 * AvgR d 13) ≤ x * (Btot (code d) : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hx.le
    unfold Btot
    push_cast
    have := hB 13 (by norm_num) (by norm_num)
    have : ∑ k ∈ range 12, AvgR d (k + 1) ≤ ∑ k ∈ range 12, (Bhat (code d) (k + 1) : ℝ) :=
      sum_le_sum fun k hk => hB (k + 1) (by omega) (by simp at hk; omega)
    linarith
  have e1 : x / Lp * ∑ k ∈ range 12, ∑ ρ ∈ R, rr ρ ^ (k + 1) =
      x * ∑ k ∈ range 12, AvgR d (k + 1) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun k _ => hAvg (k + 1)
  have e2 : x / Lp * (3 * ∑ ρ ∈ R, rr ρ ^ 13) = 3 * (x * AvgR d 13) := by
    rw [← hAvg 13]; ring
  have e3 : x / Lp * (∑ k ∈ range 12, ∑ ρ ∈ R, rr ρ ^ (k + 1) + 3 * ∑ ρ ∈ R, rr ρ ^ 13) =
      x / Lp * ∑ k ∈ range 12, ∑ ρ ∈ R, rr ρ ^ (k + 1) + x / Lp * (3 * ∑ ρ ∈ R, rr ρ ^ 13) := by
    ring
  have e4 : x * (∑ k ∈ range 12, AvgR d (k + 1) + 3 * AvgR d 13) =
      x * ∑ k ∈ range 12, AvgR d (k + 1) + 3 * (x * AvgR d 13) := by ring
  linarith [hcR, hsum, e1, e2, e3, e4, hBt, hRc]


/-! ### Where a preimage of a target can lie -/

/-- Almost every `n` has `q ∣ σ(n)`: the `n < X` with `q ∤ σ(n)` number `o(X)`. Used as a
hypothesis by the counting argument below and proved for every `q ≥ 1` in `sigmaDvdAlmostAll`
(an `n` with some prime `p ≡ -1 (mod q)` to the first power has `q ∣ p + 1 ∣ σ(n)`, and
`Σ_{p ≡ -1 (q)} 1/p = ∞` by Dirichlet). -/
def SigmaDvdAlmostAll (q : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N,
    (((range X).filter (fun n => ¬ q ∣ σ 1 n)).card : ℝ) ≤ ε * X

/-- The bad set: some `q ∈ {3, 5, 7, 11}` does not divide `σ(n)`. -/
def IsBad (n : ℕ) : Prop := ¬ 3 ∣ σ 1 n ∨ ¬ 5 ∣ σ 1 n ∨ ¬ 7 ∣ σ 1 n ∨ ¬ 11 ∣ σ 1 n

instance : DecidablePred IsBad := fun n => by unfold IsBad; infer_instance

theorem odd_preimage (n x : ℕ) (ho : Odd n) (hm2 : sd n % 2 = 0) (hx : sd n < x) :
    (∃ q, q.Prime ∧ q < x ∧ n = q ^ 2) ∨ (∃ k, k ^ 3 < x ^ 2 ∧ n = k ^ 2) ∨ n ≤ 1 := by
  have hσ := sd_add_self n
  have hσodd : σ 1 n % 2 = 1 := by
    have := Nat.odd_iff.mp ho
    omega
  obtain ⟨k, hk⟩ := isSquare_of_sigma_odd n ho hσodd
  have hk2 : n = k ^ 2 := by rw [hk]; ring
  rcases Nat.lt_or_ge k 2 with hk1 | hk1
  · right; right
    interval_cases k <;> simp_all
  by_cases hkp : k.Prime
  · left
    rw [hk2, sd_prime_sq hkp] at hx
    exact ⟨k, hkp, by omega, hk2⟩
  · right; left
    refine ⟨k, ?_, hk2⟩
    set q := k.minFac with hq
    have hqd : q ∣ k := Nat.minFac_dvd k
    obtain ⟨j, hj⟩ := hqd
    have hq2 : 2 ≤ q := (Nat.minFac_prime (by omega)).two_le
    have hj2 : 2 ≤ j := by
      by_contra hcon
      interval_cases j
      · omega
      · rw [mul_one] at hj
        exact hkp (hj ▸ Nat.minFac_prime (by omega))
    have hqj : q ≤ j := Nat.minFac_le_of_dvd hj2 ⟨q, by rw [hj]; ring⟩
    have hmem : k * j ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hk2]
      refine ⟨⟨q, by rw [hj]; ring⟩, ?_⟩
      rw [hj]
      have : j < q * j := by nlinarith
      nlinarith
    have hle : k * j ≤ sd n := Finset.single_le_sum (f := fun d => d) (by simp) hmem
    have h3 : k ^ 3 ≤ (k * j) ^ 2 := by
      rw [hj]
      have e1 : (q * j) ^ 3 * q = q ^ 3 * j ^ 3 * q := by ring
      have e2 : (q * j * j) ^ 2 * q = q ^ 3 * j ^ 3 * j := by ring
      have : (q * j) ^ 3 * q ≤ (q * j * j) ^ 2 * q := by
        rw [e1, e2]; exact Nat.mul_le_mul_left _ hqj
      exact Nat.le_of_mul_le_mul_right this (by omega)
    calc k ^ 3 ≤ (k * j) ^ 2 := h3
      _ ≤ (sd n) ^ 2 := Nat.pow_le_pow_left hle 2
      _ < x ^ 2 := Nat.pow_lt_pow_left hx (by norm_num)

theorem mod_of_dvd (s n r : ℕ) (hm : s % 4620 = r) (h : 4620 ∣ s + n) :
    n % 4620 = (4620 - r) % 4620 := by
  omega

theorem preimage_cases (n x r : ℕ) (hr2 : r % 2 = 0) (hm : sd n % Mm = r) (hx : sd n < x) :
    (n < 2 * x ∧ n % Mm = (Mm - r) % Mm) ∨ (n < 2 * x ∧ IsRare n) ∨ (n < 2 * x ∧ IsBad n) ∨
    (∃ q, q.Prime ∧ q < x ∧ n = q ^ 2) ∨ (∃ k, k ^ 3 < x ^ 2 ∧ n = k ^ 2) ∨ n ≤ 1 := by
  unfold Mm at *
  have hσ := sd_add_self n
  have hm2 : sd n % 2 = 0 := by omega
  rcases Nat.even_or_odd n with he | ho
  swap
  · rcases odd_preimage n x ho hm2 hx with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num)))))
  -- `n < 2x`
  have h2n : n < 2 * x := by
    obtain ⟨c, hc⟩ : 2 ∣ n := even_iff_two_dvd.mp he
    have h := sigma_mul_le 2 c
    rw [sigma_two, ← hc] at h
    omega
  obtain ⟨a, u, hu, hnau⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [pow_zero, one_mul] at hnau
    exact (Nat.not_even_iff_odd.mpr (hnau ▸ hu)) he
  have hcop : Nat.Coprime (2 ^ a) u :=
    Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hu)
  have hσm : σ 1 n = σ 1 (2 ^ a) * σ 1 u := by rw [hnau]; exact sigma_mul_coprime hcop
  by_cases h4 : 4 ∣ σ 1 u
  · by_cases hb : IsBad n
    · exact Or.inr (Or.inr (Or.inl ⟨h2n, hb⟩))
    · left
      refine ⟨h2n, ?_⟩
      unfold IsBad at hb
      simp only [not_or, not_not] at hb
      obtain ⟨h3, h5, h7, h11⟩ := hb
      have h4' : 4 ∣ σ 1 n := by rw [hσm]; exact dvd_mul_of_dvd_right h4 _
      have h12 : 12 ∣ σ 1 n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h4' h3
      have h60 : 60 ∣ σ 1 n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h12 h5
      have h420 : 420 ∣ σ 1 n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h60 h7
      have h4620 : 4620 ∣ σ 1 n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h420 h11
      rw [← hσ] at h4620
      exact mod_of_dvd _ _ _ hm h4620
  · right; left
    refine ⟨h2n, ?_⟩
    obtain ⟨c0, hc0, h2a⟩ := two_pow_eq a
    rw [hnau]
    rcases sq_or_primeSq_of_not_four_dvd u hu h4 with ⟨r, rfl⟩ | ⟨q, t, hq, rfl⟩
    · exact ⟨c0, 2 ^ (a / 2) * r, hc0, Or.inl (by rw [h2a]; ring)⟩
    · exact ⟨c0, 2 ^ (a / 2) * t, hc0, Or.inr ⟨q, hq, by rw [h2a]; ring⟩⟩


/-! ### Assembly -/

theorem card_class_ge (x M r : ℕ) (hM : 0 < M) (hr : r < M) :
    x / M ≤ ((range x).filter (fun m => m % M = r)).card := by
  calc x / M = (range (x / M)).card := (card_range _).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun i => M * i + r)
      · intro i hi
        simp only [coe_range, Set.mem_Iio] at hi
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
        have h1 : M * i + M ≤ M * (x / M) := by
          have : i + 1 ≤ x / M := hi
          nlinarith
        have h2 : M * (x / M) ≤ x := Nat.mul_div_le x M
        refine ⟨by omega, ?_⟩
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · intro a _ b _ h
        simp only at h
        have : M * a = M * b := by omega
        exact Nat.eq_of_mul_eq_mul_left hM this

theorem bad_card_le (X : ℕ) : ((range X).filter IsBad).card ≤
    ((range X).filter (fun n => ¬ 3 ∣ σ 1 n)).card + ((range X).filter (fun n => ¬ 5 ∣ σ 1 n)).card +
    ((range X).filter (fun n => ¬ 7 ∣ σ 1 n)).card +
    ((range X).filter (fun n => ¬ 11 ∣ σ 1 n)).card := by
  have hsub : (range X).filter IsBad ⊆ (range X).filter (fun n => ¬ 3 ∣ σ 1 n) ∪
      (range X).filter (fun n => ¬ 5 ∣ σ 1 n) ∪ (range X).filter (fun n => ¬ 7 ∣ σ 1 n) ∪
      (range X).filter (fun n => ¬ 11 ∣ σ 1 n) := by
    intro n hn
    simp only [mem_filter, mem_range, IsBad] at hn
    simp only [mem_union, mem_filter, mem_range]
    tauto
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  have := card_union_le ((range X).filter (fun n => ¬ 3 ∣ σ 1 n) ∪
      (range X).filter (fun n => ¬ 5 ∣ σ 1 n)) ((range X).filter (fun n => ¬ 7 ∣ σ 1 n))
  have := card_union_le ((range X).filter (fun n => ¬ 3 ∣ σ 1 n))
      ((range X).filter (fun n => ¬ 5 ∣ σ 1 n))
  omega

theorem goodSet_sum :
    (6025 : ℝ) / 100000 ≤ ∑ r ∈ goodSet, ((1 : ℝ) / 4620 - (Btot (code ((4620 - r) % 4620)) : ℝ)) := by
  have h := final_num
  have e : ∑ r ∈ goodSet, ((1 : ℚ) / 4620 - Btot (code ((4620 - r) % 4620))) =
      ∑ t ∈ goodSet.image (fun r => code ((4620 - r) % 4620)),
        ((goodSet.filter fun r => code ((4620 - r) % 4620) = t).card : ℚ) * (1 / 4620 - Btot t) := by
    rw [Finset.sum_comp (fun t => (1 : ℚ) / 4620 - Btot t) (fun r => code ((4620 - r) % 4620))]
    simp only [nsmul_eq_mul]
  rw [← e] at h
  have h' : (((6025 : ℚ) / 100000 : ℚ) : ℝ) ≤
      ((∑ r ∈ goodSet, ((1 : ℚ) / 4620 - Btot (code ((4620 - r) % 4620))) : ℚ) : ℝ) :=
    Rat.cast_le.mpr h
  push_cast at h'
  exact h'

set_option maxRecDepth 20000 in
open Classical in
theorem count_main (x : ℕ) :
    ∑ _r ∈ goodSet, x / 4620 ≤ ((range x).filter Nat.IsUntouchable).card +
      ∑ r ∈ goodSet, ((range (2 * x)).filter
        (fun n => n % Mm = (Mm - r) % Mm ∧ (sd n : ℝ) < x)).card +
      ((range (2 * x)).filter IsRare).card + ((range (2 * x)).filter IsBad).card +
      ((range x).filter Nat.Prime).card + ((range x).filter (fun k => k ^ 3 < x ^ 2)).card + 2 := by
  set G := (range x).filter (fun m => m % 4620 ∈ goodSet)
  have hG : ∑ r ∈ goodSet, x / 4620 ≤ G.card := by
    have hmaps : Set.MapsTo (fun m => m % 4620) (G : Set ℕ) (goodSet : Set ℕ) := by
      intro m hm
      exact (mem_filter.mp (mem_coe.mp hm)).2
    rw [card_eq_sum_card_fiberwise hmaps]
    apply sum_le_sum
    intro r hr
    have hr' : r < 4620 := mem_range.mp (mem_filter.mp hr).1
    refine (card_class_ge x 4620 r (by norm_num) hr').trans (card_le_card ?_)
    intro m hm
    have hm' := mem_filter.mp hm
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm'.1, ?_⟩, hm'.2⟩
    show m % 4620 ∈ goodSet
    rw [hm'.2]; exact hr
  set A := goodSet.biUnion (fun r => (range (2 * x)).filter
    (fun n => n % Mm = (Mm - r) % Mm ∧ (sd n : ℝ) < x))
  set Rr := (range (2 * x)).filter IsRare
  set Bd := (range (2 * x)).filter IsBad
  set Q := (range x).filter Nat.Prime
  set K := (range x).filter (fun k => k ^ 3 < x ^ 2)
  set P := A ∪ Rr ∪ Bd ∪ Q.image (· ^ 2) ∪ K.image (· ^ 2) ∪ range 2
  have hsub : G ⊆ (range x).filter Nat.IsUntouchable ∪ P.image sd := by
    intro m hm0
    have hm := mem_filter.mp hm0
    rw [mem_range] at hm
    by_cases hU : m.IsUntouchable
    · exact mem_union_left _ (by simp [hm.1, hU])
    apply mem_union_right
    obtain ⟨n, hn⟩ := not_not.mp hU
    have hsd : sd n = m := hn
    refine mem_image.mpr ⟨n, ?_, hsd⟩
    have hgoodm := hm.2
    have hgood := (mem_filter.mp hgoodm).2
    have hx : sd n < x := hsd ▸ hm.1
    have hmr : sd n % Mm = m % 4620 := by rw [hsd]; rfl
    rcases preimage_cases n x (m % 4620) hgood.1 hmr hx with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨q, hq, hqx, rfl⟩ | ⟨k, hk, rfl⟩ | h1
    · simp only [P, A, mem_union, mem_biUnion, mem_filter, mem_range]
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨m % 4620, ?_, h1, h2, ?_⟩))))
      · exact hgoodm
      · exact_mod_cast hx
    · simp only [P, Rr, mem_union, mem_filter, mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))))
    · simp only [P, Bd, mem_union, mem_filter, mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2⟩)))
    · simp only [P, Q, mem_union, mem_image, mem_filter, mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨q, ⟨hqx, hq⟩, rfl⟩))
    · simp only [P, K, mem_union, mem_image, mem_filter, mem_range]
      refine Or.inl (Or.inr ⟨k, ⟨?_, hk⟩, rfl⟩)
      by_contra hkx'
      have hkx : x ≤ k := not_lt.mp hkx'
      have hx1 : 1 ≤ x := by
        rcases Nat.eq_zero_or_pos x with rfl | h
        · simp at hk
        · exact h
      have : x ^ 2 ≤ x ^ 3 := Nat.pow_le_pow_right hx1 (by norm_num)
      have : x ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hkx 3
      omega
    · simp only [P, mem_union, mem_range]
      exact Or.inr (by omega)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hA : A.card ≤ ∑ r ∈ goodSet, ((range (2 * x)).filter
      (fun n => n % Mm = (Mm - r) % Mm ∧ (sd n : ℝ) < x)).card := card_biUnion_le
  have hP : P.card ≤ A.card + Rr.card + Bd.card + Q.card + K.card + 2 := by
    have e1 : P.card ≤ (A ∪ Rr ∪ Bd ∪ Q.image (· ^ 2) ∪ K.image (· ^ 2)).card + (range 2).card :=
      card_union_le _ _
    have e2 := card_union_le (A ∪ Rr ∪ Bd ∪ Q.image (· ^ 2)) (K.image (· ^ 2))
    have e3 := card_union_le (A ∪ Rr ∪ Bd) (Q.image (· ^ 2))
    have e4 := card_union_le (A ∪ Rr) Bd
    have e5 := card_union_le A Rr
    have e8 : (Q.image (· ^ 2)).card ≤ Q.card := card_image_le
    have e9 : (K.image (· ^ 2)).card ≤ K.card := card_image_le
    rw [card_range] at e1
    omega
  have hPi : (P.image sd).card ≤ P.card := card_image_le
  omega


theorem goodSet_card_le : goodSet.card ≤ 4620 := (card_filter_le _ _).trans (card_range _).le

theorem goodSet_even : ∀ r ∈ goodSet, (Mm - r) % Mm % 2 = 0 := by
  intro r hr
  have h := (mem_filter.mp hr)
  have h1 := mem_range.mp h.1
  have h2 := h.2.1
  unfold Mm
  omega

set_option maxRecDepth 20000 in
open Classical in
/-- The quantitative form: from `SigmaDvdAlmostAll q` for `q ∈ {3, 5, 7, 11}`, at least `6x/100`
untouchable numbers lie below `x` for all large `x`. -/
theorem untouchable_count (h3 : SigmaDvdAlmostAll 3) (h5 : SigmaDvdAlmostAll 5)
    (h7 : SigmaDvdAlmostAll 7) (h11 : SigmaDvdAlmostAll 11) :
    ∃ N : ℕ, ∀ x ≥ N, (6 / 100 : ℝ) * x ≤ ((range x).filter Nat.IsUntouchable).card := by
  classical
  set ε : ℝ := 1 / 1200000 with hε
  have hε0 : 0 < ε := by norm_num
  obtain ⟨N1, hN1⟩ := rare_small hε0
  obtain ⟨N2, hN2⟩ := primes_small hε0
  obtain ⟨N3, hN3⟩ := cubes_small hε0
  obtain ⟨N4, hN4⟩ := h3 ε hε0
  obtain ⟨N5, hN5⟩ := h5 ε hε0
  obtain ⟨N6, hN6⟩ := h7 ε hε0
  obtain ⟨N7, hN7⟩ := h11 ε hε0
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 4620 * (Lp + 1) + 2 := ⟨_, rfl⟩
  refine ⟨N1 + N2 + N3 + N4 + N5 + N6 + N7 + 5000 * C + 1, fun x hx => ?_⟩
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hR := hN1 (2 * x) (by omega)
  have hQ := hN2 x (by omega)
  have hK := hN3 x (by omega)
  have hB3 := hN4 (2 * x) (by omega)
  have hB5 := hN5 (2 * x) (by omega)
  have hB7 := hN6 (2 * x) (by omega)
  have hB11 := hN7 (2 * x) (by omega)
  have hbad := bad_card_le (2 * x)
  have hmain := count_main x
  -- class counts
  have hcls : ∀ r ∈ goodSet, ((((range (2 * x)).filter
      (fun n => n % Mm = (Mm - r) % Mm ∧ (sd n : ℝ) < x)).card : ℕ) : ℝ) ≤
      x * (Btot (code ((4620 - r) % 4620)) : ℝ) + Lp := fun r hr =>
    class_count _ (goodSet_even r hr) (x : ℝ) hxpos (2 * x)
  have hcls' := sum_le_sum hcls
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hcls'
  have hdiv : ∀ r ∈ goodSet, ((x : ℝ) / 4620 - 1) ≤ ((x / 4620 : ℕ) : ℝ) := by
    intro r _
    have h := Nat.div_add_mod x 4620
    have h' := Nat.mod_lt x (show 4620 > 0 by norm_num)
    have : (x : ℝ) = 4620 * ((x / 4620 : ℕ) : ℝ) + ((x % 4620 : ℕ) : ℝ) := by
      exact_mod_cast h.symm
    have : ((x % 4620 : ℕ) : ℝ) < 4620 := by exact_mod_cast h'
    linarith
  have hdiv' := sum_le_sum hdiv
  have hmainR : ((∑ r ∈ goodSet, x / 4620 : ℕ) : ℝ) ≤
      (((range x).filter Nat.IsUntouchable).card : ℝ) +
      ((∑ r ∈ goodSet, ((range (2 * x)).filter
        (fun n => n % Mm = (Mm - r) % Mm ∧ (sd n : ℝ) < x)).card : ℕ) : ℝ) +
      ((range (2 * x)).filter IsRare).card + ((range (2 * x)).filter IsBad).card +
      ((range x).filter Nat.Prime).card + ((range x).filter (fun k => k ^ 3 < x ^ 2)).card + 2 := by
    exact_mod_cast hmain
  push_cast at hmainR
  have hbadR : (((range (2 * x)).filter IsBad).card : ℝ) ≤
      ((range (2 * x)).filter (fun n => ¬ 3 ∣ σ 1 n)).card +
      ((range (2 * x)).filter (fun n => ¬ 5 ∣ σ 1 n)).card +
      ((range (2 * x)).filter (fun n => ¬ 7 ∣ σ 1 n)).card +
      ((range (2 * x)).filter (fun n => ¬ 11 ∣ σ 1 n)).card := by exact_mod_cast hbad
  have hgs := goodSet_sum
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hgs
  have hgc : (goodSet.card : ℝ) ≤ 4620 := by exact_mod_cast goodSet_card_le
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, mul_one] at hdiv'
  have hCx : (C : ℝ) * 5000 ≤ x := by
    have : C * 5000 ≤ x := by omega
    exact_mod_cast this
  have hCr : (C : ℝ) = 4620 * ((Lp : ℝ) + 1) + 2 := by rw [hC]; push_cast; ring
  have hgc1 : (goodSet.card : ℝ) * (Lp : ℝ) ≤ 4620 * (Lp : ℝ) :=
    mul_le_mul_of_nonneg_right hgc (by positivity)
  push_cast at hR hB3 hB5 hB7 hB11
  have key := mul_le_mul_of_nonneg_left hgs hxpos.le
  have hsplit : (x : ℝ) * ((goodSet.card : ℝ) * (1 / 4620) -
      ∑ r ∈ goodSet, (Btot (code ((4620 - r) % 4620)) : ℝ)) =
      (goodSet.card : ℝ) * ((x : ℝ) / 4620) -
        (x : ℝ) * ∑ r ∈ goodSet, (Btot (code ((4620 - r) % 4620)) : ℝ) := by ring
  rw [hsplit] at key
  have hLp0 : (0 : ℝ) ≤ Lp := by positivity
  rw [hε] at hR hQ hK hB3 hB5 hB7 hB11
  linarith [hmainR, hcls', hdiv', hbadR, hR, hQ, hK, hB3, hB5, hB7, hB11, hCx, hCr, hgc1, key]


/-- **Erdős (1973); Chen–Zhao (2011):** untouchable integers have lower asymptotic density at least
`0.06`. Proved here from the named hypothesis `SigmaDvdAlmostAll q` for `q ∈ {3, 5, 7, 11}`; the
conclusion is the upstream statement `chen_zhao_untouchable_lower_density` verbatim. -/
theorem chen_zhao_untouchable_lower_density_of_sigmaDvdAlmostAll
    (h3 : SigmaDvdAlmostAll 3) (h5 : SigmaDvdAlmostAll 5) (h7 : SigmaDvdAlmostAll 7)
    (h11 : SigmaDvdAlmostAll 11) :
    (6 / 100 : ℝ) ≤ Set.lowerDensity {m : ℕ | m.IsUntouchable} := by
  classical
  obtain ⟨N, hN⟩ := untouchable_count h3 h5 h7 h11
  have hpd : ∀ b : ℕ, {n : ℕ | n.IsUntouchable}.partialDensity Set.univ b =
      (((range b).filter Nat.IsUntouchable).card : ℝ) / b := by
    intro b
    have e1 : ({n : ℕ | n.IsUntouchable} ∩ Set.univ) ∩ Set.Iio b =
        ↑((range b).filter Nat.IsUntouchable) := by
      ext n; simp [and_comm]
    have e2 : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(range b) := by
      ext n; simp
    simp only [Set.partialDensity, e1, e2, Set.ncard_coe_finset, card_range]
  unfold Set.lowerDensity
  apply Filter.le_liminf_of_le
  · apply Filter.isCoboundedUnder_ge_of_le Filter.atTop (x := 1)
    intro b
    rw [hpd]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · rw [div_le_one (by exact_mod_cast hb)]
      exact_mod_cast (card_filter_le _ _).trans (card_range b).le
  · filter_upwards [Filter.eventually_ge_atTop (N + 1)] with b hb
    rw [hpd]
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    rw [le_div_iff₀ hb0]
    exact hN b (by omega)

/-! ### Discharging `SigmaDvdAlmostAll`: Dirichlet for `Σ 1/p`, then a sieve -/

open ArithmeticFunction.vonMangoldt in
/-- **Dirichlet, `Σ 1/p` form.** The primes in an invertible residue class have divergent
reciprocal sum. Derived from Mathlib's lower bound `Σ_{n ≡ a} Λ(n)/n^x ≥ φ(q)⁻¹/(x-1) - C`: if
`Σ 1/p` converged, a tail of size `< φ(q)⁻¹/2` together with `log p ≤ p^(x-1)/(x-1)` would bound the
same series by `C' + (φ(q)⁻¹/2)/(x-1)`, which fails as `x → 1⁺`. -/
theorem not_summable_prime_inv_residueClass {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0) := by
  intro hf
  set f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0 with hfdef
  have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [hfdef]; split_ifs <;> positivity
  have hφ : (0 : ℝ) < (q.totient : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero)
  obtain ⟨P, hP⟩ : ∃ P : ℕ, ∑' k, f (k + P) < (q.totient : ℝ)⁻¹ / 2 :=
    ((tendsto_sum_nat_add f).eventually (gt_mem_nhds (half_pos hφ))).exists
  set t := ∑' k, f (k + P) with ht
  have ht0 : 0 ≤ t := tsum_nonneg fun k => hf0 _
  set g : ℕ → ℝ := fun n => if P ≤ n then f n else 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [hg]; split_ifs <;> simp [hf0]
  have hgs : Summable g :=
    hf.of_nonneg_of_le hg0 (fun n => by simp only [hg]; split_ifs <;> simp [hf0])
  have hgt : ∑' n, g n = t := by
    have h := hgs.sum_add_tsum_nat_add P
    rw [Finset.sum_eq_zero (fun i hi => by
      simp only [hg]; rw [ite_eq_right (by simp only [mem_range] at hi; omega)])] at h
    rw [← h, zero_add, ht]
    congr 1; ext k; simp only [hg]; rw [ite_eq_left (by omega)]
  set h : ℕ → ℝ := fun n => if n < P then (if n.Prime then residueClass a n else 0) / n else 0
    with hh
  have hh0 : ∀ n, 0 ≤ h n := fun n => by
    simp only [hh]; split_ifs <;> positivity [residueClass_nonneg a n]
  have hhs : Summable h := summable_of_ne_finset_zero (s := range P) (fun n hn => by
    simp only [hh]; rw [ite_eq_right (by simpa using hn)])
  set np : ℕ → ℝ := fun n => (if n.Prime then 0 else residueClass a n) / n with hnp
  have hnp0 : ∀ n, 0 ≤ np n := fun n => by
    simp only [hnp]; split_ifs <;> positivity [residueClass_nonneg a n]
  have hnps : Summable np := summable_residueClass_non_primes_div a
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have key : ∀ x : ℝ, x ∈ Set.Ioc 1 2 →
      (q.totient : ℝ)⁻¹ / (x - 1) - C ≤ ∑' n, np n + ∑' n, h n + t / (x - 1) := by
    intro x hx
    have hx1 : 0 < x - 1 := sub_pos.mpr hx.1
    have hls : Summable fun n : ℕ => residueClass a n / (n : ℝ) ^ x :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| by exact_mod_cast hx.1
    have hle : ∀ n : ℕ, 1 ≤ n → residueClass a n / (n : ℝ) ^ x ≤ residueClass a n / n := by
      intro n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      refine div_le_div_of_nonneg_left (residueClass_nonneg a _) (by linarith) ?_
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn' hx.1.le
    have hpt : ∀ n : ℕ, residueClass a n / (n : ℝ) ^ x ≤ np n + h n + g n / (x - 1) := by
      intro n
      have hg1 : 0 ≤ g n / (x - 1) := div_nonneg (hg0 n) hx1.le
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [residueClass_apply_zero, zero_div]
        linarith [hnp0 0, hh0 0]
      by_cases hpr : n.Prime
      · have hnp' : np n = 0 := by simp only [hnp, ite_eq_left hpr, zero_div]
        by_cases hnP : n < P
        · have : h n = residueClass a n / n := by simp only [hh, ite_eq_left hnP, ite_eq_left hpr]
          linarith [hle n hn]
        · by_cases hcl : (n : ZMod q) = a
          · have hrc : residueClass a n = Real.log n := by
              simp only [residueClass, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left hcl,
                ArithmeticFunction.vonMangoldt_apply_prime hpr]
            have hgn : g n = 1 / n := by
              simp only [hg, hfdef, ite_eq_left (show P ≤ n by omega),
                ite_eq_left (And.intro hpr hcl)]
            rw [hrc, hgn]
            have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
            have hlog := Real.log_le_rpow_div hn0.le hx1
            have hsplit : (n : ℝ) ^ x = n * (n : ℝ) ^ (x - 1) := by
              rw [← Real.rpow_one_add' hn0.le (by linarith)]; congr 1; ring
            have hpow : 0 < (n : ℝ) ^ (x - 1) := Real.rpow_pos_of_pos hn0 _
            have hh' : h n = 0 := by simp only [hh, ite_eq_right hnP]
            rw [hnp', hh', zero_add, zero_add, hsplit, div_le_iff₀ (by positivity)]
            have : 1 / (n : ℝ) / (x - 1) * (n * (n : ℝ) ^ (x - 1)) =
                (n : ℝ) ^ (x - 1) / (x - 1) := by field_simp
            linarith
          · have hrc : residueClass a n = 0 := by
              simp only [residueClass, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right hcl]
            rw [hrc, zero_div]
            linarith [hh0 n]
      · have hh' : h n = 0 := by simp only [hh]; split_ifs <;> simp
        have : np n = residueClass a n / n := by simp only [hnp, ite_eq_right hpr]
        linarith [hle n hn]
    calc (q.totient : ℝ)⁻¹ / (x - 1) - C ≤ ∑' n, residueClass a n / (n : ℝ) ^ x := hC hx
      _ ≤ ∑' n, (np n + h n + g n / (x - 1)) :=
          hls.tsum_le_tsum hpt ((hnps.add hhs).add (hgs.div_const _))
      _ = ∑' n, np n + ∑' n, h n + t / (x - 1) := by
          rw [(hnps.add hhs).tsum_add (hgs.div_const _), hnps.tsum_add hhs, tsum_div_const, hgt]
  set d := (q.totient : ℝ)⁻¹ - t with hd
  have hd0 : 0 < d := by linarith
  set K := ∑' n, np n + ∑' n, h n + C with hK
  set e := min 1 (d / (2 * (|K| + 1))) with he
  have hK1 : 0 < 2 * (|K| + 1) := by positivity
  have he0 : 0 < e := lt_min one_pos (div_pos hd0 hK1)
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e ≤ d / (2 * (|K| + 1)) := min_le_right _ _
  have hk := key (1 + e) ⟨by linarith, by linarith⟩
  rw [show 1 + e - 1 = e by ring] at hk
  have hde : d / e ≤ K := by
    rw [hd, sub_div]; linarith
  have hde2 : 2 * (|K| + 1) ≤ d / e := by
    rw [le_div_iff₀ he0]; rw [le_div_iff₀ hK1] at he2; linarith
  linarith [le_abs_self K]

/-- Partial sums of `1/p` over primes in an invertible residue class are unbounded. -/
theorem exists_prime_inv_sum_ge {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (T : ℝ) :
    ∃ N : ℕ, T ≤ ∑ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a), (1 : ℝ) / p := by
  have hf0 : ∀ n : ℕ, 0 ≤ (if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0) := fun n => by
    split_ifs <;> positivity
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf0).mp
    (not_summable_prime_inv_residueClass ha)
  obtain ⟨N, hN⟩ := (h.eventually_ge_atTop T).exists
  exact ⟨N, by rw [Finset.sum_filter]; exact hN⟩

/-- A prime `p` dividing `n` exactly contributes the factor `p + 1` to `σ(n)`. -/
theorem dvd_sigma_of_exact {q p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hp2 : ¬ p ^ 2 ∣ n)
    (hq : q ∣ p + 1) : q ∣ σ 1 n := by
  obtain ⟨m, rfl⟩ := hpn
  have hpm : ¬ p ∣ m := by
    rintro ⟨k, rfl⟩; exact hp2 ⟨k, by ring⟩
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpm
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hs : σ 1 p = p + 1 := by
    have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
    rw [pow_one] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_one]; ring
  rw [hs]
  exact Dvd.dvd.mul_right hq _

/-- Exact divisibility by `p` is read off modulo any multiple of `p²`. -/
theorem exact_mod_iff {p ρ L : ℕ} (h : p ^ 2 ∣ L) :
    (p ∣ ρ % L ∧ ¬ p ^ 2 ∣ ρ % L) ↔ (p ∣ ρ ∧ ¬ p ^ 2 ∣ ρ) := by
  have h1 : p ∣ L := (dvd_pow_self p two_ne_zero).trans h
  rw [Nat.dvd_mod_iff h1, Nat.dvd_mod_iff h]

/-- Among `0 ≤ j < p²`, exactly `p² - p + 1` are not exactly divisible by `p`. -/
theorem local_count {p : ℕ} (hp : p.Prime) :
    ∑ j ∈ range (p ^ 2), (if ¬ (p ∣ j ∧ ¬ p ^ 2 ∣ j) then (1 : ℝ) else 0) =
      (p : ℝ) ^ 2 - p + 1 := by
  rw [Finset.sum_boole]
  have hsplit := Finset.card_filter_add_card_filter_not (s := range (p ^ 2))
    (fun j => p ∣ j ∧ ¬ p ^ 2 ∣ j)
  have hp1 := hp.one_lt
  have hbad : ((range (p ^ 2)).filter (fun j => p ∣ j ∧ ¬ p ^ 2 ∣ j)).card = p - 1 := by
    have hsq : (p ^ 2 - 1).succ = p ^ 2 := by
      have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
      omega
    have e : (range (p ^ 2)).filter (fun j => p ∣ j ∧ ¬ p ^ 2 ∣ j) =
        (range (p ^ 2 - 1).succ).filter (fun k => k ≠ 0 ∧ p ∣ k) := by
      rw [hsq]; ext j; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨hj, h1, h2⟩
        exact ⟨hj, fun h0 => h2 (h0 ▸ dvd_zero _), h1⟩
      · rintro ⟨hj, h0, h1⟩
        exact ⟨hj, h1, fun h2 => h0 (Nat.eq_zero_of_dvd_of_lt h2 hj)⟩
    rw [e, Nat.card_multiples']
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    have h2 : (r + 1) ^ 2 = r * (r + 2) + 1 := by ring
    rw [h2, Nat.add_sub_cancel, Nat.add_sub_cancel]
    apply Nat.div_eq_of_lt_le <;> nlinarith
  rw [hbad] at hsplit
  have hR : ((p - 1 : ℕ) : ℝ) + (((range (p ^ 2)).filter
      (fun j => ¬ (p ∣ j ∧ ¬ p ^ 2 ∣ j))).card : ℝ) = (p : ℝ) ^ 2 := by
    rw [card_range] at hsplit; exact_mod_cast hsplit
  rw [Nat.cast_sub hp.one_le, Nat.cast_one] at hR
  linarith

/-- **Sieve.** The `n < X` with no prime of `S` dividing them exactly number at most
`X ∏_{p ∈ S} (1 - (p-1)/p²) + ∏_{p ∈ S} p²`. -/
theorem sieve_count (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (X : ℕ) :
    (((range X).filter (fun n => ∀ p ∈ S, ¬ (p ∣ n ∧ ¬ p ^ 2 ∣ n))).card : ℝ) ≤
      X * ∏ p ∈ S, (((p : ℝ) ^ 2 - p + 1) / (p : ℝ) ^ 2) + ∏ p ∈ S, (p : ℝ) ^ 2 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, M = ∏ p ∈ S, p ^ 2 := ⟨_, rfl⟩
  have hMpos : 0 < M := hM ▸ Finset.prod_pos fun p hp => pow_pos (hS p hp).pos 2
  have hMR : (M : ℝ) = ∏ p ∈ S, (p : ℝ) ^ 2 := by rw [hM]; push_cast; rfl
  set G : ℕ → Prop := fun n => ∀ p ∈ S, ¬ (p ∣ n ∧ ¬ p ^ 2 ∣ n) with hG
  have hper : ∀ n, G (n % M) ↔ G n := by
    intro n
    have : ∀ p ∈ S, ((p ∣ n % M ∧ ¬ p ^ 2 ∣ n % M) ↔ (p ∣ n ∧ ¬ p ^ 2 ∣ n)) := fun p hp =>
      exact_mod_iff (hM ▸ Finset.dvd_prod_of_mem _ hp)
    simp only [hG]
    exact ⟨fun h p hp hc => h p hp ((this p hp).mpr hc),
      fun h p hp hc => h p hp ((this p hp).mp hc)⟩
  -- the count over one period, by CRT
  have hcnt : (((range M).filter G).card : ℝ) = ∏ p ∈ S, ((p : ℝ) ^ 2 - p + 1) := by
    have hpw : (S.toList.map (fun p => p ^ 2)).Pairwise Nat.Coprime := by
      rw [List.pairwise_map]
      exact (S.nodup_toList).pairwise_of_forall_ne fun a ha b hb hab =>
        Nat.Coprime.pow 2 2 ((Nat.coprime_primes (hS a (by simpa using ha))
          (hS b (by simpa using hb))).mpr hab)
    have hc := crt_list S.toList (fun p => p ^ 2) hpw
      (fun p j => if ¬ (p ∣ j ∧ ¬ p ^ 2 ∣ j) then (1 : ℝ) else 0)
    simp only [Finset.prod_map_toList] at hc
    rw [← hM] at hc
    simp only [Finset.prod_boole] at hc
    rw [Finset.sum_boole] at hc
    rw [Finset.prod_congr rfl (fun p hp => local_count (hS p hp))] at hc
    rw [← hc]
    congr 2
    ext ρ
    simp only [mem_filter, mem_range, hG]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun p hp hc => h2 p hp ((exact_mod_iff dvd_rfl).mp hc)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun p hp hc => h2 p hp ((exact_mod_iff dvd_rfl).mpr hc)⟩
  -- every n < X lies in a residue class of a good residue
  have hsub : (range X).filter G ⊆ ((range M).filter G).biUnion
      (fun ρ => (range X).filter (fun n => n % M = ρ ∧ (n : ℝ) < X)) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    rw [mem_biUnion]
    refine ⟨n % M, ?_, ?_⟩
    · rw [mem_filter, mem_range]
      exact ⟨Nat.mod_lt _ hMpos, (hper n).mpr hn.2⟩
    · rw [mem_filter, mem_range]
      exact ⟨hn.1, rfl, by exact_mod_cast hn.1⟩
  have hc1 := (card_le_card hsub).trans card_biUnion_le
  have hc2 : ((∑ ρ ∈ (range M).filter G,
      ((range X).filter (fun n => n % M = ρ ∧ (n : ℝ) < X)).card : ℕ) : ℝ) ≤
      ∑ ρ ∈ (range M).filter G, ((X : ℝ) / M + 1) := by
    push_cast
    exact sum_le_sum fun ρ _ => card_mod_lt M ρ X hMpos X (Nat.cast_nonneg _)
  rw [sum_const, nsmul_eq_mul, hcnt] at hc2
  have hc1R : (((range X).filter G).card : ℝ) ≤ ((∑ ρ ∈ (range M).filter G,
      ((range X).filter (fun n => n % M = ρ ∧ (n : ℝ) < X)).card : ℕ) : ℝ) := by
    exact_mod_cast hc1
  have hc3 := hc1R.trans hc2
  have hMR0 : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hle : ∏ p ∈ S, ((p : ℝ) ^ 2 - p + 1) ≤ ∏ p ∈ S, (p : ℝ) ^ 2 := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
      nlinarith
    · intro p hp
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
      linarith
  have hdiv : ∏ p ∈ S, (((p : ℝ) ^ 2 - p + 1) / (p : ℝ) ^ 2) =
      (∏ p ∈ S, ((p : ℝ) ^ 2 - p + 1)) / (M : ℝ) := by
    rw [Finset.prod_div_distrib, ← hMR]
  rw [hdiv, ← hMR]
  have : (∏ p ∈ S, ((p : ℝ) ^ 2 - p + 1)) * ((X : ℝ) / (M : ℝ) + 1) =
      X * ((∏ p ∈ S, ((p : ℝ) ^ 2 - p + 1)) / (M : ℝ)) + ∏ p ∈ S, ((p : ℝ) ^ 2 - p + 1) := by
    field_simp
  rw [← hMR] at hle
  linarith

/-- **`SigmaDvdAlmostAll q` holds for every `q ≥ 1`.** Primes `p ≡ -1 (mod q)` have `Σ 1/p = ∞`;
an `n` divisible exactly by one of them has `q ∣ p + 1 ∣ σ(n)`, and the sieve shows the remaining
`n` have density at most `∏ (1 - (p-1)/p²) ≤ exp(-Σ 1/(2p))`, which is arbitrarily small. -/
theorem sigmaDvdAlmostAll {q : ℕ} (hq : 0 < q) : SigmaDvdAlmostAll q := by
  have : NeZero q := ⟨hq.ne'⟩
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_prime_inv_sum_ge (q := q) (a := -1) isUnit_one.neg (4 / ε)
  set S := (range N0).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = -1) with hSdef
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp hp).2.1
  have hSq : ∀ p ∈ S, q ∣ p + 1 := by
    intro p hp
    have h := (mem_filter.mp hp).2.2
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [h]; ring
  set M : ℝ := ∏ p ∈ S, (p : ℝ) ^ 2 with hMdef
  have hM0 : 0 ≤ M := by positivity
  set s := ∑ p ∈ S, (1 : ℝ) / p with hs
  have hprod : ∏ p ∈ S, (((p : ℝ) ^ 2 - p + 1) / (p : ℝ) ^ 2) ≤ ε / 2 := by
    have h1 : ∀ p ∈ S, ((p : ℝ) ^ 2 - p + 1) / (p : ℝ) ^ 2 ≤
        Real.exp (-(1 / 2) * (1 / p)) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hSp p hp).two_le
      have hpos : (0 : ℝ) < p := by linarith
      calc ((p : ℝ) ^ 2 - p + 1) / (p : ℝ) ^ 2 ≤ -(1 / 2) * (1 / p) + 1 := by
            rw [div_le_iff₀ (by positivity)]
            have : (-(1 / 2) * (1 / (p : ℝ)) + 1) * (p : ℝ) ^ 2 = (p : ℝ) ^ 2 - p / 2 := by
              field_simp; ring
            rw [this]; linarith
        _ ≤ Real.exp (-(1 / 2) * (1 / p)) := Real.add_one_le_exp _
    have h0 : ∀ p ∈ S, 0 ≤ ((p : ℝ) ^ 2 - p + 1) / (p : ℝ) ^ 2 := by
      intro p hp
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hSp p hp).one_le
      apply div_nonneg _ (by positivity)
      nlinarith
    calc ∏ p ∈ S, (((p : ℝ) ^ 2 - p + 1) / (p : ℝ) ^ 2)
        ≤ ∏ p ∈ S, Real.exp (-(1 / 2) * (1 / p)) := Finset.prod_le_prod₀ h0 h1
      _ = Real.exp (-(s / 2)) := by
          rw [← Real.exp_sum, ← Finset.mul_sum, ← hs]; ring_nf
      _ ≤ ε / 2 := by
          rw [Real.exp_neg]
          have hs4 : 4 / ε ≤ s := hN0
          have he := Real.add_one_le_exp (s / 2)
          have hpos : 0 < 2 / ε := by positivity
          have h2 : 2 / ε ≤ Real.exp (s / 2) := by
            have : 2 / ε = (4 / ε) / 2 := by ring
            linarith
          calc (Real.exp (s / 2))⁻¹ ≤ (2 / ε)⁻¹ := inv_anti₀ hpos h2
            _ = ε / 2 := by rw [inv_div]
  refine ⟨⌈2 * M / ε⌉₊, fun X hX => ?_⟩
  have hX' : 2 * M / ε ≤ X := Nat.ceil_le.mp hX
  have hsub : (range X).filter (fun n => ¬ q ∣ σ 1 n) ⊆
      (range X).filter (fun n => ∀ p ∈ S, ¬ (p ∣ n ∧ ¬ p ^ 2 ∣ n)) := by
    intro n hn
    rw [mem_filter] at hn ⊢
    exact ⟨hn.1, fun p hp hpn => hn.2 (dvd_sigma_of_exact (hSp p hp) hpn.1 hpn.2 (hSq p hp))⟩
  have hc := sieve_count S hSp X
  have hc' : (((range X).filter (fun n => ¬ q ∣ σ 1 n)).card : ℝ) ≤
      X * ∏ p ∈ S, (((p : ℝ) ^ 2 - p + 1) / (p : ℝ) ^ 2) + M :=
    le_trans (by exact_mod_cast card_le_card hsub) hc
  have h1 : (X : ℝ) * ∏ p ∈ S, (((p : ℝ) ^ 2 - p + 1) / (p : ℝ) ^ 2) ≤ X * (ε / 2) :=
    mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
  have h2 : M ≤ ε * X / 2 := by
    rw [div_le_iff₀ hε] at hX'; linarith
  linarith

/-- **Erdős (1973); Chen–Zhao (2011):** untouchable integers have lower asymptotic density at
least `0.06`. The upstream statement `chen_zhao_untouchable_lower_density`, verbatim, with no
hypotheses. -/
theorem chen_zhao_untouchable_lower_density :
    (6 / 100 : ℝ) ≤ Set.lowerDensity {m : ℕ | m.IsUntouchable} :=
  chen_zhao_untouchable_lower_density_of_sigmaDvdAlmostAll (sigmaDvdAlmostAll (by norm_num))
    (sigmaDvdAlmostAll (by norm_num)) (sigmaDvdAlmostAll (by norm_num))
    (sigmaDvdAlmostAll (by norm_num))

end UntouchableNumber
