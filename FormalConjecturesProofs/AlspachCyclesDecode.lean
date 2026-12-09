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

public import Mathlib

/-!
# Decoder for packed Alspach certificates

`decode` unpacks a list of natural numbers, read as one stream of hexadecimal digits (least
significant first), into vertex lists: digit `d ∈ [1, 14]` is vertex `d - 1`, digit `F` ends a
cycle. It is only a way to store certificates compactly; `AlspachCyclesFC.check` re-checks
whatever it produces.
-/

@[expose] public section

namespace AlspachConjecture

/-- Stream decoder with fuel. -/
def decAux (n : ℕ) [NeZero n] :
    ℕ → ℕ → List ℕ → List (Fin n) → List (List (Fin n)) → List (List (Fin n))
  | 0, _, _, cur, acc => cur :: acc
  | f + 1, x, xs, cur, acc =>
    if x = 0 then
      match xs with
      | [] => cur :: acc
      | y :: ys => decAux n f y ys cur acc
    else if x % 16 = 15 then decAux n f (x / 16) xs [] (cur :: acc)
    else decAux n f (x / 16) xs (Fin.ofNat n (x % 16 - 1) :: cur) acc

/-- Decode one packed certificate. -/
def decode (n : ℕ) [NeZero n] : List ℕ → List (List (Fin n))
  | [] => []
  | x :: xs => decAux n 100000 x xs [] []

end AlspachConjecture
