/-
  Certificates.lean
  Concrete Hermitian self-orthogonal generator matrices G_D over F_9
  for all 14 verified qutrit EAQECC lower-bound record codes.
-/
import Statements

namespace QutritEAQECC.Certificates
open QutritEAQECC.F9

/-- Generator matrix G_D (2 × 11) for [[11, 0, 9; 7]]_3 (beats 8–10). -/
def cert_11_0_9_7 : List (List F9) := [
  [  w,  z0, tw2,  tw,  w2,   w,  tw, tw2,  tw, tw2, tw1],
  [ z0,  z1,  w1,  w1,  tw,  tw,  w2,  tw,  tw,   w,  tw]
]

/-- Generator matrix G_D (2 × 13) for [[13, 0, 11; 9]]_3 (beats 10–12). -/
def cert_13_0_11_9 : List (List F9) := [
  [  w,  z0, tw1,   w,   w, tw2,  w1,  z1,  w2,  tw,  w1,   w, tw2],
  [ z0,  z1, tw1,  z2, tw1,  w1, tw2,  z1,  z1, tw2,   w,  w2,  z0]
]

/-- Generator matrix G_D (3 × 11) for [[11, 0, 8; 5]]_3 (beats 7–9). -/
def cert_11_0_8_5 : List (List F9) := [
  [  w,  z0,  z0,  z1,  w2,   w,  tw,  w2,  z0,  w2,   w],
  [ z0,   w,  z0,  z1,   w, tw1,  tw, tw1, tw1,  z2,  w2],
  [ z0,  z0,   w,  tw,  tw, tw2,  w2,  z2,  z1,   w,   w]
]

/-- Generator matrix G_D (3 × 12) for [[12, 0, 9; 6]]_3 (beats 8–10). -/
def cert_12_0_9_6 : List (List F9) := [
  [ z1,  z0,  z0, tw2,  tw, tw2,  z0,   w,   w, tw2,  z2,  z1],
  [ z0,   w,  z0,  z0,  w1, tw2,  tw,  z1,  tw,  z1,  tw,  w2],
  [ z0,  z0,   w,  w1,  tw,  tw,  tw,  z0, tw2,  w1,  w1, tw2]
]

/-- Generator matrix G_D (3 × 14) for [[14, 0, 11; 8]]_3 (beats 9–12). -/
def cert_14_0_11_8 : List (List F9) := [
  [ z1,  z0,  z0,  w2,  w2,  z2,   w, tw1,  w1,  tw,   w,  z1,  z2,  z0],
  [ z0,   w,  z0,  w1,  tw,  z1,   w,  tw,   w,  z1,  tw,   w,  w2,   w],
  [ z0,  z0,  z1,  z2,  w1, tw1,  tw,   w,  z2,  z1,  z0,  w1,  w2, tw1]
]

/-- Generator matrix G_D (3 × 18) for [[18, 0, 14; 12]]_3 (beats 13–16). -/
def cert_18_0_14_12 : List (List F9) := [
  [  w,  z0,  z0,   w,  w2,  z0,  z1,  z1,  w1, tw2,  w1,  z1, tw1,  z1,  w1,  tw,   w,  w1],
  [ z0,   w,  z0,  z1,  z0, tw1,  w2,  z2,  w2, tw1,  z2,  w2,  z2,  z1, tw1,  w2,  z0,  z2],
  [ z0,  z0,  z1,  z2,  z1,  tw,  z2, tw1,  z1,  z2, tw2,   w,  z0,  w2,  z2,   w,  w1,   w]
]

/-- Generator matrix G_D (4 × 12) for [[12, 0, 8; 4]]_3 (beats 7–9). -/
def cert_12_0_8_4 : List (List F9) := [
  [ w2,  w1,  z1,   w,  w2,   w, tw1,  w1, tw1,  w2,  tw,   w],
  [tw1,  w1,   w,  z2, tw2,  w1,  z1,  z1,  w2, tw1,   w,   w],
  [ z1,   w, tw2, tw1,  w1,  w2, tw1,  w1,   w,  tw,  w1,  z0],
  [ tw,  z2, tw2, tw1,  tw,  z1,   w, tw1,  tw, tw1,  z1, tw2]
]

/-- Generator matrix G_D (4 × 15) for [[15, 0, 10; 7]]_3 (beats 9–12). -/
def cert_15_0_10_7 : List (List F9) := [
  [ tw,  tw,  z0,   w,  w1, tw2,  w2,  w1,  z1,  tw,  z1,  w2,  w1,  z0,  z2],
  [tw2, tw1, tw2, tw2,  z1,  z1,  tw, tw1, tw2, tw1,  w1, tw1,  z1,  z1,  z1],
  [tw1,  z2,  w1,   w, tw1,  z1,  z1,  z2,  z1, tw1,  tw,   w,   w,  z1, tw2],
  [ w2,  w1,  w2,  z1,   w, tw1,   w,  tw, tw2,  z0,  z0,   w,  z0,  z0,   w]
]

/-- Generator matrix G_D (4 × 16) for [[16, 0, 11; 8]]_3 (beats 10–13). -/
def cert_16_0_11_8 : List (List F9) := [
  [ tw,  z2,  tw,  tw, tw1,  z2, tw2, tw2, tw1,   w,  z0, tw2, tw2,  z1,  z1,   w],
  [ z2,  w1, tw1,   w,  z0,  z0,   w,  w2,  z2,   w,  tw,   w,  w1,  z1, tw1,  z2],
  [ tw,  w1,   w,  z2,   w,  z2,  w1,  w1, tw2,  w1,   w,  w2,  z2,  tw,  w1,  z2],
  [tw2,   w,  w1,  w1,  w2,  tw,  w1, tw1,   w, tw2,  z2, tw2, tw1,  z2,  z0,  z1]
]

/-- Generator matrix G_D (4 × 17) for [[17, 0, 12; 9]]_3 (beats 10–13). -/
def cert_17_0_12_9 : List (List F9) := [
  [  w,  z0,  z0,  z0, tw1,  tw,  tw, tw2,  w2,  w1, tw2,  w2, tw2,  z1,  z1,  w2,  z2],
  [ z0,   w,  z0,  z0,   w, tw2,  z0, tw1,  z1, tw1,  z0,   w,  z2,  z2,   w,  w1, tw1],
  [ z0,  z0,   w,  z0,  w2, tw2, tw1,  w2,  w1, tw2, tw2, tw2, tw2,   w,  w1,  z1, tw2],
  [ z0,  z0,  z0,  z1,  w2,  z1,  w1,  z2, tw1,  z2,  z2,   w, tw1, tw1,   w, tw1, tw2]
]

/-- Generator matrix G_D (4 × 18) for [[18, 0, 13; 10]]_3 (beats 11–15). -/
def cert_18_0_13_10 : List (List F9) := [
  [  w,  z0,  z0,  z0,  z2, tw1, tw2, tw2,  z1,  z2,  w1,  z0,  w2, tw1,  z0,  tw,  w2,  z2],
  [ z0,  z1,  z0,  z0, tw2,  z1,  z0,  z2,  z1,  z1,   w,   w, tw2,   w,  w2,  tw,  z1,   w],
  [ z0,  z0,  z1,  z0,  w2,  z2,  tw, tw2, tw2,  w1,  z0,   w, tw2, tw1,  z1,   w,  w2, tw1],
  [ z0,  z0,  z0,   w, tw2,  z2,  w1,  z2, tw2,  tw,  z2, tw1, tw1,  tw,  tw,  z2,  z1,  z0]
]

/-- Generator matrix G_D (4 × 19) for [[19, 0, 14; 11]]_3 (beats 12–16). -/
def cert_19_0_14_11 : List (List F9) := [
  [ z1,  z0,  z0,  z0, tw1,  z1,  z1,  tw,   w, tw1,  w1,  z1, tw2,  tw,  w1,  z2,  z1,  tw, tw2],
  [ z0,  z1,  z0,  z0,  z0,  w1,  z2,  z2, tw1,  w2,  w2, tw2,  tw,  tw,   w,  z0,  tw,   w,  z2],
  [ z0,  z0,  z1,  z0,  w2,  z0,  w1,  w1,   w,  w2,  w1,  tw,  w1,  w2,  z1, tw1,  w2,  z1,  w2],
  [ z0,  z0,  z0,   w,  z1,  tw,  z2,  tw,  w1, tw2,  w2, tw1,  w1,   w, tw1,   w,  w1,  z1,  z0]
]

/-- Generator matrix G_D (4 × 21) for [[21, 0, 15; 13]]_3 (beats 12–16). -/
def cert_21_0_15_13 : List (List F9) := [
  [  w,  z0,  z0,  z0,   w,  w2,  tw,  tw,  w2, tw2,  w1,  z2, tw1,  z0,   w,  z2, tw1,  z1,  tw,  w1,  w1],
  [ z0,   w,  z0,  z0,  z1,  z1,  z2,  tw,   w,  z1,   w, tw2,  w2,  z1,  w1, tw1,  z0,  z0, tw2, tw2,  w2],
  [ z0,  z0,  z1,  z0,  z2,  tw,  w2, tw2,  z1,  w1,  z2,  z2, tw2,  w2,  z1,  z0,  tw,  tw, tw2, tw1,  z1],
  [ z0,  z0,  z0,   w,  w2,   w,  z1,  w2,   w,  z2,   w, tw2,  w2,  z2, tw1,   w,  w2,  z1,   w,   w,   w]
]

/-- Generator matrix G_D (4 × 22) for [[22, 0, 16; 14]]_3 (beats 12–16). -/
def cert_22_0_16_14 : List (List F9) := [
  [  w,  z0,  z0,  z0,   w,  z2,  w1,   w,  tw,  tw, tw2,  z0,  z2,  z2,   w,  w1, tw1,  z0,  z1, tw1,  w2, tw2],
  [ z0,  z1,  z0,  z0, tw2,   w, tw1,  w2,  w1,  z2, tw1,  z1,   w,  w1,  z0,  tw,  tw,  w1,  z1,  z1,  tw,  z1],
  [ z0,  z0,  z1,  z0,  tw,  w2,   w,  z1,  tw,   w,  z2,  w2,   w, tw1, tw2,  z1, tw1, tw1,  z1,  z0, tw2,  z0],
  [ z0,  z0,  z0,  z1,  z2,  w1,  w2,  w2,  w2,  z0,  z2,  tw,  tw, tw1,  w1,  z0, tw1,  w2,  w1,  z2, tw2,   w]
]

end QutritEAQECC.Certificates
