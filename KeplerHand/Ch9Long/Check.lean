module

public import Mathlib

/-! Chapter 9, section 9, "Forming the entries": the cubic of (C), the values assigned to `f` and `f²`, the entries
`O, A, B, W, U, V` of one ordered face for one lift choice, and the eight terms of (8) made from them. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck

/-- coefficients of an ordered face, over any field; only what the long side uses -/
structure Dat (α : Type) where
  c : α
  w : Fin 3 → α
  s : Fin 3 → α
  g : α
  m : α
  P : Fin 3 → α
  A : α
  D : Fin 3 → α
  E : α
  H : α
  L : α
  N23 : α
  N21 : α
  N31 : α
  N32 : α
  /-- reduction of the first weight -/
  eta : α
  EA : α
  EB : α
  M : Fin 3 → α
  /-- lower bounds of the two signed terms in the extra payment -/
  e1 : α
  e2 : α
  /-- lower and upper bound for `G` -/
  Gl : α
  Gu : α

variable {α : Type} [Field α]

/-- the cubic (C) from its four entries -/
def bern (c : Fin 4 → α) (f : α) : α :=
  c 0 * (1 - f) ^ 3 + 3 * c 1 * f * (1 - f) ^ 2 + 3 * c 2 * f ^ 2 * (1 - f) + c 3 * f ^ 3

/-- values assigned to `f` and `f²` -/
def l1 : Fin 4 → α := ![0, 1 / 3, 2 / 3, 1]
def l2 : Fin 4 → α := ![0, 0, 1 / 3, 1]
/-- lift choices in units of `.26` -/
def lift (n i : Fin 3) (a b : α) : α := (![![0, b, a + b], ![a + b, 0, 0], ![b, 0, a]] : _) n i
/-- lift factor of an entry -/
def lft (n i : Fin 3) : Fin 5 → α :=
  ![0, lift n i 1 0, lift n i 0 1, lift n i 1 0 / 2, lift n i 0 1 / 2]
def base : Fin 5 → Fin 5 := ![0, 1, 2, 0, 0]

/-- angular part and edge of an entry; `θ I i j` with `i = 3` for the edge -/
def angc (F : Dat α) (θ : Fin 5 → Fin 4 → Fin 4 → α) (n : Fin 3) (I : Fin 5) (j : Fin 4) : α :=
  (F.w 0 * θ I 0 j + F.s 0 * (13 / 50) * (lft n 0 I * θ (base I) 0 j)) +
  (F.w 1 * θ I 1 j + F.s 1 * (13 / 50) * (lft n 1 I * θ (base I) 1 j)) +
  (F.w 2 * θ I 2 j + F.s 2 * (13 / 50) * (lft n 2 I * θ (base I) 2 j)) + F.A * θ I 3 j

/-- the part of the remaining terms that is affine in `(a, b)` -/
def rlin (F : Dat α) (n : Fin 3) (l a b : α) : α :=
  F.c + F.eta * F.Gl - F.g * F.Gu + F.m * (13 / 50 * lift n 0 a b) * F.Gu
  + 13 / 50 * (F.P 0 * lift n 0 a b + F.P 1 * lift n 1 a b + F.P 2 * lift n 2 a b)
  + F.D 0 * (5 / 54 + 3 / 5 * l * (1 - 13 / 100 * (a + 2 * b)))
  + F.E * (3 / 5 * l * (1 - 13 / 100 * (a + 2 * b)))
  - F.D 1 * (13 / 100 * (a + b)) - F.D 2 * (13 / 100 * b)
  + F.L * (13 / 50 * (lift n 1 a b + lift n 2 a b)) * (5 / 54)
/-- the bilinear part, polarized -/
def rbil (F : Dat α) (n : Fin 3) (l q a b a' b' : α) : α :=
  3 / 5 * l * F.L * (13 / 50) * ((1 - 13 / 100 * (a + 2 * b)) * (lift n 1 a' b' + lift n 2 a' b')
    + (1 - 13 / 100 * (a' + 2 * b')) * (lift n 1 a b + lift n 2 a b)) / 2
  + F.H * (9 / 25) * q * ((1 - 13 / 100 * (a + 2 * b)) * (1 - 13 / 100 * (a' + 2 * b')))
  - 13 / 50 * (13 / 100) * ((F.N23 * lift n 2 a b + F.N21 * lift n 0 a b) * (a' + b')
    + (F.N23 * lift n 2 a' b' + F.N21 * lift n 0 a' b') * (a + b)) / 2
  - 13 / 50 * (13 / 100) * ((F.N31 * lift n 0 a b + F.N32 * lift n 1 a b) * b'
    + (F.N31 * lift n 0 a' b' + F.N32 * lift n 1 a' b') * b) / 2
def rst (F : Dat α) (n : Fin 3) (l q a b a' b' : α) : α :=
  (rlin F n l a b + rlin F n l a' b') / 2 + rbil F n l q a b a' b'

/-- the extra payment, choice 2 only -/
def extra (F : Dat α) (l : α) : α :=
  F.P 2 - (11 / 50 + 9 / 20 * l) * F.s 2 + F.e1 + 5 / 54 * F.L + l * F.e2

/-- entries `O, A, B, W, U, V` -/
def ent6 (F : Dat α) (θ : Fin 5 → Fin 4 → Fin 4 → α) (n : Fin 3) (j : Fin 4) : Fin 6 → α :=
  let l := l1 j
  let q := l2 j
  ![angc F θ n 0 j + rst F n l q 0 0 0 0, angc F θ n 1 j + rst F n l q 1 0 1 0,
    angc F θ n 2 j + rst F n l q 0 1 0 1,
    (angc F θ n 1 j + angc F θ n 2 j - F.M n) / 2 + rst F n l q 1 0 0 1
      + ![0, 0, 129 / 50 * (13 / 50) ^ 2 / 2 * extra F l] n,
    angc F θ n 3 j + rst F n l q 0 0 1 0 - F.EA / 2, angc F θ n 4 j + rst F n l q 0 0 0 1]

/-- the eight columns of (8) -/
def col (F : Dat α) (θ : Fin 5 → Fin 4 → Fin 4 → α) (n : Fin 3) (k : Fin 8) (j : Fin 4) : α :=
  let e := ent6 F θ n j
  ![e 0, e 1, e 2, e 3, e 4, e 5, e 2 + 2 * e 5 - F.EB, e 4 + e 5 + 3 / 4 * e 3 - F.EB / 2] k

end KeplerHand.Ch9.LongCheck
