module

public import KeplerHand.Contracts.Ch9Data
public import KeplerHand.Ch9Long.Check

/-! Chapter 9, section 9: the data over `ℚ`, the printed table of functionals, and the hypotheses of Chapter 20 for them. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck

def vertQ : Lab → Fin 4 → ℚ
  | .A => ![11009, 0, 0, 0]
  | .B => ![11956, 802, 3103, 9456]
  | .C => ![5145, 6678, 0, 0]
  | .D => ![15342, 842, 3461, 9030]
  | .E => ![14708, 0, 4038, 10153]
  | .X => ![1840, 6387, 0, 0]


def cTQ (x y z : Lab) : ℚ := if x = .X ∨ y = .X ∨ z = .X then 56 else 0

def priceQ₀ : Lab → Lab → Lab → ℚ
  | .A, .C, .X => 6998 | .C, .A, .X => 7647 | .X, .A, .C => 7332
  | .A, .B, .C => 6113 | .B, .A, .C => 7649 | .C, .A, .B => 8442
  | .A, .B, .E => 5894 | .B, .A, .E => 7080 | .E, .A, .B => 6842
  | .B, .B, .C => 5163 | .C, .B, .B => 4975
  | .B, .D, .E => 8176 | .D, .B, .E => 7122 | .E, .B, .D => 7827
  | .B, .B, .D => 8628 | .D, .B, .B => 7437
  | .D, .D, .E => 7532 | .E, .D, .D => 7369
  | _, _, _ => 0
def priceQ (x y z : Lab) : ℚ := max (priceQ₀ x y z) (priceQ₀ x z y)


def edge₀Q : Lab → Lab → Lab → Fin 7 → ℚ
  | .A, .B, .C => ![11813, 3831, 3328, -1131, 4145, 11316, 12209]
  | .A, .B, .E => ![11813, -3831, -3328, 1131, -4145, -11316, -12209]
  | .A, .C, .B => ![12353, -4561, -2132, -326, -4090, 3500, -16532]
  | .A, .C, .X => ![12353, 4561, 2132, 326, 4090, -3500, 16532]
  | .A, .E, _ => ![7855, 0, 0, 0, 0, 0, 0]
  | .A, .X, _ => ![8853, 0, 0, 0, 0, 0, 0]
  | .B, .B, .C => ![16913, 5057, 1880, 57, 4954, 7298, 7298]
  | .B, .B, .D => ![16913, -5057, -1880, -57, -4954, -7298, -7298]
  | .B, .C, .A => ![390, 3873, -2499, -194, 302, -3349, 4279]
  | .B, .C, .B => ![390, -3873, 2499, 194, -302, 3349, -4279]
  | .B, .D, .B => ![8095, 1764, 586, 1717, -4859, 16905, 1411]
  | .B, .D, .E => ![8095, -1764, -586, -1717, 4859, -16905, -1411]
  | .B, .E, .A => ![3754, 2090, 3279, -1876, 2967, 5055, 2588]
  | .B, .E, .D => ![3754, -2090, -3279, 1876, -2967, -5055, -2588]
  | .D, .D, _ => ![9728, 0, 0, 0, 0, 0, 0]
  | .D, .E, .B => ![11747, 2066, 2458, -4196, 2261, 2090, 1802]
  | .D, .E, .D => ![11747, -2066, -2458, 4196, -2261, -2090, -1802]
  | _, _, _ => 0
def edgeQ (x y o : Lab) (i : Fin 7) : ℚ :=
  match x, y with
  | .B, .A | .C, .A | .E, .A | .X, .A | .C, .B | .D, .B | .E, .B | .X, .C | .E, .D =>
      edge₀Q y x o (![0, 1, 2, 3, 4, 6, 5] i)
  | _, _ => edge₀Q x y o i


/-- the printed table, in millionths -/
def thetaZ : Fin 5 → Fin 4 → Fin 4 → ℤ :=
  ![![![128388, 403015, 646838, 971048], ![-44166, -144677, -241480, -437916], ![-44166, -144677, -241480, -437916], ![0, -7909, -60608, 89786]],
    ![![202002, 466023, 704313, 1032710], ![-229419, -309750, -399015, -585601], ![-10377, -147123, -270012, -495740], ![0, -5349, -34680, 103376]],
    ![![322413, 572443, 801139, 1141874], ![-214522, -328818, -440211, -660184], ![-214522, -328818, -440211, -660184], ![0, -3271, -12555, 109750]],
    ![![163406, 430409, 670250, 991988], ![-132807, -222063, -315577, -505381], ![-25562, -144009, -253398, -461379], ![0, -6435, -46233, 97539]],
    ![![198425, 457802, 693662, 1012929], ![-114203, -221395, -327495, -528844], ![-114203, -221395, -327495, -528844], ![0, -4961, -31858, 105292]]]
def theta (I : Fin 5) (i j : Fin 4) : ℚ := thetaZ I i j / 1000000

/-- the data of an ordered face, for the ordinary penalty -/
def dat (x y z : Lab) : Dat ℚ where
  c := cTQ x y z / 10000
  w := ![vertQ x 0 / 10000 - max 0 (vertQ x 0 / 10000 - 4 / 5 * (vertQ y 0 / 10000 + vertQ z 0 / 10000)),
    vertQ y 0 / 10000, vertQ z 0 / 10000]
  s := ![vertQ x 1 / 10000, vertQ y 1 / 10000, vertQ z 1 / 10000]
  g := vertQ x 2 / 10000
  m := vertQ x 3 / 10000
  P := ![priceQ x y z / 10000, priceQ y z x / 10000, priceQ z x y / 10000]
  A := edgeQ y z x 0 / 10000
  D := ![edgeQ y z x 1 / 10000, edgeQ z x y 1 / 10000, edgeQ x y z 1 / 10000]
  E := edgeQ y z x 2 / 10000
  H := edgeQ y z x 3 / 10000
  L := edgeQ y z x 4 / 10000
  N23 := edgeQ z x y 5 / 10000
  N21 := edgeQ z x y 6 / 10000
  N31 := edgeQ x y z 5 / 10000
  N32 := edgeQ x y z 6 / 10000
  eta := max 0 (vertQ x 0 / 10000 - 4 / 5 * (vertQ y 0 / 10000 + vertQ z 0 / 10000))
  EA := 3 / 200 * (vertQ x 0 / 10000 + vertQ x 1 / 10000)
  EB := 21 / 500 * max (vertQ x 0 / 10000 + 57 / 50 * (vertQ x 1 / 10000)
    - (vertQ y 0 / 10000 + vertQ z 0 / 10000) / 2) 0
  M := ![3 / 50 * (vertQ x 0 / 10000) + 1 / 50 * (vertQ y 1 / 10000),
    3 / 50 * (vertQ x 0 / 10000) + 39 / 2500 * (vertQ x 1 / 10000),
    3 / 50 * (vertQ x 0 / 10000) + 3 / 50 * (vertQ x 1 / 10000 + vertQ z 1 / 10000)]
  e1 := min (-(13 / 100) * (edgeQ z x y 5 / 10000)) 0
  e2 := min (111 / 250 * (edgeQ y z x 4 / 10000)) (3 / 5 * (edgeQ y z x 4 / 10000))
  Gl := 128388220475 / 1000000000000
  Gu := 128388220476 / 1000000000000
/-- the same at `t = K` with the penalty `-(g₁ - m₁u₁) δ₁` -/
def datK (x y z : Lab) : Dat ℚ :=
  { dat x y z with
    w := ![vertQ x 0 / 10000 - vertQ x 2 / 10000
        - max 0 (vertQ x 0 / 10000 - 4 / 5 * (vertQ y 0 / 10000 + vertQ z 0 / 10000)),
      vertQ y 0 / 10000, vertQ z 0 / 10000]
    s := ![vertQ x 1 / 10000 + vertQ x 3 / 10000, vertQ y 1 / 10000, vertQ z 1 / 10000]
    g := 0
    m := 0
    EA := 3 / 200 * (vertQ x 0 / 10000 - vertQ x 2 / 10000 + (vertQ x 1 / 10000 + vertQ x 3 / 10000))
    EB := 21 / 500 * max (vertQ x 0 / 10000 - vertQ x 2 / 10000
      + 57 / 50 * (vertQ x 1 / 10000 + vertQ x 3 / 10000)
      - (vertQ y 0 / 10000 + vertQ z 0 / 10000) / 2) 0
    M := ![3 / 50 * (vertQ x 0 / 10000 - vertQ x 2 / 10000) + 1 / 50 * (vertQ y 1 / 10000),
      3 / 50 * (vertQ x 0 / 10000 - vertQ x 2 / 10000) + 39 / 2500 * (vertQ x 1 / 10000 + vertQ x 3 / 10000),
      3 / 50 * (vertQ x 0 / 10000 - vertQ x 2 / 10000)
        + 3 / 50 * (vertQ x 1 / 10000 + vertQ x 3 / 10000 + vertQ z 1 / 10000)] }

/-- the conditions of Chapter 20, and signs -/
theorem all_cond : ∀ x y z : Lab, IsFace x y z →
    (dat x y z).w 0 + 13 / 50 * (dat x y z).s 0 ≤ 4 / 5 * ((dat x y z).w 1 + (dat x y z).w 2) ∧
    (dat x y z).w 2 + 13 / 50 * (dat x y z).s 2 ≤
      19 / 20 * (dat x y z).w 0 + (dat x y z).w 1 + (dat x y z).A / 2 ∧
    (∀ i, 0 ≤ (dat x y z).w i) ∧ (∀ i, 0 ≤ (dat x y z).s i) ∧ 0 ≤ (dat x y z).A ∧
    (∀ i, 0 ≤ (datK x y z).w i) ∧ (∀ i, 0 ≤ (datK x y z).s i) ∧
    13 / 50 * (dat x y z).m ≤ (dat x y z).g ∧ 0 ≤ (dat x y z).m := by
  decide +kernel

end KeplerHand.Ch9.LongCheck
