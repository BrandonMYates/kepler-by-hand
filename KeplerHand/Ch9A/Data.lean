module

public import KeplerHand.Contracts.Ch9Data
public import KeplerHand.Contracts.Graph

/-! Chapter 9, sections 1 and 3: the tables as integers, so that identities between them can be
decided, and the oriented faces of the split icosahedron with their labels. -/

@[expose] public section

namespace KeplerHand.Ch9

def vertZ : Lab → Fin 4 → ℤ
  | .A => ![11009, 0, 0, 0]
  | .B => ![11956, 802, 3103, 9456]
  | .C => ![5145, 6678, 0, 0]
  | .D => ![15342, 842, 3461, 9030]
  | .E => ![14708, 0, 4038, 10153]
  | .X => ![1840, 6387, 0, 0]
def cTZ (x y z : Lab) : ℤ := if x = .X ∨ y = .X ∨ z = .X then 56 else 0
def price₀Z : Lab → Lab → Lab → ℤ
  | .A, .C, .X => 6998 | .C, .A, .X => 7647 | .X, .A, .C => 7332
  | .A, .B, .C => 6113 | .B, .A, .C => 7649 | .C, .A, .B => 8442
  | .A, .B, .E => 5894 | .B, .A, .E => 7080 | .E, .A, .B => 6842
  | .B, .B, .C => 5163 | .C, .B, .B => 4975
  | .B, .D, .E => 8176 | .D, .B, .E => 7122 | .E, .B, .D => 7827
  | .B, .B, .D => 8628 | .D, .B, .B => 7437
  | .D, .D, .E => 7532 | .E, .D, .D => 7369
  | _, _, _ => 0
def priceZ (x y z : Lab) : ℤ := max (price₀Z x y z) (price₀Z x z y)
def edge₀Z : Lab → Lab → Lab → Fin 7 → ℤ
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
def edgeZ (x y o : Lab) (i : Fin 7) : ℤ :=
  match x, y with
  | .B, .A | .C, .A | .E, .A | .X, .A | .C, .B | .D, .B | .E, .B | .X, .C | .E, .D =>
      edge₀Z y x o (![0, 1, 2, 3, 4, 6, 5] i)
  | _, _ => edge₀Z x y o i

theorem vert_cast (x : Lab) (i : Fin 4) : vert x i = (vertZ x i : ℝ) := by
  cases x <;> fin_cases i <;> norm_num [vert, vertZ]
theorem cT_cast (x y z : Lab) : cT x y z = (cTZ x y z : ℝ) := by
  unfold cT cTZ; split_ifs <;> norm_num
theorem price₀_cast (x y z : Lab) : price₀ x y z = (price₀Z x y z : ℝ) := by
  cases x <;> cases y <;> cases z <;> norm_num [price₀, price₀Z]
theorem price_cast (x y z : Lab) : price x y z = (priceZ x y z : ℝ) := by
  unfold price priceZ; rw [price₀_cast, price₀_cast, Int.cast_max]
theorem edge₀_cast (x y o : Lab) (i : Fin 7) : edge₀ x y o i = (edge₀Z x y o i : ℝ) := by
  cases x <;> cases y <;> cases o <;> first
    | (simp only [edge₀, edge₀Z, Pi.zero_apply, Int.cast_zero]; done)
    | (fin_cases i <;> norm_num [edge₀, edge₀Z])
theorem edge_cast (x y o : Lab) (i : Fin 7) : edge x y o i = (edgeZ x y o i : ℝ) := by
  cases x <;> cases y <;> (simp only [edge, edgeZ]; exact edge₀_cast _ _ _ _)

/-- the labels of the vertices of `splitFaces` -/
def lab : Fin 13 → Lab := ![.A, .A, .X, .C, .C, .B, .B, .B, .B, .D, .D, .E, .E]
/-- the 22 faces, consistently oriented -/
def V : Fin 22 → Fin 3 → Fin 13 := ![
  ![0,2,3], ![5,0,3], ![0,5,11], ![6,0,11], ![6,4,0], ![4,2,0], ![1,3,2], ![1,2,4], ![5,3,7],
  ![11,5,9], ![10,6,11], ![6,8,4], ![3,1,7], ![9,5,7], ![10,11,9], ![8,6,10], ![8,1,4],
  ![7,1,12], ![9,7,12], ![12,10,9], ![10,12,8], ![12,1,8]]
/-- the other face along side `i` -/
def opp (q : Fin 22 × Fin 3) : Fin 22 × Fin 3 := (![
  ![(6,0), (1,0), (5,0)], ![(0,1), (8,2), (2,2)], ![(9,2), (3,0), (1,2)], ![(2,1), (10,0), (4,1)],
  ![(5,1), (3,2), (11,1)], ![(0,2), (4,0), (7,0)], ![(0,0), (7,2), (12,2)],
  ![(5,2), (16,0), (6,1)], ![(12,1), (13,0), (1,1)], ![(13,2), (14,0), (2,0)],
  ![(3,1), (14,2), (15,0)], ![(16,1), (4,2), (15,2)], ![(17,2), (8,0), (6,2)],
  ![(8,1), (18,2), (9,0)], ![(9,1), (19,0), (10,1)], ![(10,2), (20,1), (11,2)],
  ![(7,1), (11,0), (21,0)], ![(21,2), (18,0), (12,0)], ![(17,1), (19,1), (13,1)],
  ![(14,1), (18,1), (20,2)], ![(21,1), (15,1), (19,2)], ![(16,2), (20,0), (17,0)]] :
    Fin 22 → Fin 3 → Fin 22 × Fin 3) q.1 q.2

theorem opp_opp : ∀ q, opp (opp q) = q := by decide +kernel
theorem opp_fst : ∀ q, V (opp q).1 ((opp q).2 + 1) = V q.1 (q.2 + 2) := by decide +kernel
theorem opp_snd : ∀ q, V (opp q).1 ((opp q).2 + 2) = V q.1 (q.2 + 1) := by decide +kernel
theorem opp_ne : ∀ q, V (opp q).1 (opp q).2 ≠ V q.1 q.2 := by decide +kernel
theorem V_ne : ∀ f i, V f i ≠ V f (i + 1) ∧ V f i ≠ V f (i + 2) := by decide +kernel
def fset (f : Fin 22) : Finset (Fin 13) := {V f 0, V f 1, V f 2}
theorem fset_inj : Function.Injective fset := by unfold Function.Injective; decide +kernel
theorem fset_image : Finset.univ.image fset = splitFaces := by decide +kernel
theorem isFace_V : ∀ f, IsFace (lab (V f 0)) (lab (V f 1)) (lab (V f 2)) := by decide +kernel

/-- the edge coefficient `j` of side `q.2` of the face `q.1` -/
def co (j : Fin 7) (q : Fin 22 × Fin 3) : ℤ :=
  edgeZ (lab (V q.1 (q.2 + 1))) (lab (V q.1 (q.2 + 2))) (lab (V q.1 q.2)) j
theorem co_A : ∀ q, co 0 (opp q) = co 0 q ∧ 0 ≤ co 0 q := by decide +kernel
theorem co_D : ∀ q, co 1 (opp q) = - co 1 q := by decide +kernel
theorem co_E : ∀ q, co 2 (opp q) = - co 2 q := by decide +kernel
theorem co_H : ∀ q, co 3 (opp q) = - co 3 q := by decide +kernel
theorem co_L : ∀ q, co 4 (opp q) = - co 4 q := by decide +kernel
theorem co_N : ∀ q, co 5 (opp q) = - co 6 q ∧ co 6 (opp q) = - co 5 q := by decide +kernel

/-- the price at corner `q.2` of the face `q.1` -/
def pr (q : Fin 22 × Fin 3) : ℤ :=
  priceZ (lab (V q.1 q.2)) (lab (V q.1 (q.2 + 1))) (lab (V q.1 (q.2 + 2)))
/-- the corners at a vertex -/
def cor (v : Fin 13) : Finset (Fin 22 × Fin 3) := Finset.univ.filter fun q => V q.1 q.2 = v
/-- degree by letter -/
def dg : Lab → ℕ | .A => 6 | .X => 4 | _ => 5
theorem card_cor : ∀ v, (cor v).card = dg (lab v) := by decide +kernel
/-- sum of the prices at a vertex by letter -/
def prS : Lab → ℤ
  | .A => 38010 | .B => 36696 | .C => 37153 | .D => 36745 | .E => 36707 | .X => 29328
theorem pr_sum : ∀ v, ∑ q ∈ cor v, pr q = prS (lab v) := by decide +kernel
theorem cT_sum : ∑ f, cTZ (lab (V f 0)) (lab (V f 1)) (lab (V f 2)) = 224 := by decide +kernel
end KeplerHand.Ch9
