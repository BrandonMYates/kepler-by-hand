module

public import KeplerHand.Contracts.Ch9Short
public import KeplerHand.Ch9Short.Mass

/-! The rational data of Chapter 9 as integers, and the finite checks (by the kernel). -/

@[expose] public section

namespace KeplerHand.Short
open Ch9

def vertZ : Lab → Fin 4 → ℤ
  | .A => ![11009, 0, 0, 0]
  | .B => ![11956, 802, 3103, 9456]
  | .C => ![5145, 6678, 0, 0]
  | .D => ![15342, 842, 3461, 9030]
  | .E => ![14708, 0, 4038, 10153]
  | .X => ![1840, 6387, 0, 0]
def cZ (x y z : Lab) : ℤ := if x = .X ∨ y = .X ∨ z = .X then 56 else 0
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
/-- only `D, N_first, N_second` -/
def edge₀Z : Lab → Lab → Lab → Fin 3 → ℤ
  | .A, .B, .C => ![3831, 11316, 12209]
  | .A, .B, .E => ![-3831, -11316, -12209]
  | .A, .C, .B => ![-4561, 3500, -16532]
  | .A, .C, .X => ![4561, -3500, 16532]
  | .B, .B, .C => ![5057, 7298, 7298]
  | .B, .B, .D => ![-5057, -7298, -7298]
  | .B, .C, .A => ![3873, -3349, 4279]
  | .B, .C, .B => ![-3873, 3349, -4279]
  | .B, .D, .B => ![1764, 16905, 1411]
  | .B, .D, .E => ![-1764, -16905, -1411]
  | .B, .E, .A => ![2090, 5055, 2588]
  | .B, .E, .D => ![-2090, -5055, -2588]
  | .D, .E, .B => ![2066, 2090, 1802]
  | .D, .E, .D => ![-2066, -2090, -1802]
  | _, _, _ => 0
def edgeZ (x y o : Lab) (i : Fin 3) : ℤ :=
  match x, y with
  | .B, .A | .C, .A | .E, .A | .X, .A | .C, .B | .D, .B | .E, .B | .X, .C | .E, .D =>
      edge₀Z y x o (![0, 2, 1] i)
  | _, _ => edge₀Z x y o i

theorem vert_eq (x : Lab) (i : Fin 4) : vert x i = vertZ x i := by
  cases x <;> fin_cases i <;> simp [vert, vertZ]
theorem cT_eq (x y z : Lab) : cT x y z = cZ x y z := by
  unfold cT cZ; split_ifs <;> simp
theorem price₀_eq (x y z : Lab) : price₀ x y z = price₀Z x y z := by
  cases x <;> cases y <;> cases z <;> simp [price₀, price₀Z]
theorem price_eq (x y z : Lab) : price x y z = priceZ x y z := by
  unfold price priceZ; rw [price₀_eq, price₀_eq]; push_cast; rfl
theorem edge_eq (x y o : Lab) : edge x y o 1 = edgeZ x y o 0 ∧ edge x y o 5 = edgeZ x y o 1 ∧
    edge x y o 6 = edgeZ x y o 2 := by
  cases x <;> cases y <;> cases o <;> simp [edge, edgeZ, edge₀, edge₀Z]

/-- the integer data of the ordered face -/
def dat (x y z : Lab) : Dat where
  c := cZ x y z
  w := fun i => vertZ (![x, y, z] i) 0
  s := fun i => vertZ (![x, y, z] i) 1
  g := fun i => vertZ (![x, y, z] i) 2
  m := fun i => vertZ (![x, y, z] i) 3
  P := ![priceZ x y z, priceZ y z x, priceZ z x y]
  D := ![edgeZ y z x 0, edgeZ z x y 0, edgeZ x y z 0]
  N := ![![0, edgeZ y z x 1, edgeZ y z x 2], ![edgeZ z x y 2, 0, edgeZ z x y 1],
    ![edgeZ x y z 1, edgeZ x y z 2, 0]]

theorem dat_price : ∀ x y z, IsFace x y z → (dat x y z).priceOK = true := by decide +kernel
/-- the two tests (N6), with every weight anywhere in its range; also `gᵢ ≥ .26 mᵢ` -/
theorem dat_near : ∀ x y z, IsFace x y z → ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    let w := (dat x y z).w; let s := (dat x y z).s; let g := (dat x y z).g; let m := (dat x y z).m
    0 < w i - g i ∧ 0 ≤ s i ∧ 0 ≤ m i ∧ 26 * m i ≤ 100 * g i ∧
    100 * w i + 26 * s i ≤ 5000 * (w j - g j) ∧
    527 * (100 * w k + 26 * s k) ≤ 100 * (1000 * (w i - g i) + 908 * (w j - g j)) := by
  decide +kernel

/-- The last two columns of the price table of Section 5, `50 ℓ - W` and `ℓ + .908 b - .527 W`, in units of
`10⁻⁵`: `ℓ ≤ b` are the two least `wᵢ - gᵢ` (at corners `i, j`, the third is at `k`), `W` the largest
`wᵢ + .26 sᵢ`. The printed entries are these numbers rounded down. -/
def priceCols : List ((Lab × Lab × Lab) × (ℤ × ℤ)) :=
  [((.A, .C, .X), (809910, 7099)), ((.A, .B, .C), (2450854, 67728)), ((.A, .B, .E), (4279420, 107902)),
   ((.B, .B, .C), (2450854, 67728)), ((.B, .D, .E), (4270890, 103407)), ((.B, .B, .D), (4270890, 86909)),
   ((.D, .D, .E), (5179390, 132573))]
theorem priceTable : ∀ f ∈ priceCols, ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    let d := dat f.1.1 f.1.2.1 f.1.2.2
    let lo := fun i => d.w i - d.g i
    let W := max (100 * d.w 0 + 26 * d.s 0) (max (100 * d.w 1 + 26 * d.s 1) (100 * d.w 2 + 26 * d.s 2))
    lo i ≤ lo j ∧ lo j ≤ lo k ∧ (50 * 100 * lo i - W) / 10 = f.2.1 ∧
    (100 * (1000 * lo i + 908 * lo j) - 527 * W) / 10000 = f.2.2 := by
  decide +kernel

end KeplerHand.Short
