module

public import KeplerHand.Contracts.Square
public import KeplerHand.Strip.Expr

/-! Chapter 16: the rational entries of the data table that the strip uses, and the quadratic
test for the 33 orders, with the printed table. -/

@[expose] public section

namespace KeplerHand.Strip
open Ch9 StripBern

/-- `vert` in `ℚ` -/
def vQ : Lab → Fin 4 → ℚ
  | .A => ![11009, 0, 0, 0]
  | .B => ![11956, 802, 3103, 9456]
  | .C => ![5145, 6678, 0, 0]
  | .D => ![15342, 842, 3461, 9030]
  | .E => ![14708, 0, 4038, 10153]
  | .X => ![1840, 6387, 0, 0]
/-- the first five entries of `edge₀` in `ℚ` -/
def e0 : Lab → Lab → Lab → Fin 5 → ℚ
  | .A, .B, .C => ![11813, 3831, 3328, -1131, 4145]
  | .A, .B, .E => ![11813, -3831, -3328, 1131, -4145]
  | .A, .C, .B => ![12353, -4561, -2132, -326, -4090]
  | .A, .C, .X => ![12353, 4561, 2132, 326, 4090]
  | .A, .E, _ => ![7855, 0, 0, 0, 0]
  | .A, .X, _ => ![8853, 0, 0, 0, 0]
  | .B, .B, .C => ![16913, 5057, 1880, 57, 4954]
  | .B, .B, .D => ![16913, -5057, -1880, -57, -4954]
  | .B, .C, .A => ![390, 3873, -2499, -194, 302]
  | .B, .C, .B => ![390, -3873, 2499, 194, -302]
  | .B, .D, .B => ![8095, 1764, 586, 1717, -4859]
  | .B, .D, .E => ![8095, -1764, -586, -1717, 4859]
  | .B, .E, .A => ![3754, 2090, 3279, -1876, 2967]
  | .B, .E, .D => ![3754, -2090, -3279, 1876, -2967]
  | .D, .D, _ => ![9728, 0, 0, 0, 0]
  | .D, .E, .B => ![11747, 2066, 2458, -4196, 2261]
  | .D, .E, .D => ![11747, -2066, -2458, 4196, -2261]
  | _, _, _ => ![0, 0, 0, 0, 0]
/-- `edge` in `ℚ` -/
def eQ (x y o : Lab) (i : Fin 5) : ℚ :=
  match x, y with
  | .B, .A | .C, .A | .E, .A | .X, .A | .C, .B | .D, .B | .E, .B | .X, .C | .E, .D => e0 y x o i
  | _, _ => e0 x y o i

theorem vert_eq (x : Lab) (i : Fin 4) : vert x i = (vQ x i : ℝ) := by
  cases x <;> fin_cases i <;> simp [vert, vQ]
theorem edge₀_eq (x y o : Lab) : edge₀ x y o 0 = (e0 x y o 0 : ℝ) ∧ edge₀ x y o 1 = (e0 x y o 1 : ℝ) ∧
    edge₀ x y o 2 = (e0 x y o 2 : ℝ) ∧ edge₀ x y o 3 = (e0 x y o 3 : ℝ) ∧
    edge₀ x y o 4 = (e0 x y o 4 : ℝ) := by
  cases x <;> cases y <;> cases o <;> simp [edge₀, e0]
theorem edge_eq (x y o : Lab) : edge x y o 0 = (eQ x y o 0 : ℝ) ∧ edge x y o 1 = (eQ x y o 1 : ℝ) ∧
    edge x y o 2 = (eQ x y o 2 : ℝ) ∧ edge x y o 3 = (eQ x y o 3 : ℝ) ∧
    edge x y o 4 = (eQ x y o 4 : ℝ) := by
  have h1 := edge₀_eq x y o
  have h2 := edge₀_eq y x o
  cases x <;> cases y <;> first | exact h1 | exact h2

/-- the entries of one order that matter in the strip `x ≥ k ≥ y` -/
structure SD where
  w₁ : ℚ
  w₂ : ℚ
  w₃ : ℚ
  s₁ : ℚ
  s₂ : ℚ
  g₁ : ℚ
  g₂ : ℚ
  m₁ : ℚ
  m₂ : ℚ
  A : ℚ
  D₁ : ℚ
  E₁ : ℚ
  H₁ : ℚ
  L₁ : ℚ
  D₂ : ℚ
  L₂ : ℚ

def sd (a b c : Lab) : SD where
  w₁ := vQ a 0 / 10000
  w₂ := vQ b 0 / 10000
  w₃ := vQ c 0 / 10000
  s₁ := vQ a 1 / 10000
  s₂ := vQ b 1 / 10000
  g₁ := vQ a 2 / 10000
  g₂ := vQ b 2 / 10000
  m₁ := vQ a 3 / 10000
  m₂ := vQ b 3 / 10000
  A := eQ b c a 0 / 10000
  D₁ := eQ b c a 1 / 10000
  E₁ := eQ b c a 2 / 10000
  H₁ := eQ b c a 3 / 10000
  L₁ := eQ b c a 4 / 10000
  D₂ := eQ c a b 1 / 10000
  L₂ := eQ c a b 4 / 10000

/-- the face entries are these rationals -/
structure Matches (F : Face) (d : SD) : Prop where
  w₁ : F.w 0 = d.w₁
  w₂ : F.w 1 = d.w₂
  w₃ : F.w 2 = d.w₃
  s₁ : F.s 0 = d.s₁
  s₂ : F.s 1 = d.s₂
  g₁ : F.g 0 = d.g₁
  g₂ : F.g 1 = d.g₂
  m₁ : F.m 0 = d.m₁
  m₂ : F.m 1 = d.m₂
  A : F.A 0 = d.A
  D₁ : F.D 0 = d.D₁
  E₁ : F.E 0 = d.E₁
  H₁ : F.H 0 = d.H₁
  L₁ : F.L 0 = d.L₁
  D₂ : F.D 1 = d.D₂
  L₂ : F.L 1 = d.L₂

theorem face_matches (a b c : Lab) : Matches (face a b c) (sd a b c) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := edge_eq b c a
  obtain ⟨-, k1, -, -, k4⟩ := edge_eq c a b
  constructor <;> simp [face, sd, vert_eq, h0, h1, h2, h3, h4, k1, k4]

/-! ### The final quadratic, an expression in `s` (`E.x`) and `u` (`E.z`) -/
open P in
/-- `χ₁ χ₂` are the charges, `Yl` the lower bound for `y`, `B` the edge bound; `lft` is the position
of the lift. -/
def fin' (d : SD) (χ₁ χ₂ : ℚ) (Yl B : E) (lft : Bool) : E :=
  let U := d.w₁ - χ₁ * d.g₁ - d.w₃ / 2
  let V := d.w₂ - χ₂ * d.g₂ - 11/27 * d.w₃
  q U * (if 0 ≤ U then p else q (12/10)) + q V * (if 0 ≤ V then qq else q (12/10))
    + q d.w₃ * (Yl * p + s * qq)
    + u * (if lft then q d.L₂ + q (d.s₁ + χ₁ * d.m₁) * p else q d.L₁ + q (d.s₂ + χ₂ * d.m₂) * qq)
    + q (d.D₁ + d.D₂ + d.E₁) + q (2 * d.H₁) * s - q d.A * s * B

/-- the lower bounds `Y` for `y` in the three rows of the clipping table -/
def Yr (a b c : ℚ) : E := P.q a + P.q b * P.s + P.q c * P.u
def Y11 : E := Yr 0 (1000/408) (137/408)
def Y01 : E := Yr (63/100 * (5/54) - 74/1000) (63/100) 0
def Y00 : E := Yr 0 0 0

/-- rational values; the quadratic does not contain `y` -/
def ev (X Z : ℚ) : E → ℚ
  | .c q => q
  | .x => X
  | .y => 0
  | .z => Z
  | .add a b => ev X Z a + ev X Z b
  | .sub a b => ev X Z a - ev X Z b
  | .mul a b => ev X Z a * ev X Z b
  | .sq a => ev X Z a ^ 2
theorem ev_cast (X Z : ℚ) : ∀ e : E, (ev X Z e : ℝ) = e.val X 0 Z
  | .c q => rfl
  | .x => rfl
  | .y => by simp [ev, E.val]
  | .z => rfl
  | .add a b => by simp [ev, E.val, ev_cast X Z a, ev_cast X Z b]
  | .sub a b => by simp [ev, E.val, ev_cast X Z a, ev_cast X Z b]
  | .mul a b => by simp [ev, E.val, ev_cast X Z a, ev_cast X Z b]
  | .sq a => by simp [ev, E.val, ev_cast X Z a]

/-- left, mixed and right coefficients of a quadratic in `s` on `[s₀,s₁]`: the mixed one is twice the
midpoint value less the mean of the ends -/
def co (e : E) (s₀ s₁ u : ℚ) : Fin 3 → ℚ
  | 0 => ev s₀ u e
  | 1 => 2 * ev ((s₀ + s₁) / 2) u e - (ev s₀ u e + ev s₁ u e) / 2
  | 2 => ev s₁ u e
/-- the three rows, two lift choices and two endpoints in `u` -/
def tests (d : SD) (B : E) : List (E × ℚ) :=
  [true, false].flatMap fun l => [0, 26/100].flatMap fun u =>
    [(fin' d 1 1 Y11 B l, u), (fin' d 0 1 Y01 B l, u), (fin' d 0 0 Y00 B l, u)]
/-- the minimum in one column -/
def col (d : SD) (B : E) (s₀ s₁ : ℚ) (i : Fin 3) : ℚ :=
  ((tests d B).map fun t => co t.1 s₀ s₁ t.2 i).foldr min 10
/-- the five numbers of one order -/
def five (a b c : Lab) : List ℚ :=
  let d := sd a b c
  [col d Bt0 0 (19/100) 0, col d Bt0 0 (19/100) 1, col d Bt0 0 (19/100) 2,
    col d Bt1 (19/100) (615/1000) 1, col d Bt1 (19/100) (615/1000) 2]

/-- the central endpoint is shared -/
theorem central : ∀ a b c : Lab, IsFace a b c →
    col (sd a b c) Bt1 (19/100) (615/1000) 0 = col (sd a b c) Bt0 0 (19/100) 2 := by decide +kernel
/-- for 30 of the 33 orders every entry is at least `.0178` -/
theorem ordinary : ∀ a b c : Lab, IsFace a b c → (a, b, c) ≠ (.B, .C, .A) → (a, b, c) ≠ (.D, .B, .B) →
    (a, b, c) ≠ (.E, .B, .A) → ∀ x ∈ five a b c, 178/10000 ≤ x := by decide +kernel
/-- the printed table for the other three, rounded down in units of `10⁻⁴` -/
theorem special :
    (five .B .C .A).map (fun x => ⌊10000 * x⌋) = [159, -114, 208, -539, 2267] ∧
    (five .D .B .B).map (fun x => ⌊10000 * x⌋) = [1959, -158, 320, -420, 3721] ∧
    (five .E .B .A).map (fun x => ⌊10000 * x⌋) = [43, -2, 469, -7, 2657] := by decide +kernel

/-- signs of the entries -/
theorem signs : ∀ a b c : Lab, let d := sd a b c
    0 ≤ d.w₃ ∧ 0 ≤ d.s₁ ∧ 0 ≤ d.s₂ ∧ 0 ≤ d.m₁ ∧ 0 ≤ d.m₂ ∧ 0 ≤ d.A ∧
      26/100 * d.m₁ ≤ d.g₁ ∧ 26/100 * d.m₂ ≤ d.g₂ := by decide +kernel

end KeplerHand.Strip
