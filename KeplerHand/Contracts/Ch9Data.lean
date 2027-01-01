module

public import KeplerHand.Defs

/-! Chapter 9, sections 2 and 3: the rational data and the score `R` of formula (3).
Corners are `Fin 3`; side `i` is opposite corner `i`, with endpoints `i+1, i+2`. -/

@[expose] public section

namespace KeplerHand.Ch9

inductive Lab | A | B | C | D | E | X
  deriving DecidableEq, Fintype

/-- All coefficients of one ordered face. -/
structure Face where
  c : ℝ
  w : Fin 3 → ℝ
  s : Fin 3 → ℝ
  g : Fin 3 → ℝ
  m : Fin 3 → ℝ
  P : Fin 3 → ℝ
  A : Fin 3 → ℝ
  D : Fin 3 → ℝ
  E : Fin 3 → ℝ
  H : Fin 3 → ℝ
  L : Fin 3 → ℝ
  /-- `N₁ i` belongs to the endpoint `i+1` of side `i`, `N₂ i` to `i+2` -/
  N₁ : Fin 3 → ℝ
  N₂ : Fin 3 → ℝ

/-- `(w, s, g, m)`, unit `10⁻⁴` -/
def vert : Lab → Fin 4 → ℝ
  | .A => ![11009, 0, 0, 0]
  | .B => ![11956, 802, 3103, 9456]
  | .C => ![5145, 6678, 0, 0]
  | .D => ![15342, 842, 3461, 9030]
  | .E => ![14708, 0, 4038, 10153]
  | .X => ![1840, 6387, 0, 0]

/-- the constant `c_T`, unit `10⁻⁴` -/
def cT (x y z : Lab) : ℝ := if x = .X ∨ y = .X ∨ z = .X then 56 else 0

/-- the price at the first letter in the face `x y z`, unit `10⁻⁴`, for `y ≤ z` -/
def price₀ : Lab → Lab → Lab → ℝ
  | .A, .C, .X => 6998 | .C, .A, .X => 7647 | .X, .A, .C => 7332
  | .A, .B, .C => 6113 | .B, .A, .C => 7649 | .C, .A, .B => 8442
  | .A, .B, .E => 5894 | .B, .A, .E => 7080 | .E, .A, .B => 6842
  | .B, .B, .C => 5163 | .C, .B, .B => 4975
  | .B, .D, .E => 8176 | .D, .B, .E => 7122 | .E, .B, .D => 7827
  | .B, .B, .D => 8628 | .D, .B, .B => 7437
  | .D, .D, .E => 7532 | .E, .D, .D => 7369
  | _, _, _ => 0
def price (x y z : Lab) : ℝ := max (price₀ x y z) (price₀ x z y)

/-- the edge row `(A, D, E, H, L, N_first, N_second)` for endpoints in alphabetical order,
seen from the face with opposite letter `o`; unit `10⁻⁴` -/
def edge₀ : Lab → Lab → Lab → Fin 7 → ℝ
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
/-- `edge₀` for either order of the endpoints `x, y` -/
def edge (x y o : Lab) (i : Fin 7) : ℝ :=
  match x, y with
  | .B, .A | .C, .A | .E, .A | .X, .A | .C, .B | .D, .B | .E, .B | .X, .C | .E, .D =>
      edge₀ y x o (![0, 1, 2, 3, 4, 6, 5] i)
  | _, _ => edge₀ x y o i

/-- the coefficients of the ordered face `x y z` -/
noncomputable def face (x y z : Lab) : Face where
  c := cT x y z / 10000
  w := fun i => vert (![x, y, z] i) 0 / 10000
  s := fun i => vert (![x, y, z] i) 1 / 10000
  g := fun i => vert (![x, y, z] i) 2 / 10000
  m := fun i => vert (![x, y, z] i) 3 / 10000
  P := fun i => ![price x y z, price y z x, price z x y] i / 10000
  A := fun i => ![edge y z x 0, edge z x y 0, edge x y z 0] i / 10000
  D := fun i => ![edge y z x 1, edge z x y 1, edge x y z 1] i / 10000
  E := fun i => ![edge y z x 2, edge z x y 2, edge x y z 2] i / 10000
  H := fun i => ![edge y z x 3, edge z x y 3, edge x y z 3] i / 10000
  L := fun i => ![edge y z x 4, edge z x y 4, edge x y z 4] i / 10000
  N₁ := fun i => ![edge y z x 5, edge z x y 5, edge x y z 5] i / 10000
  N₂ := fun i => ![edge y z x 6, edge z x y 6, edge x y z 6] i / 10000

/-- the seven unordered faces, as multisets of letters -/
def IsFace (x y z : Lab) : Prop := ({x, y, z} : Multiset Lab) ∈
  ({{.A, .C, .X}, {.A, .B, .C}, {.A, .B, .E}, {.B, .B, .C}, {.B, .D, .E}, {.B, .B, .D},
    {.D, .D, .E}} : Finset (Multiset Lab))
instance (x y z) : Decidable (IsFace x y z) := by unfold IsFace; infer_instance

noncomputable def pos (x : ℝ) : ℝ := max x 0

/-- `δᵢ` from the three dots -/
noncomputable def del (t : Fin 3 → ℝ) (i : Fin 3) : ℝ := ang (t i) (t (i + 1)) (t (i + 2)) - Astar
/-- the edge term `-(y²) rᵢ / M`, coefficient one -/
noncomputable def edgeT (t : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  -(pos (0.5 - t i - 5 / 54) ^ 2 * (1 + t i - t (i + 1) - t (i + 2)) /
    Real.sqrt (2 * ((1 - t 0) * (1 - t 1) * (1 - t 2))))
/-- the transfer `Jᵢ` -/
noncomputable def trans (F : Face) (t u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  F.D i * (0.5 - t i) + F.E i * pos (0.5 - t i - 5 / 54) + F.H i * pos (0.5 - t i - 5 / 54) ^ 2
    + F.L i * (u (i + 1) + u (i + 2)) * pos (0.5 - t i)
    - (F.N₁ i * u (i + 1) + F.N₂ i * u (i + 2)) * pos (t i - 0.5)

/-- Formula (3) with the penalty at corner `i` equal to `(gᵢ - mᵢuᵢ) γ i`. -/
noncomputable def scoreWith (F : Face) (γ t u : Fin 3 → ℝ) : ℝ :=
  F.c + ∑ i, ((F.w i + F.s i * u i) * del t i - (F.g i - F.m i * u i) * γ i + F.P i * u i
    + F.A i * edgeT t i + trans F t u i)
/-- The score `R` of formula (3), with `γᵢ = min G [δᵢ]₊`. -/
noncomputable def score (F : Face) (t u : Fin 3 → ℝ) : ℝ :=
  scoreWith F (fun i => min Ggap (pos (del t i))) t u

end KeplerHand.Ch9
