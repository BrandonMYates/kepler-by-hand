module

public import KeplerHand.Contracts.VolSector

/-! Chapter 23: types 1 to 3, one turn around a bond, and the contracts for the two signs. Built on `VolDefs`.

Lengths are full lengths, as in `VolDefs`. A type 3 cell over a triangle `A B C` is the tetrahedron whose
fourth corner `D` is at distance `√2` from the others. -/

@[expose] public section

namespace KeplerHand
namespace Vol
open Real

noncomputable section

/-- The solid angle at the corner `A`, where `x`, `p`, `a` meet. -/
def solidA (x p q a b z : ℝ) : ℝ := dih x p q a b z + dih p x q a z b + dih a p z x b q - π

/-- Bases of type 3 cells: sides at least 2, circumradius below `√2`. -/
def TriOK (x p q : ℝ) : Prop := 2 ≤ x ∧ Corner x p q

/-! ### Scores of types 1, 2, 3 -/

/-- Volume of the type 3 cell over the triangle `x = AC, p = AB, q = BC`. -/
def pyrVol (x p q : ℝ) : ℝ := tetW x p q √2 √2 √2 / 6
/-- Its angle at the bond `x`. By symmetry the angles at `p`, `q` are `pyrDih p x q`, `pyrDih q x p`. -/
def pyrDih (x p q : ℝ) : ℝ := dih x p q √2 √2 √2
/-- Its solid angle at the base corner `A` between `x` and `p`. The one at `B` (between `p`, `q`) is
`pyrSolid p q x`, the one at `C` is `pyrSolid x q p`. -/
def pyrSolid (x p q : ℝ) : ℝ := solidA x p q √2 √2 √2
/-- Type 3; `k₁ - cc i = k₂ L(i/2)`. -/
def pyrScore (x p q : ℝ) : ℝ :=
  pyrVol x p q - k₁ / 2 * (pyrSolid x p q + pyrSolid p q x + pyrSolid x q p)
    + (k₁ - cc x) * pyrDih x p q + (k₁ - cc p) * pyrDih p x q + (k₁ - cc q) * pyrDih q x p

/-- Type 2, per unit of angle around a bond of full length `x`. -/
def arcRate (x : ℝ) : ℝ :=
  (x / 2) * (2 - (x / 2) ^ 2) / 3 - k₁ * (1 - x / 2 / √2) + (k₁ - cc x)
/-- Type 1, per unit of solid angle. -/
def sphRate : ℝ := 2 * √2 / 3 - k₁ / 2

open Classical in
/-- the number of critical sides -/
def triCount (x p q : ℝ) : ℕ := ([x, p, q].filter (Crit ·)).length
/-- The charge of a type 3 cell at its critical bond `x`. -/
def pyrCharge (x p q : ℝ) : ℝ := pyrScore x p q / triCount x p q

/-! ### One turn around a bond -/

/-- One turn around a bond `vw` of length `x`. The third sites whose sides bound the common Voronoi face are
`u 0, …, u (n-1)` in cyclic order; `finRotate n i` is the next one. Step `i` goes from `u i` to the next site
and is a full sector (one type 4 cell) or a gap (type 3 cell at `u i`, an arc, type 3 cell at the next site).
`n = 0` is a complete circle and `n = 1` is one gap of angle `2π`. -/
structure Turn (x : ℝ) where
  n : ℕ
  /-- distance from `v` to `u i` -/
  a : Fin n → ℝ
  /-- distance from `w` to `u i` -/
  b : Fin n → ℝ
  /-- distance from `u i` to the next site (zero if `n = 1`) -/
  z : Fin n → ℝ
  θ : Fin n → ℝ
  full : Fin n → Bool
  /-- angle of the arc in step `i`, for a gap -/
  arc : Fin n → ℝ
  tri : ∀ i, TriOK x (a i) (b i)
  z_ge : 2 ≤ n → ∀ i, 2 ≤ z i
  pos : ∀ i, 0 < θ i
  sum : n ≠ 0 → ∑ i, θ i = 2 * π
  /-- the angle at the axis, for every step, also when it exceeds `π` -/
  cos_eq : ∀ i, cos (θ i) =
    perp x (a i) (b i) (a (finRotate n i)) (b (finRotate n i)) (z i) /
      √(rad2 x (a i) (b i) * rad2 x (a (finRotate n i)) (b (finRotate n i)))
  tet : ∀ i, full i = true → TetLen x (a i) (b i) (a (finRotate n i)) (b (finRotate n i)) (z i) ∧
    θ i = dih x (a i) (b i) (a (finRotate n i)) (b (finRotate n i)) (z i)
  arc_nonneg : ∀ i, full i = false → 0 ≤ arc i
  gap : ∀ i, full i = false → θ i = pyrDih x (a i) (b i) + arc i +
    pyrDih x (a (finRotate n i)) (b (finRotate n i))

/-- The charge of step `i`. -/
def Turn.charge {x : ℝ} (T : Turn x) (i : Fin T.n) : ℝ :=
  let j := finRotate T.n i
  if T.full i then Vol.charge x (T.a i) (T.b i) (T.a j) (T.b j) (T.z i)
  else pyrCharge x (T.a i) (T.b i) + arcRate x * T.arc i + pyrCharge x (T.a j) (T.b j)
/-- The left side of (ring). -/
def Turn.total {x : ℝ} (T : Turn x) : ℝ :=
  if T.n = 0 then arcRate x * (2 * π) else ∑ i, T.charge i

/-! ### Contracts -/

/-- Lemma gap for types 1, 2, 3. (VolGap.) -/
structure GapBounds : Prop where
  sph : 0 < sphRate
  arc_nonneg : ∀ x, 2 ≤ x → x ≤ 2 * √2 → 0 ≤ arcRate x
  arc_crit : ∀ x, Crit x → 0.00815 ≤ arcRate x
  pyr_nonneg : ∀ x p q, TriOK x p q → triCount x p q = 0 → 0 ≤ pyrScore x p q
  pyr_crit : ∀ x p q, TriOK x p q → Crit x → 0.00815 * pyrDih x p q ≤ pyrCharge x p q
/-- Theorem signs (b), formula (ring). (VolTurn.) -/
def TurnSign : Prop := ∀ (x : ℝ) (T : Turn x), Crit x → 0 ≤ T.total

/-- Schläfli's formula along any differentiable motion of a nondegenerate tetrahedron. (VolSigns.) -/
def Schlafli : Prop := ∀ (x p q a b z : ℝ → ℝ) (x' p' q' a' b' z' t : ℝ),
  HasDerivAt x x' t → HasDerivAt p p' t → HasDerivAt q q' t →
  HasDerivAt a a' t → HasDerivAt b b' t → HasDerivAt z z' t →
  0 < x t → 0 < p t → 0 < q t → 0 < a t → 0 < b t → 0 < z t →
  0 < rad2 (x t) (p t) (q t) → 0 < rad2 (x t) (a t) (b t) →
  0 < rad2 (x t) (p t) (q t) * rad2 (x t) (a t) (b t) - perp (x t) (p t) (q t) (a t) (b t) (z t) ^ 2 →
  ∃ X P Q A B Z : ℝ,
    HasDerivAt (fun s => dih (x s) (p s) (q s) (a s) (b s) (z s)) X t ∧
    HasDerivAt (fun s => dih (p s) (x s) (q s) (a s) (z s) (b s)) P t ∧
    HasDerivAt (fun s => dih (q s) (x s) (p s) (b s) (z s) (a s)) Q t ∧
    HasDerivAt (fun s => dih (a s) (p s) (z s) (x s) (b s) (q s)) A t ∧
    HasDerivAt (fun s => dih (b s) (q s) (z s) (x s) (a s) (p s)) B t ∧
    HasDerivAt (fun s => dih (z s) (p s) (a s) (q s) (b s) (x s)) Z t ∧
    x t * X + p t * P + q t * Q + a t * A + b t * B + z t * Z = 0

end
end Vol
end KeplerHand
