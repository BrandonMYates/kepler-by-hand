module

public import KeplerHand.Contracts.VolDefs

/-! Chapter 23, section 7 (part VolLong): definitions in the squared lengths.

A point `s : Fin 6 → ℝ` lists the squared lengths in the order `x p q a b z` of `VolDefs.lean`
(`x = AC, p = AB, q = BC, a = AD, b = CD, z = BD`). For an edge `X` with the two faces `X P Q`, `X A B`
and the opposite edge `Z`, the paper's last paragraph has
`R_k = P - (X+P-Q)²/(4X)`, `R_l = A - (X+A-B)²/(4X)`, `H = (P+A-Z)/2 - (X+P-Q)(X+A-B)/(4X)`,
`θ = arccos (H/√(R_k R_l))`, `W² = X (R_k R_l - H²)`, and `D = √X θ / W`. -/

@[expose] public section

open Real
namespace KeplerHand.Vol.Long

noncomputable def fR (X P Q : ℝ) : ℝ := P - (X + P - Q) ^ 2 / (4 * X)
noncomputable def fH (X P Q A B Z : ℝ) : ℝ := (P + A - Z) / 2 - (X + P - Q) * (X + A - B) / (4 * X)
/-- the dihedral angle at `X` -/
noncomputable def ang6 (X P Q A B Z : ℝ) : ℝ :=
  arccos (fH X P Q A B Z / √(fR X P Q * fR X A B))
/-- `R_k R_l - H²`, the squared area of the projection along `X`, times four -/
noncomputable def fM (X P Q A B Z : ℝ) : ℝ := fR X P Q * fR X A B - fH X P Q A B Z ^ 2
/-- `D_e = y θ_e / W` -/
noncomputable def fD (X P Q A B Z : ℝ) : ℝ := ang6 X P Q A B Z / √(fM X P Q A B Z)
/-- `W²` as a polynomial in the squared lengths -/
noncomputable def W2 (X P Q A B Z : ℝ) : ℝ :=
  X * P * A + ((X + P - Q) * (P + A - Z) * (X + A - B)
    - X * (P + A - Z) ^ 2 - P * (X + A - B) ^ 2 - A * (X + P - Q) ^ 2) / 4

/-- The same data at the six edges. Edge number `i` of `s`, its two faces and its opposite edge. -/
def rot (i : Fin 6) (s : Fin 6 → ℝ) : Fin 6 → ℝ :=
  match i with
  | 0 => ![s 0, s 1, s 2, s 3, s 4, s 5]
  | 1 => ![s 1, s 0, s 2, s 3, s 5, s 4]
  | 2 => ![s 2, s 0, s 1, s 4, s 5, s 3]
  | 3 => ![s 3, s 0, s 4, s 1, s 5, s 2]
  | 4 => ![s 4, s 0, s 3, s 2, s 5, s 1]
  | 5 => ![s 5, s 1, s 3, s 2, s 4, s 0]
/-- `θ_i`, `D_i`, `W` at `s` -/
noncomputable def th (i : Fin 6) (s : Fin 6 → ℝ) : ℝ :=
  ang6 (rot i s 0) (rot i s 1) (rot i s 2) (rot i s 3) (rot i s 4) (rot i s 5)
noncomputable def De (i : Fin 6) (s : Fin 6 → ℝ) : ℝ :=
  fD (rot i s 0) (rot i s 1) (rot i s 2) (rot i s 3) (rot i s 4) (rot i s 5)
noncomputable def Ws (s : Fin 6 → ℝ) : ℝ := √(W2 (s 0) (s 1) (s 2) (s 3) (s 4) (s 5))
/-- `(∑ θ_e - 2π)/W`, half the sum of the four solid angles divided by `W` -/
noncomputable def solid (s : Fin 6 → ℝ) : ℝ := (∑ i, th i s - 2 * π) / Ws s
/-- the score -/
noncomputable def Gs (s : Fin 6 → ℝ) : ℝ :=
  Ws s / 6 + 2 * π * k₁ - ∑ i, cc (√(s i)) * th i s

/-- The box in which everything is convex. All regions of section 7 lie in it. -/
def Box : Set (Fin 6 → ℝ) := {s | ∀ i, 4 ≤ s i ∧ s i ≤ 7.6}

/-! ### Directional derivative of `D_e` -/

/-- Derivative of `fR` in direction `(dX,dP,dQ)`. -/
noncomputable def dfR (X P Q dX dP dQ : ℝ) : ℝ :=
  dP - (X + P - Q) * (dX + dP - dQ) / (2 * X) + (X + P - Q) ^ 2 * dX / (4 * X ^ 2)
noncomputable def dfH (X P Q A B dX dP dQ dA dB dZ : ℝ) : ℝ :=
  (dP + dA - dZ) / 2 - ((dX + dP - dQ) * (X + A - B) + (X + P - Q) * (dX + dA - dB)) / (4 * X)
    + (X + P - Q) * (X + A - B) * dX / (4 * X ^ 2)
/-- Derivative of `D = arccos (H/√(RT)) / √(RT-H²)` from those of `R, T, H`. -/
noncomputable def dfD (R T H θ dR dT dH : ℝ) : ℝ :=
  -(dH - H * (dR / R + dT / T) / 2) / (R * T - H ^ 2)
    - θ * (dR * T + R * dT - 2 * H * dH) / (2 * (R * T - H ^ 2) * √(R * T - H ^ 2))
/-- Derivative of `De i` at `s` in direction `v`. -/
noncomputable def dDe (i : Fin 6) (s v : Fin 6 → ℝ) : ℝ :=
  let X := rot i s 0; let P := rot i s 1; let Q := rot i s 2
  let A := rot i s 3; let B := rot i s 4; let Z := rot i s 5
  let dX := rot i v 0; let dP := rot i v 1; let dQ := rot i v 2
  let dA := rot i v 3; let dB := rot i v 4; let dZ := rot i v 5
  dfD (fR X P Q) (fR X A B) (fH X P Q A B Z) (ang6 X P Q A B Z)
    (dfR X P Q dX dP dQ) (dfR X A B dX dA dB) (dfH X P Q A B dX dP dQ dA dB dZ)

/-! ### The lower bounds -/

/-- Affine bound for the summand of a short edge: `0.26 (D(β)(1 - 2(s-4)/(P²-4)) + ∇D(β)·(s-β))`. -/
noncomputable def shortBd (i : Fin 6) (β s : Fin 6 → ℝ) : ℝ :=
  0.26 * (De i β * (1 - 2 * (s i - 4) / (2.52 ^ 2 - 4)) + dDe i β (s - β))

/-- base points -/
noncomputable def βA2 : Fin 6 → ℝ := ![2.52 ^ 2, 4, 2.52 ^ 2, 4, 4, 4]
noncomputable def βStar : Fin 6 → ℝ := ![2.463 ^ 2, 2.463 ^ 2, 4, 2.463 ^ 2, 4, 4]
noncomputable def βPath : Fin 6 → ℝ := ![4, 2.463 ^ 2, 2.463 ^ 2, 4, 2.463 ^ 2, 4]

/-- Right side of (perW) with the bounds inserted, `A₂` (long edges `x`, `q`, numbers 0 and 2). -/
noncomputable def lowA2 (g : ℝ) (s : Fin 6 → ℝ) : ℝ :=
  1 / 6 - k₁ * solid s - g / Ws s
    + mm * (shortBd 1 βA2 s + shortBd 3 βA2 s + shortBd 4 βA2 s + shortBd 5 βA2 s
      + 0.145 * max (2.52 ^ 2 - s 0) 0 / (2 * 2.52) + 0.145 * max (2.52 ^ 2 - s 2) 0 / (2 * 2.52))
/-- Tangent plane of `θ_0/W = D_0/√s₀` at `β`. -/
noncomputable def tanTh (β s : Fin 6 → ℝ) : ℝ :=
  De 0 β / √(β 0) + dDe 0 β (s - β) / √(β 0) - De 0 β * (s 0 - β 0) / (2 * β 0 * √(β 0))
/-- `A₃`, corner 0 = `A`: long edges `x p a` (0, 1, 3). -/
noncomputable def lowStar (s : Fin 6 → ℝ) : ℝ :=
  1 / 6 - k₁ * solid s - 0.0534 / Ws s
    + mm * (shortBd 2 βStar s + shortBd 4 βStar s + shortBd 5 βStar s
      + 0.12 * (2.52 ^ 2 - s 0) / (2 * 2.52) + 0.12 * (2.52 ^ 2 - s 1) / (2 * 2.52)
      + 0.12 * (2.52 ^ 2 - s 3) / (2 * 2.52))
/-- `A₃`, path `A B C D`: long edges `p q b` (1, 2, 4). -/
noncomputable def lowPath (s : Fin 6 → ℝ) : ℝ :=
  1 / 6 - k₁ * solid s - 0.0534 / Ws s
    + mm * (shortBd 0 βPath s + shortBd 3 βPath s + shortBd 5 βPath s
      + 0.12 * (2.52 ^ 2 - s 1) / (2 * 2.52) + 0.12 * (2.52 ^ 2 - s 2) / (2 * 2.52)
      + 0.12 * (2.52 ^ 2 - s 4) / (2 * 2.52))

/-- masses `(2,1,1,1)` at `A B C D`: products in the order `x p q a b z` -/
def massStar : Fin 6 → ℝ := ![2, 2, 1, 2, 1, 1]
/-- masses `(2,3,3,2)` -/
def massPath : Fin 6 → ℝ := ![6, 6, 9, 4, 6, 6]
/-- the budget `2 (∑ m)² - ∑ m_k m_l β_kl` -/
noncomputable def budStar : ℝ := 2 * 5 ^ 2 - ∑ i, massStar i * βStar i
noncomputable def budPath : ℝ := 2 * 10 ^ 2 - ∑ i, massPath i * βPath i
noncomputable def cornerStar (j : Fin 6) : Fin 6 → ℝ :=
  βStar + Pi.single j (budStar / massStar j)
noncomputable def cornerPath (j : Fin 6) : Fin 6 → ℝ :=
  βPath + Pi.single j (budPath / massPath j)
/-- the point of the `A₂` region with long squared edges `u`, `v` -/
def ptA2 (u v : ℝ) : Fin 6 → ℝ := ![u, 4, v, 4, 4, 4]

/-- The table of section 7. `n` is `-,0,+` for `ℓ₋, P, ℓ_max`. -/
def CornersA2 : Prop := ∀ y ∈ ({2.463, 2.52, 2.726} : Set ℝ), ∀ y' ∈ ({2.463, 2.52, 2.726} : Set ℝ),
  0.000002 < lowA2 0.0138 (ptA2 (y ^ 2) (y' ^ 2)) ∧
  0.000002 < lowA2 0.07458 (ptA2 (y ^ 2) (y' ^ 2)) + 0.05 * tanTh βA2 (ptA2 (y ^ 2) (y' ^ 2)) ∧
  (¬ (y = 2.52 ∧ y' = 2.52) → 0.000027 < lowA2 0.0138 (ptA2 (y ^ 2) (y' ^ 2)) ∧
    0.000027 < lowA2 0.07458 (ptA2 (y ^ 2) (y' ^ 2)) + 0.05 * tanTh βA2 (ptA2 (y ^ 2) (y' ^ 2)))
def CornersStar : Prop := 0.003260 < lowStar βStar ∧ ∀ j, 0.003260 < lowStar (cornerStar j)
def CornersPath : Prop := 0.000023 < lowPath βPath ∧ ∀ j, 0.000023 < lowPath (cornerPath j)

end KeplerHand.Vol.Long
