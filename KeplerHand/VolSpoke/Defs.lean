module

public import KeplerHand.Contracts.VolSpoke

/-! Internal statements of part VolSpoke. Order of lengths: `x p q a b z`. Only `p` moves. -/

@[expose] public section

namespace KeplerHand
namespace VolSpoke
open Vol (mm tetG tetW dih)

/-- `m = k₂/0.52` is `Vol.mm`. `α = k₁ - 2.52 m`, `φ₁`, `φ₂` -/
noncomputable def al : ℝ := k₁ - 2.52 * mm
noncomputable def ph₁ : ℝ := mm * (1 + Real.pi / (3 * Real.sqrt 3))
noncomputable def ph₂ : ℝ := mm * (1 / 2 + 2 * Real.pi / (3 * Real.sqrt 3))

/-- all that the algebraic part needs to know of the constants -/
structure Cst (α f₁ f₂ : ℝ) : Prop where
  a0 : 0.97499 < α
  a1 : α < 0.974991
  f0 : 0.199703 < f₁
  f1 : f₁ < 0.199704
  g0 : 0.212721 < f₂
  g1 : f₂ < 0.212722

def Constants : Prop := Cst al ph₁ ph₂ ∧ 0.124456 < mm ∧ mm < 0.124457

noncomputable def Uu (p y j : ℝ) : ℝ := (p ^ 2 + y ^ 2 - j ^ 2) / (2 * p ^ 2)
noncomputable def rr (p y j : ℝ) : ℝ := y ^ 2 - p ^ 2 * Uu p y j ^ 2
noncomputable def hh (x p q a b z : ℝ) : ℝ :=
  (q ^ 2 + a ^ 2 - b ^ 2 - p ^ 2) / 2 + p ^ 2 * Uu p x q * Uu p z a
/-- `E = b² (J₀ - p²/2)` -/
noncomputable def EE (x p q a b z : ℝ) : ℝ :=
  b ^ 2 * (x ^ 2 + q ^ 2 - p ^ 2) / 2 - (b ^ 2 + x ^ 2 - a ^ 2) * (b ^ 2 + q ^ 2 - z ^ 2) / 4

/-- `Φ` of formula (force). `g` belongs to the face `ABC = (p,x,q)`, `g'` to `ABD = (p,z,a)`;
the paper has `g = 10/13`, `g' = 13/10`. They are free here so that `Φ` has the symmetries
`(x,z) ↔ (q,a)` and `(x,q,g) ↔ (a,z,g')`, `(x,q,g) ↔ (z,a,g')` with `b` fixed.
`U = Uu p x q`, `V = Uu p z a`, `r = rr p x q`, `t = rr p z a`. -/
noncomputable def Phi (α f₁ f₂ g g' : ℝ) (x p q a b z dx dq da dz : ℝ) : ℝ :=
  EE x p q a b z / 6 - α * b * (1 - b / p)
    + (α * (1 - x / p) - dx) * x * (Uu p z a - (1 - Uu p x q) * (hh x p q a b z / rr p x q))
    + (α * (1 - q / p) - dq) * q * (1 - Uu p z a - Uu p x q * (hh x p q a b z / rr p x q))
    + (α * (1 - z / p) - dz) * z * (Uu p x q - (1 - Uu p z a) * (hh x p q a b z / rr p z a))
    + (α * (1 - a / p) - da) * a * (1 - Uu p x q - Uu p z a * (hh x p q a b z / rr p z a))
    + f₁ * hh x p q a b z - f₂ / 2 * (g * rr p x q + g' * rr p z a)

/-- piece CHORD: `p Φ` lies above its chord on `[2, p₁]` -/
def Chord : Prop := ∀ α f₁ f₂ : ℝ, Cst α f₁ f₂ → ∀ p₁ x p q a b z dx dq da dz : ℝ,
  2.4 < p₁ → p₁ < 2.47 → 2 ≤ p → p ≤ p₁ →
  2 ≤ x → 2 ≤ q → 2 ≤ a → 2 ≤ b → 2 ≤ z →
  x ^ 2 ≤ 8 → q ^ 2 ≤ 8 → a ^ 2 ≤ 8 → b ^ 2 ≤ 8 → z ^ 2 ≤ 8 →
  0 ≤ dx → 0 ≤ dq → 0 ≤ da → 0 ≤ dz → dx ≤ 0.0664 → dq ≤ 0.0664 → da ≤ 0.0664 → dz ≤ 0.0664 →
  (p₁ - p) * (2 * Phi α f₁ f₂ (10/13) (13/10) x 2 q a b z dx dq da dz)
    + (p - 2) * (p₁ * Phi α f₁ f₂ (10/13) (13/10) x p₁ q a b z dx dq da dz)
    ≤ (p₁ - 2) * (p * Phi α f₁ f₂ (10/13) (13/10) x p q a b z dx dq da dz)

/-- piece SLOPE: reduction of the two ends to `b = 2` -/
def SlopeGeneral : Prop := ∀ α f₁ f₂ : ℝ, Cst α f₁ f₂ → ∀ x q a b z dx da dz : ℝ,
  2.463 ≤ x → x ^ 2 ≤ 8 → 2 ≤ q → q ≤ 2.464 → 2 ≤ a → a ≤ 2.726 → 2 ≤ b → b ≤ 2.726 →
  2 ≤ z → z ^ 2 ≤ 8 → 0 ≤ dx → dx ≤ 0.0664 → 0 ≤ da → da ≤ 0.026 → 0 ≤ dz → dz ≤ 0.0385 →
  Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 da dz + 0.09 * (b ^ 2 - 4)
      ≤ Phi α f₁ f₂ (10/13) (13/10) x 2 q a b z dx 0 da dz ∧
  Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a 2 z dx 0 da dz - 0.051 * (b ^ 2 - 4)
      ≤ Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a b z dx 0 da dz
def SlopeShort : Prop := ∀ α f₁ f₂ : ℝ, Cst α f₁ f₂ → ∀ x q a b z : ℝ,
  2 ≤ x → x ≤ 2.464 → 2 ≤ q → q ≤ 2.464 → 2 ≤ a → a ≤ 2.464 → 2 ≤ b → b ≤ 2.464 →
  2 ≤ z → z ≤ 2.464 →
  Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z 0 0 0 0 + 0.082 * (b ^ 2 - 4)
      ≤ Phi α f₁ f₂ (10/13) (13/10) x 2 q a b z 0 0 0 0 ∧
  Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a 2 z 0 0 0 0 - 0.034 * (b ^ 2 - 4)
      ≤ Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a b z 0 0 0 0

/-- piece ENDS: the two ends at `b = 2` in the three ranges -/
def EndsGeneral : Prop := ∀ α f₁ f₂ : ℝ, Cst α f₁ f₂ → ∀ x q a z dx da dz : ℝ,
  2.463 ≤ x → x ^ 2 ≤ 8 → 2 ≤ q → q ≤ 2.464 → 2 ≤ a → a ≤ 2.726 → 2 ≤ z → z ^ 2 ≤ 8 →
  0 ≤ dx → dx ≤ 0.0664 → (2.651 < x → dx ≤ 0.0385) →
  0 ≤ da → da ≤ 0.124457 * max (a - 2.52) 0 → 0 ≤ dz → dz ≤ 0.124457 * max (z - 2.52) 0 →
  0 < Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 da dz ∧
  0 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 da dz
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a 2 z dx 0 da dz
def EndsLast : Prop := ∀ α f₁ f₂ : ℝ, Cst α f₁ f₂ → ∀ x q dx dq : ℝ,
  2.463 ≤ x → x ≤ 2.651 → 2.463 ≤ q → q ≤ 2.726 → 0 ≤ dx → dx ≤ 0.0664 → 0 ≤ dq → dq ≤ 0.026 →
  0 < Phi α f₁ f₂ (10/13) (13/10) x 2 q 2 2 2 dx dq 0 0 ∧
  0 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) x 2 q 2 2 2 dx dq 0 0
      + 2.422 * Phi α f₁ f₂ (10/13) (13/10) x 2.422 q 2 2 2 dx dq 0 0
def EndsShort : Prop := ∀ α f₁ f₂ : ℝ, Cst α f₁ f₂ → ∀ x q a z : ℝ,
  2 ≤ x → x ≤ 2.464 → 2 ≤ q → q ≤ 2.464 → 2 ≤ a → a ≤ 2.464 → 2 ≤ z → z ≤ 2.464 →
  0.15 < Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z 0 0 0 0 ∧
  4.464 * (-0.10 + 0.136 * (x ^ 2 - 4) / (2.464 ^ 2 - 4)) <
    2 * Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z 0 0 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a 2 z 0 0 0 0

/-- the function that decreases when the spoke `p` is shortened -/
noncomputable def FF (ηx ηb x p q a b z : ℝ) : ℝ :=
  tetG x p q a b z + ηx * dih x p q a b z + ηb * dih b q z x a p

/-- `W² = 36 V²`, the Gram determinant at the corner `A`, a polynomial in the squared lengths. -/
noncomputable def wSq (x p q a b z : ℝ) : ℝ :=
  let d₁ := (p ^ 2 + x ^ 2 - q ^ 2) / 2
  let d₂ := (p ^ 2 + a ^ 2 - z ^ 2) / 2
  let d₃ := (x ^ 2 + a ^ 2 - b ^ 2) / 2
  p ^ 2 * x ^ 2 * a ^ 2 + 2 * d₁ * d₂ * d₃ - p ^ 2 * d₃ ^ 2 - x ^ 2 * d₂ ^ 2 - a ^ 2 * d₁ ^ 2

/-- lengths in `[2,√8)` -/
def Ok (x q a b z : ℝ) : Prop :=
  (2 ≤ x ∧ x ^ 2 < 8) ∧ (2 ≤ q ∧ q ^ 2 < 8) ∧ (2 ≤ a ∧ a ^ 2 < 8) ∧ (2 ≤ b ∧ b ^ 2 < 8) ∧
    (2 ≤ z ∧ z ^ 2 < 8)

/-- piece GEOM: tetrahedra with squared lengths in `[4,8)` exist -/
def WPos : Prop := ∀ x p q a b z : ℝ, Ok x q a b z → 2 ≤ p → p ^ 2 < 8 → 0 < wSq x p q a b z
/-- piece GEOM: formula (reflect) -/
def Reflect : Prop := ∀ x q a b z p' c s : ℝ, Ok x q a b z → c = 1 + p' / 2 → 0 ≤ s → s ≤ c - 2 →
  p' ^ 2 < 8 → p' ^ 2 + b ^ 2 ≤ x ^ 2 + 8 →
  wSq x (c - s) q a b z ≤ wSq x (c + s) q a b z

/-- piece GEOM -/
def TetWEq : Prop := ∀ x p q a b z : ℝ, 0 < x → tetW x p q a b z = Real.sqrt (wSq x p q a b z)

/-- piece FORCE -/
def Force : Prop := Cst al ph₁ ph₂ → 0 < mm → ∀ ηx ηb x p q a b z : ℝ, Ok x q a b z →
  2 ≤ p → p < 2.52 → 0 ≤ ηx → 0 ≤ ηb →
  ∃ F' : ℝ, HasDerivAt (fun p => FF ηx ηb x p q a b z) F' p ∧
    p * Phi al ph₁ ph₂ (10/13) (13/10) x p q a b z
        (mm * max (x - 2.52) 0 + ηx) (mm * max (q - 2.52) 0)
        (mm * max (a - 2.52) 0) (mm * max (z - 2.52) 0)
      ≤ tetW x p q a b z * F'

end VolSpoke
end KeplerHand
