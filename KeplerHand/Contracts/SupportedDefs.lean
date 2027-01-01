module

public import KeplerHand.Defs

/-! Chapter 3 ("Transfers across supported edges"): definitions shared by the two halves,
and the pieces of (S1). A face has labels `l₁ l₂ l₃`, lifts `u₁ u₂ u₃` and dots `t₁ t₂ t₃`,
where `tᵢ` is opposite corner `i`. The transfer constant `τ` and the prices are parameters:
Chapter 3 uses `τ = .295`, `pr3`; Chapter 6 uses `τ = .325`, `H ↦ .875` on `HHH`. -/

@[expose] public section

namespace KeplerHand
namespace Supported

inductive Lab | L | H
  deriving DecidableEq

/-- Weights `W`. -/
noncomputable def Wt : Lab → ℝ → ℝ
  | .L, u => 1 + 0.72 * u
  | .H, u => 1.46 + 0.26 * u
/-- Prices of Chapter 3. -/
noncomputable def pr3 : Lab → ℝ
  | .L => 0.943
  | .H => 0.798
/-- `λ` on an `LL` edge, with the weights of the fourteen-point proof. -/
noncomputable def lamLL (b c : ℝ) : ℝ := 0.907 * (2 + 0.46 * (b + c)) - 0.17 * ((b + c) / 2)
/-- `λ` on an `HL` edge; `b` is the lift of `H`, `c` that of `L`. -/
noncomputable def lamHL (b c : ℝ) : ℝ :=
  (2.218 + 0.14 * b + 0.36 * c) / (1 + (b + c) / 2) ^ (1 / 3 : ℝ)
/-- `C` on an `HL` edge; `b` is the lift of `H`, `c` that of `L`. -/
noncomputable def CHL (b c t : ℝ) : ℝ :=
  max (2.46 + 0.46 * c - lamHL b c * (1 + t) ^ (1 / 3 : ℝ)) 0
/-- The edge coefficient: labels, lifts of the endpoints, dot. -/
noncomputable def Cf : Lab → Lab → ℝ → ℝ → ℝ → ℝ
  | .L, .L, b, c, t => max (2 + 0.46 * (b + c) - lamLL b c * (1 + t) ^ (1 / 3 : ℝ)) 0
  | .H, .L, b, c, t => CHL b c t
  | .L, .H, b, c, t => CHL c b t
  | .H, .H, b, c, t => max (2.92 + 0.26 * (b + c) - 2.66 * (1 + t) ^ (1 / 4 : ℝ)) 0
/-- The signed transfer. First argument: the label opposite the edge. -/
noncomputable def Tf (τ : ℝ) : Lab → Lab → Lab → ℝ → ℝ → ℝ → ℝ
  | .L, .H, .H, b, c, t => τ * (contact (1 + b) (1 + c) - t)
  | .H, .H, .H, b, c, t => -(τ * (contact (1 + b) (1 + c) - t))
  | _, _, _, _, _, _ => 0

/-- The left side of (S1). -/
noncomputable def score (τ : ℝ) (p : Lab → ℝ) (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) : ℝ :=
  (Wt l₁ u₁ * (ang t₁ t₂ t₃ - Astar) + p l₁ * u₁ - Cf l₂ l₃ u₂ u₃ t₁ * sgnAng t₁ t₂ t₃
      + Tf τ l₁ l₂ l₃ u₂ u₃ t₁)
  + (Wt l₂ u₂ * (ang t₂ t₃ t₁ - Astar) + p l₂ * u₂ - Cf l₃ l₁ u₃ u₁ t₂ * sgnAng t₂ t₃ t₁
      + Tf τ l₂ l₃ l₁ u₃ u₁ t₂)
  + (Wt l₃ u₃ * (ang t₃ t₁ t₂ - Astar) + p l₃ * u₃ - Cf l₁ l₂ u₁ u₂ t₃ * sgnAng t₃ t₁ t₂
      + Tf τ l₃ l₁ l₂ u₁ u₂ t₃)

/-- The lifts of a face when `U ≤ .26`. -/
structure Lifts (u₁ u₂ u₃ : ℝ) : Prop where
  h₁ : 0 ≤ u₁
  h₂ : 0 ≤ u₂
  h₃ : 0 ≤ u₃
  sum : u₁ + u₂ + u₃ ≤ 0.26
/-- An admissible face at thirteen points. (`tᵢ ≤ .63` follows.) -/
structure Adm (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) : Prop extends Lifts u₁ u₂ u₃ where
  lo₁ : -1 < t₁
  lo₂ : -1 < t₂
  lo₃ : -1 < t₃
  le₁ : t₁ ≤ contact (1 + u₂) (1 + u₃)
  le₂ : t₂ ≤ contact (1 + u₃) (1 + u₁)
  le₃ : t₃ ≤ contact (1 + u₁) (1 + u₂)
  height : HeightGe 0.63 t₁ t₂ t₃

/-- (S1). Owner: Ch3B (assembly). -/
def S1 : Prop := ∀ l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃, Adm u₁ u₂ u₃ t₁ t₂ t₃ →
  0 ≤ score 0.295 pr3 l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃

/-- `LLL` and `LLH`. Owner: Ch3A. -/
def EasyCases : Prop := ∀ u₁ u₂ u₃ t₁ t₂ t₃, Adm u₁ u₂ u₃ t₁ t₂ t₃ →
  0 ≤ score 0.295 pr3 .L .L .L u₁ u₂ u₃ t₁ t₂ t₃ ∧
  0 ≤ score 0.295 pr3 .H .L .L u₁ u₂ u₃ t₁ t₂ t₃
/-- Three contacts for `LHH`, `HHH`. No height hypothesis. Owner: Ch3A. -/
def ThreeContacts : Prop := ∀ u₁ u₂ u₃, Lifts u₁ u₂ u₃ →
  0 ≤ score 0.295 pr3 .L .H .H u₁ u₂ u₃ (contact (1 + u₂) (1 + u₃))
        (contact (1 + u₃) (1 + u₁)) (contact (1 + u₁) (1 + u₂)) ∧
  0 ≤ score 0.295 pr3 .H .H .H u₁ u₂ u₃ (contact (1 + u₂) (1 + u₃))
        (contact (1 + u₃) (1 + u₁)) (contact (1 + u₁) (1 + u₂))

/-- The score is nonnegative when side 1 is free and the other two are contacts. -/
def FreeSideOK (τ : ℝ) (p : Lab → ℝ) (l₁ l₂ l₃ : Lab) : Prop := ∀ u₁ u₂ u₃ t,
  Adm u₁ u₂ u₃ t (contact (1 + u₃) (1 + u₁)) (contact (1 + u₁) (1 + u₂)) →
  0 ≤ score τ p l₁ l₂ l₃ u₁ u₂ u₃ t (contact (1 + u₃) (1 + u₁)) (contact (1 + u₁) (1 + u₂))
/-- Two contacts suffice. Owner: Ch3A. -/
def TwoContactsSuffice : Prop :=
  (∀ p : Lab → ℝ, FreeSideOK 0.295 p .L .H .H → FreeSideOK 0.295 p .H .H .L →
    FreeSideOK 0.295 p .H .L .H → ∀ u₁ u₂ u₃ t₁ t₂ t₃, Adm u₁ u₂ u₃ t₁ t₂ t₃ →
      0 ≤ score 0.295 p .L .H .H u₁ u₂ u₃ t₁ t₂ t₃) ∧
  (∀ (τ : ℝ) (p : Lab → ℝ), 0.295 ≤ τ → τ ≤ 0.325 → FreeSideOK τ p .H .H .H →
    ∀ u₁ u₂ u₃ t₁ t₂ t₃, Adm u₁ u₂ u₃ t₁ t₂ t₃ →
      0 ≤ score τ p .H .H .H u₁ u₂ u₃ t₁ t₂ t₃)

/-- The free-side estimates of Chapter 3. Owner: Ch3B. -/
def FreeSides : Prop :=
  FreeSideOK 0.295 pr3 .L .H .H ∧ FreeSideOK 0.295 pr3 .H .H .H ∧
  FreeSideOK 0.295 pr3 .H .H .L ∧ FreeSideOK 0.295 pr3 .H .L .H
/-- The `HHH` row of (B1) in Chapter 6 with one side free. Owner: Ch3B. -/
def FreeSideHHH6 : Prop := FreeSideOK 0.325 (fun _ => 0.875) .H .H .H

/-! ### One free side: quantities for (S2)-(S6)
`a` is the lift opposite the free side, `b c` the lifts on it, `t` its dot. -/
noncomputable def Xc (a c : ℝ) : ℝ := contact (1 + c) (1 + a)
noncomputable def Yc (a b : ℝ) : ℝ := contact (1 + a) (1 + b)
noncomputable def vv (a b c : ℝ) : ℝ := Xc a c + Yc a b - 1
/-- `F(t) = √D(t)`. -/
noncomputable def FF (a b c t : ℝ) : ℝ := Real.sqrt (gramD t (Xc a c) (Yc a b))
/-- `L = Z(t) - Z(v)` -/
noncomputable def LL (a b c t : ℝ) : ℝ :=
  ang t (Xc a c) (Yc a b) - ang (vv a b c) (Xc a c) (Yc a b)
/-- `J` of (S3). -/
noncomputable def JJ (a b c t : ℝ) : ℝ :=
  (1 + t) ^ (1 / 4 : ℝ) * sgnAng t (Xc a c) (Yc a b)
    + (1 + vv a b c) ^ (1 / 4 : ℝ) * LL a b c t

/-- (S5), with the bounds on `F` at `v`. Owner: Ch3B. -/
def MotionAbove : Prop := ∀ a b c t, Lifts a b c → vv a b c ≤ t →
  2.66 * (1 + t) ^ (1 / 4 : ℝ) ≤ 2.92 + 0.26 * (b + c) →
  0 ≤ JJ a b c t ∧ 0 ≤ t - vv a b c + FF a b c (vv a b c) * LL a b c t ∧
  t - vv a b c + FF a b c (vv a b c) * LL a b c t ≤ 1 / 48 ∧
  -0.74 ≤ LL a b c t ∧ LL a b c t ≤ 0
/-- (S6). Owner: Ch3B. -/
def MotionBelow : Prop := ∀ a b c t, Adm a b c t (Xc a c) (Yc a b) → t ≤ vv a b c →
  2.66 * |JJ a b c t| ≤ 0.0086 ∧
  0 ≤ t - vv a b c + FF a b c (vv a b c) * LL a b c t ∧
  0.295 * (t - vv a b c + FF a b c (vv a b c) * LL a b c t) ≤ 0.0098 * (1 + vv a b c) ∧
  0 ≤ LL a b c t ∧ LL a b c t ≤ 0.60 - 1.08 * ((b + c) / 2)
/-- Bounds at the right position. Owner: Ch3B. -/
def RightPosition : Prop := ∀ a b c, Lifts a b c →
  0.707 - 0.61 * vv a b c ≤ FF a b c (vv a b c) ∧ FF a b c (vv a b c) ≤ 0.7072 ∧
  Real.pi - Astar - ang (vv a b c) (Xc a c) (Yc a b) ≤
    Real.sqrt 2 / 3 * vv a b c - 0.169 * vv a b c ^ 2
      + 0.16 * ((b - c) / (2 - b - c)) ^ 2

end Supported
end KeplerHand
