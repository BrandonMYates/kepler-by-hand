module

public import KeplerHand.Contracts.SupportedDefs
public import KeplerHand.Contracts.Ch5

/-! Contracts of Chapter 8 (Hexagon.tex), for the parts Ch8A, Ch8B, Ch8C, Ch8D.

A face has labels `l₁ l₂ l₃`, lifts `u₁ u₂ u₃` and dots `t₁ t₂ t₃`, `tᵢ` opposite corner `i`.
`Supported.Adm` is the admissible face (height `≥ .63`, dots at most contact, lifts of sum `≤ .26`).

| Prop | place in the paper | part |
|---|---|---|
| `RingsImpossible` | Section 1, the three rings | Ch8A |
| `R2` | (R2), all rows | Ch8A (assembly) |
| `FaceHMX`, `HHMTwoContacts`, `HHMMin` | Section 2 | Ch8A |
| `HHMMoveHH` | Section 3 | Ch8B |
| `HHMBothActive` | Section 4 | Ch8C |
| `HHMBottom` | Sections 5 and 6 | Ch8D | -/

@[expose] public section

namespace KeplerHand.Hex
open Supported (Lifts Adm)

inductive Lab | H | M | X
  deriving DecidableEq, Fintype
open Lab

noncomputable def wt : Lab → ℝ | H => 1.46 | M => 0.98 | X => 0.59
noncomputable def sl : Lab → ℝ | H => 0.26 | M => 0.72 | X => 0.95
/-- `W = w + s u` -/
noncomputable def W (l : Lab) (u : ℝ) : ℝ := wt l + sl l * u

/-- The prices: corner label first, then the other two labels of the face. Zero for faces that do
not occur. -/
noncomputable def pr : Lab → Lab → Lab → ℝ
  | H, H, H => 0.875
  | H, H, M => 0.875
  | H, M, H => 0.875
  | M, H, H => 1
  | H, M, X => 0.89
  | H, X, M => 0.89
  | M, H, X => 0.965
  | M, X, H => 0.965
  | X, H, M => 0.94
  | X, M, H => 0.94
  | _, _, _ => 0

/-- (R1), column `λ`: labels and lifts of the endpoints. -/
noncomputable def lam : Lab → Lab → ℝ → ℝ → ℝ
  | H, H, _, _ => 2.66
  | H, M, b, c => 2.25 + 0.25 * b + 0.45 * c
  | M, H, b, c => 2.25 + 0.25 * c + 0.45 * b
  | j, k, b, c => (W j b + W k c) / 1.28 ^ (1 / 3 : ℝ)
/-- (R1), column `m`. -/
noncomputable def ex : Lab → Lab → ℝ
  | H, H => 1 / 4
  | _, _ => 1 / 3
/-- `C = [K - λ (1+t)^m]₊` -/
noncomputable def C (j k : Lab) (b c t : ℝ) : ℝ :=
  max (W j b + W k c - lam j k b c * (1 + t) ^ ex j k) 0

/-- (R1), column `ε`: the label opposite the edge first. -/
noncomputable def eps : Lab → Lab → Lab → ℝ
  | H, H, H => -0.325
  | M, H, H => 0.325
  | H, H, M => -0.589
  | H, M, H => -0.589
  | X, H, M => 0.589
  | X, M, H => 0.589
  | _, _, _ => 0

/-- One corner of (R2): label `i`, the others `j k`, lifts `a`, `b c`; `t` is the dot opposite `i`,
`x y` those opposite `j`, `k`. -/
noncomputable def term (i j k : Lab) (a b c t x y : ℝ) : ℝ :=
  W i a * (ang t x y - Astar) + pr i j k * a - C j k b c t * sgnAng t x y
    + eps i j k * (contact (1 + b) (1 + c) - t)

/-- The left side of (R2). -/
noncomputable def score (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) : ℝ :=
  term l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ + term l₂ l₃ l₁ u₂ u₃ u₁ t₂ t₃ t₁ +
    term l₃ l₁ l₂ u₃ u₁ u₂ t₃ t₁ t₂

/-- One row of (R2). -/
def Face (l₁ l₂ l₃ : Lab) : Prop := ∀ u₁ u₂ u₃ t₁ t₂ t₃, Adm u₁ u₂ u₃ t₁ t₂ t₃ →
  0 ≤ score l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃

/-- **(R2)**. The other orders follow by symmetry (`score_rot`, `score_swap`). -/
def R2 : Prop := Face H H H ∧ Face M H H ∧ Face X H M

/-- **Section 1.** None of the three rings occurs with `U ≤ .26`. -/
def RingsImpossible : Prop := ∀ (p : Fin 13 → V3) (T : SphereTri 13),
  IsLocal p → IsHullTri p T → U p ≤ 0.26 →
    ¬ (T.IsoTo ringFanFaces ∨ T.IsoTo ringEars1Faces ∨ T.IsoTo ringEars2Faces)

/-! ### Section 2 -/
/-- the row `HMX` -/
def FaceHMX : Prop := Face X H M

/-- `HHM` with two sides in contact. The labels are `M H H`, so `t₁` is the `HH` dot. -/
def HHMTwoContacts : Prop := ∀ u₁ u₂ u₃ t₁ t₂ t₃, Adm u₁ u₂ u₃ t₁ t₂ t₃ →
  (t₂ = contact (1 + u₃) (1 + u₁) ∧ t₃ = contact (1 + u₁) (1 + u₂) ∨
    t₁ = contact (1 + u₂) (1 + u₃) ∧ t₃ = contact (1 + u₁) (1 + u₂) ∨
    t₁ = contact (1 + u₂) (1 + u₃) ∧ t₂ = contact (1 + u₃) (1 + u₁)) →
  0 ≤ score M H H u₁ u₂ u₃ t₁ t₂ t₃

/-- `(t₁,t₂,t₃)` minimizes the `HHM` score over all admissible dots with the same lifts. The
labels are `M H H`: lift `u₁` at `M`, and `t₁` is the `HH` dot. -/
structure IsMinHHM (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) : Prop where
  adm : Adm u₁ u₂ u₃ t₁ t₂ t₃
  le : ∀ s₁ s₂ s₃, Adm u₁ u₂ u₃ s₁ s₂ s₃ →
    score M H H u₁ u₂ u₃ t₁ t₂ t₃ ≤ score M H H u₁ u₂ u₃ s₁ s₂ s₃
/-- The minimum exists, by compactness. -/
def HHMMin : Prop := ∀ u₁ u₂ u₃ t₁ t₂ t₃, Adm u₁ u₂ u₃ t₁ t₂ t₃ →
  ∃ s₁ s₂ s₃, IsMinHHM u₁ u₂ u₃ s₁ s₂ s₃

/-- `λ(1+t)^{1/3} < K` on an `HM` edge, lift `a` at `M` and `b` at `H`: the active branch. -/
def Active (a b t : ℝ) : Prop := (2.25 + 0.25 * b + 0.45 * a) * (1 + t) ^ (1 / 3 : ℝ) < W H b + W M a

/-! ### Sections 3 to 6 -/
/-- **Section 3.** A minimum has `HH` in contact or both `HM` edges in contact. -/
def HHMMoveHH : Prop := ∀ u₁ u₂ u₃ t₁ t₂ t₃, IsMinHHM u₁ u₂ u₃ t₁ t₂ t₃ →
  t₁ = contact (1 + u₂) (1 + u₃) ∨
    (t₂ = contact (1 + u₃) (1 + u₁) ∧ t₃ = contact (1 + u₁) (1 + u₂))

/-- **Section 4.** If `HH` is in contact and both `HM` edges are free at a minimum, both are active. -/
def HHMBothActive : Prop := ∀ u₁ u₂ u₃ t₁ t₂ t₃, IsMinHHM u₁ u₂ u₃ t₁ t₂ t₃ →
  t₁ = contact (1 + u₂) (1 + u₃) → t₂ < contact (1 + u₃) (1 + u₁) →
  t₃ < contact (1 + u₁) (1 + u₂) → Active u₁ u₃ t₂ ∧ Active u₁ u₂ t₃

/-- **Sections 5 and 6.** The remaining minima have nonnegative score. -/
def HHMBottom : Prop := ∀ u₁ u₂ u₃ t₁ t₂ t₃, IsMinHHM u₁ u₂ u₃ t₁ t₂ t₃ →
  t₁ = contact (1 + u₂) (1 + u₃) → t₂ < contact (1 + u₃) (1 + u₁) →
  t₃ < contact (1 + u₁) (1 + u₂) → Active u₁ u₃ t₂ → Active u₁ u₂ t₃ →
  0 ≤ score M H H u₁ u₂ u₃ t₁ t₂ t₃

/-! ### Pieces inside Section 2 (Ch8A) -/
/-- Two contacts suffice for `HMX`. -/
def HMXPair : Prop := (∀ u₁ u₂ u₃ t₁ t₂ t₃, Adm u₁ u₂ u₃ t₁ t₂ t₃ →
    (t₂ = contact (1 + u₃) (1 + u₁) ∧ t₃ = contact (1 + u₁) (1 + u₂) ∨
      t₁ = contact (1 + u₂) (1 + u₃) ∧ t₃ = contact (1 + u₁) (1 + u₂) ∨
      t₁ = contact (1 + u₂) (1 + u₃) ∧ t₂ = contact (1 + u₃) (1 + u₁)) →
    0 ≤ score X H M u₁ u₂ u₃ t₁ t₂ t₃) → FaceHMX
/-- Three contacts for `HMX`, with the surplus `.46` times the lift at `H`. -/
def HMXThree : Prop := ∀ a b c, Lifts a b c → 0.46 * b ≤ score X H M a b c
  (contact (1 + b) (1 + c)) (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))
/-- One free side, opposite the first label. -/
def FreeSide (i j k : Lab) : Prop := ∀ a b c t,
  Adm a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) →
  0 ≤ score i j k a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))
/-- One free side at or below its switch. -/
def BelowSwitch (i j k : Lab) : Prop := ∀ a b c t,
  Adm a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) →
  lam j k b c * (1 + t) ^ ex j k ≤ W j b + W k c →
  0 ≤ score i j k a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))
/-- "Below the switch on HM, HX": rows `M`, `H`, `X` of the last table of Section 2. -/
def HexBelow : Prop := BelowSwitch M H X ∧ BelowSwitch H H M ∧ BelowSwitch X H M

/-! ### Symmetry -/
theorem ang_swap' (a b c : ℝ) : ang a c b = ang a b c := by
  unfold ang; rw [mul_comm c b, mul_comm (√(1 - c ^ 2))]
theorem sgnAng_swap' (a b c : ℝ) : sgnAng a c b = sgnAng a b c := by
  unfold sgnAng; rw [ang_swap' a b c, ang_swap' b c a, ang_swap' c a b]; ring
theorem score_rot (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) :
    score l₂ l₃ l₁ u₂ u₃ u₁ t₂ t₃ t₁ = score l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ := by
  unfold score; ring
theorem C_swap (j k : Lab) (b c t : ℝ) : C k j c b t = C j k b c t := by
  cases j <;> cases k <;> simp [C, lam, ex, add_comm]
theorem term_swap (i j k : Lab) (a b c t x y : ℝ) :
    term i k j a c b t y x = term i j k a b c t x y := by
  have h1 : pr i k j = pr i j k := by cases i <;> cases j <;> cases k <;> rfl
  have h2 : eps i k j = eps i j k := by cases i <;> cases j <;> cases k <;> rfl
  have h3 : contact (1 + c) (1 + b) = contact (1 + b) (1 + c) := by unfold contact; ring
  rw [term, term, C_swap j k b c t, h1, h2, h3, ang_swap' t x y, sgnAng_swap' t x y]
theorem score_swap (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) :
    score l₁ l₃ l₂ u₁ u₃ u₂ t₁ t₃ t₂ = score l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ := by
  unfold score
  rw [term_swap l₁ l₂ l₃, term_swap l₃ l₁ l₂, term_swap l₂ l₃ l₁]; ring

end KeplerHand.Hex
