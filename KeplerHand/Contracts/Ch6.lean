module

public import KeplerHand.Contracts.Ch2Loc
public import KeplerHand.Contracts.Ch4B

/-! Contracts of part Ch6 (Belt13.tex): the second transfer inequality (B1) and the
exclusion of the two hexagons (F9). -/

@[expose] public section

namespace KeplerHand.Ch6
open Ch2 (Lab ct Cedge)
open Ch2.Lab

/-- The weights `W = w + s u`. `H`: a corner of the marked face, `F`: the isolated vertex. -/
noncomputable def W : Lab → ℝ → ℝ
  | L, u => 1 + 0.46 * u
  | H, u => 1.46 + 0.26 * u
  | F, _ => 1.46

/-- The prices, in units of `1/1000`: corner label first. Symmetric in the last two. -/
def priceN : Lab → Lab → Lab → ℕ
  | L, L, L => 480
  | L, F, L => 763
  | L, L, F => 763
  | F, L, L => 536
  | L, H, L => 763
  | L, L, H => 763
  | H, L, L => 716
  | L, H, H => 1176
  | H, H, L => 798
  | H, L, H => 798
  | H, H, H => 875
  | _, _, _ => 0

/-- The edge coefficient: `[K - 2.66 (1+t)^{1/4}]₊` on `HH` as in Chapter 3, and the
coefficients `LL`, `FL` of Chapter 2 on the other edges. -/
noncomputable def C : Lab → Lab → ℝ → ℝ → ℝ → ℝ
  | H, H, b, c, t => max (2.92 + 0.26 * (b + c) - 2.66 * (1 + t) ^ (1 / 4 : ℝ)) 0
  | H, L, b, c, t => Cedge F L b c t
  | L, H, b, c, t => Cedge L F b c t
  | j, k, b, c, t => Cedge j k b c t

/-- Sign of the transfer in a face: first label opposite the edge of the last two. -/
def sg : Lab → Lab → Lab → ℤ
  | L, H, H => 1
  | H, H, H => -1
  | _, _, _ => 0

/-- One corner of (B1); arguments as in `Ch2.term`. -/
noncomputable def term (i j k : Lab) (a b c t X Y : ℝ) : ℝ :=
  W i a * (ang t X Y - Astar) + (priceN i j k : ℝ) / 1000 * a - C j k b c t * sgnAng t X Y
    + (sg i j k : ℝ) * (0.325 * (ct b c - t))

/-- The left side of (B1): labels, lifts, and `tᵢ` opposite corner `i`. -/
noncomputable def R (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) : ℝ :=
  term l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ + term l₂ l₃ l₁ u₂ u₃ u₁ t₂ t₃ t₁ +
    term l₃ l₁ l₂ u₃ u₁ u₂ t₃ t₁ t₂

/-- The rows of the price table: `F` only next to two `L`. -/
def Allowed (l₁ l₂ l₃ : Lab) : Prop := (l₁, l₂, l₃) ∈
  ([(L, L, L), (F, L, L), (L, F, L), (L, L, F), (H, L, L), (L, H, L), (L, L, H),
    (L, H, H), (H, L, H), (H, H, L), (H, H, H)] : List (Lab × Lab × Lab))
instance (a b c : Lab) : Decidable (Allowed a b c) := by unfold Allowed; infer_instance

/-- lifts for `U ≤ .26` -/
def Lifts (a b c : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c ≤ 0.26

/-- **(B1)** -/
def BeltLocal : Prop := ∀ (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ),
  Allowed l₁ l₂ l₃ → Lifts u₁ u₂ u₃ → -1 < t₁ → -1 < t₂ → -1 < t₃ →
  t₁ ≤ ct u₂ u₃ → t₂ ≤ ct u₃ u₁ → t₃ ≤ ct u₁ u₂ → HeightGe 0.63 t₁ t₂ t₃ →
  0 ≤ R l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃

/-- **Chapter 6.** Neither hexagon of (F9) occurs with `U ≤ .26`. -/
def BeltImpossible : Prop := ∀ (p : Fin 13 → V3) (T : SphereTri 13),
  IsLocal p → IsHullTri p T → U p ≤ 0.26 → ¬ (T.IsoTo hex2Faces ∨ T.IsoTo hex3Faces)

end KeplerHand.Ch6
