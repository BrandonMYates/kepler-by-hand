module

public import KeplerHand.Statements
public import KeplerHand.Contracts.Trig
public import KeplerHand.Contracts.Square
public import KeplerHand.Contracts.Ch9Short
public import KeplerHand.Contracts.ThreeRowsFaces

/-! Contracts of Chapter 9, sections 1 to 5 (part Ch9A), on top of `Ch9Data` (tables and score).

How (3) splits, once the lifts are reduced (sides are short when the dot is at least `.5`):
* no short side: lifts zero (`LiftMono`), then `ShortFaces` (`ThreeRowsFaces.lean`), the motion to a dot equal to `.5`;
* one short side: `LiftOne`, then `TwoGapsNonneg` (`Square.lean`, part Ch11);
* two short sides: `NearScore`/`LongScore` with the triples of `LiftTwo` and `FarRange`;
* three short sides: `ShortScore` (`Ch9Short.lean`). -/

@[expose] public section

namespace KeplerHand.Ch9
open KeplerHand.Long

/-- Lifts of a face: nonnegative with sum at most `.26`, and the contact restrictions (2). -/
structure Lifts (t u : Fin 3 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ u i
  sum : u 0 + u 1 + u 2 ≤ 0.26
  contact : ∀ i, t i ≤ contact (1 + u (i + 1)) (1 + u (i + 2))

/-- Inequality (3) for one ordered face. -/
def FaceBound (x y z : Lab) : Prop := ∀ t u : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) →
  HeightGe 0.63 (t 0) (t 1) (t 2) → Lifts t u → 0 ≤ score (face x y z) t u
/-- Inequality (3). Section 4 (part Ch9A) derives `ExcessTwoImpossible` from it. -/
def Score3 : Prop := ∀ x y z, IsFace x y z → FaceBound x y z
/-- Sections 1 and 4: the graph and the summation. -/
def Summation : Prop := Score3 → ExcessTwoImpossible

/-- The score does not depend on the numbering of the corners. -/
def ScorePerm : Prop := ∀ (x y z : Lab) (t u : Fin 3 → ℝ),
  score (face y z x) ![t 1, t 2, t 0] ![u 1, u 2, u 0] = score (face x y z) t u ∧
  score (face y x z) ![t 1, t 0, t 2] ![u 1, u 0, u 2] = score (face x y z) t u

/-! ### Section 5: lift reductions

They hold for any fixed `γᵢ ≥ 0` in `scoreWith`, so also for the strengthened penalties of
section 8 wherever these are nonnegative. -/

/-- What the price comparison needs of the dots. `HeightGe 0.63` and `tᵢ ≤ .63` imply it. -/
structure Priced (t : Fin 3 → ℝ) : Prop where
  dots : TriDots (t 0) (t 1) (t 2)
  det : 1.316 * ((1 - t 0) * (1 - t 1) * (1 - t 2)) ≤ gramD (t 0) (t 1) (t 2)
  lo : ∀ i, -0.2062 ≤ t i
  hi : ∀ i, t i ≤ 0.63

/-- The lift coefficients are nonnegative. -/
def LiftMono : Prop := ∀ (x y z : Lab) (γ t u v : Fin 3 → ℝ), IsFace x y z → Priced t →
  (∀ i, 0 ≤ γ i) → (∀ i, u i ≤ v i) →
  scoreWith (face x y z) γ t u ≤ scoreWith (face x y z) γ t v
/-- One short side, side 3 with `t₃ ≥ .5`: put the full lift `2t₃ - 1` at either end. -/
def LiftOne : Prop := ∀ (x y z : Lab) (γ t u : Fin 3 → ℝ), IsFace x y z → Priced t →
  (∀ i, 0 ≤ γ i) → Lifts t u → 0.5 ≤ t 2 →
  min (scoreWith (face x y z) γ t (sqLift (2 * t 2 - 1)))
      (scoreWith (face x y z) γ t (sqLift' (2 * t 2 - 1))) ≤ scoreWith (face x y z) γ t u
/-- (5), two short sides: `t₂ = X = .5 + .13 (a+b)`, `t₃ = Y = .5 + .13 b`, `t₁ ≤ .5`. -/
def LiftTwo : Prop := ∀ (x y z : Lab) (γ u : Fin 3 → ℝ) (t a b : ℝ), IsFace x y z →
  0 ≤ a → 0 ≤ b → a + b ≤ 1 → t ≤ 0.5 → Priced ![t, lX a b, lY b] → (∀ i, 0 ≤ γ i) →
  Lifts ![t, lX a b, lY b] u →
  ∃ n : Fin 3, scoreWith (face x y z) γ ![t, lX a b, lY b] (longLift n a b) ≤
    scoreWith (face x y z) γ ![t, lX a b, lY b] u

/-! ### Section 4, `draw-law.tex`: two draws

Stated for one `F`. For a minimum of several, apply it to each and lower the entries. `Dv i` is the
slope at `0` along ray `i`; any number for which the comparison `ray` holds may be used. -/

def TwoDraw : Prop := ∀ (n : ℕ) (F : (Fin n → ℝ) → ℝ) (M : Fin n → Fin n → ℝ) (Dv Er : Fin n → ℝ),
  (∀ i, M i i = 0) → (∀ i j, M i j = M j i) →
  (∀ (p : Fin n → ℝ) (i j : Fin n), i ≠ j → (∀ l, 0 ≤ p l) → ∑ l, p l ≤ 1 →
    p i * F (Function.update (Function.update p i (p i + p j)) j 0)
      + p j * F (Function.update (Function.update p j (p i + p j)) i 0)
      - (p i + p j) * (M i j * p i * p j) ≤ (p i + p j) * F p) →
  (∀ (i : Fin n) (x : ℝ), 0 ≤ x → x ≤ 1 →
    (1 - x) ^ 2 * F 0 + 2 * x * (1 - x) * (F 0 + Dv i / 2) + x ^ 2 * F (Pi.single i 1)
      - Er i * x ^ 2 * (1 - x) ≤ F (Pi.single i x)) →
  ∀ p : Fin n → ℝ, (∀ l, 0 ≤ p l) → ∑ l, p l ≤ 1 →
    (1 - ∑ l, p l) ^ 2 * F 0
      + 2 * (1 - ∑ l, p l) * ∑ i, p i * (F 0 + (Dv i - (∑ l, p l) * Er i) / 2)
      + ∑ i, ∑ j, p i * p j * ((F (Pi.single i 1) + F (Pi.single j 1) - M i j) / 2) ≤ F p

/-- Everything of section 5 and (D) that other parts may assume. -/
structure Reductions : Prop where
  mono : LiftMono
  one : LiftOne
  two : LiftTwo
  draw : TwoDraw

end KeplerHand.Ch9
