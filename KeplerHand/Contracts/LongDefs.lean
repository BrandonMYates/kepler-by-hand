module

public import KeplerHand.Defs

/-! Geometry of the long side: shared by Chapters 17, 18, 19, 20 and Chapter 9, section 9.
Owned by Ch9Long. Contracts `TwoRay`, `LongDetPos` (Ch17), `LongRange`, `LiftAngle` (Ch18),
`EdgeRay` (Ch19), `FourthNonpos` (Ch20). Corner 1 of the paper is `0 : Fin 3`. -/

@[expose] public section

namespace KeplerHand.Long

/-- the long dot `t = K - .6 f g`, `g = 1 - .13 (a + 2 b)`, `K = 11/27` -/
noncomputable def lt (a b f : ℝ) : ℝ := 11 / 27 - 0.6 * f * (1 - 0.13 * (a + 2 * b))
noncomputable def lX (a b : ℝ) : ℝ := 0.5 + 0.13 * (a + b)
noncomputable def lY (b : ℝ) : ℝ := 0.5 + 0.13 * b
/-- `δᵢ = αᵢ - A_*`, opposite `t, X, Y` in that order -/
noncomputable def dev (i : Fin 3) (a b f : ℝ) : ℝ :=
  ![ang (lt a b f) (lX a b) (lY b), ang (lX a b) (lY b) (lt a b f),
    ang (lY b) (lt a b f) (lX a b)] i - Astar
/-- the three linear lift choices, in units of `.26` -/
def lf (n i : Fin 3) (a b : ℝ) : ℝ := (![![0, b, a + b], ![a + b, 0, 0], ![b, 0, a]] : _) n i
/-- the edge term `-(K-t)² r₁ / M` with coefficient one -/
noncomputable def edgeU (a b f : ℝ) : ℝ :=
  (11 / 27 - lt a b f) ^ 2 * (lX a b + lY b - 1 - lt a b f) /
    Real.sqrt (2 * (1 - lt a b f) * (1 - lX a b) * (1 - lY b))

/-- `-β (…)/√D`: half the derivative at `O` along a ray; `β = .065` for `A`, `.13` for `B`. -/
noncomputable def mixInc (i : Fin 3) (β u v f : ℝ) : ℝ :=
  let t := lt 0 0 f
  let p := 1 - t
  let J := (1 + 11 / 27) / 2 / (1 + t)
  β / Real.sqrt (gramD t (1/2) (1/2)) *
    ![(2 * (16 / 27) - 0.6 * f) / 3, J - (u + v * (4 * p / 3)), 0] i

/-- The five angle entries: `0,1,2,3,4` are `O, A, B, OA, OB`. The last two are
`F(O) + ½ d/dx F(xP)` at `x = 0`, written out. -/
noncomputable def ent (I : Fin 5) (i : Fin 3) (f : ℝ) : ℝ :=
  ![dev i 0 0 f, dev i 1 0 f, dev i 0 1 f,
    dev i 0 0 f + ![mixInc 0 0.065 0 0 f, mixInc 1 0.065 1.5 0 f, mixInc 1 0.065 (-0.5) 1 f] i,
    dev i 0 0 f + ![mixInc 0 0.13 0 0 f, mixInc 1 0.13 0.5 0.5 f, mixInc 1 0.13 0.5 0.5 f] i] I

/-- mixed edge entries at `O`, Chapter 20 -/
noncomputable def edgeMix (β f : ℝ) : ℝ :=
  let p := 16 / 27 + 0.6 * f
  Real.sqrt 2 * (0.6 * f) ^ 2 *
    ((1 - 1.5 * β) * p + (-1 + β * (3 + 16 / 27) / 2) + (16 / 27 * β / 2) / p) / Real.sqrt p
/-- The five corrected edge entries (Chapter 19, "Implementation"). -/
noncomputable def entU (I : Fin 5) (f : ℝ) : ℝ :=
  ![edgeU 0 0 f,
    Real.sqrt (1 - (0.13 / 0.87) ^ 2) * edgeU 1 0 f + 0.13 ^ 2 / 2 * edgeU 0 0 f,
    edgeU 0 1 f, edgeMix 0.065 f, edgeMix 0.13 f] I

/-- weighted sum of the angle entries; at the mixed entries the lift prices use `O` -/
noncomputable def entW (w s : Fin 3 → ℝ) (n : Fin 3) (I : Fin 5) (f : ℝ) : ℝ :=
  ∑ i, (w i * ent I i f + s i * 0.26 *
    ![0, lf n i 1 0 * ent 1 i f, lf n i 0 1 * ent 2 i f,
      lf n i 1 0 / 2 * ent 0 i f, lf n i 0 1 / 2 * ent 0 i f] I)

/-- two draws: the polynomial with entries `O, A, B, OA, OB` and `2AB = c` -/
def draw (a b : ℝ) (e : Fin 5 → ℝ) (c : ℝ) : ℝ :=
  (1 - a - b) ^ 2 * e 0 + a ^ 2 * e 1 + b ^ 2 * e 2 + 2 * (1 - a - b) * a * e 3 +
    2 * (1 - a - b) * b * e 4 + a * b * c

noncomputable def errM (w s : Fin 3 → ℝ) (n : Fin 3) : ℝ :=
  0.06 * w 0 + ![0.02 * s 1, 0.0156 * s 0, 0.06 * (s 0 + s 2)] n
noncomputable def errA (w s : Fin 3 → ℝ) : ℝ := 0.015 * (w 0 + s 0)
noncomputable def errB (w s : Fin 3 → ℝ) : ℝ :=
  0.042 * max (w 0 + 1.14 * s 0 - (w 1 + w 2) / 2) 0

/-- Chapter 17 -/
def TwoRay : Prop := ∀ (w s : Fin 3 → ℝ) (n : Fin 3) (a b f : ℝ), (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ s i) →
  0 ≤ a → 0 ≤ b → a + b ≤ 1 → 0 ≤ f → f ≤ 1 →
  draw a b (fun I => entW w s n I f) (entW w s n 1 f + entW w s n 2 f - errM w s n)
      - (a + b) * (1 - a - b) * (a * errA w s + b * errB w s) ≤
    ∑ i, (w i + s i * 0.26 * lf n i a b) * dev i a b f
/-- Chapter 17, section 3 -/
def LongDetPos : Prop := ∀ a b f : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → 0 ≤ f → f ≤ 1 →
  0 < gramD (lt a b f) (lX a b) (lY b)
/-- Chapter 18, section 1: here `g = 2 - X - Y` -/
def LongRange : Prop := ∀ t X Y : ℝ, 1 / 2 ≤ Y → Y ≤ X → X ≤ 0.63 → t ≤ 11 / 27 →
  HeightGe 0.63 t X Y → 11 / 27 - 0.6 * (2 - X - Y) ≤ t
/-- Chapter 18, section 2 -/
def LiftAngle : Prop := ∀ a b f : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → 0 ≤ f → f ≤ 1 →
  -(0.22 + 0.45 * f) ≤ dev 2 a b f
/-- Chapter 19 -/
def EdgeRay : Prop := ∀ a b f : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → 0 ≤ f → f ≤ 1 →
  draw a b (fun I => entU I f) (entU 1 f + entU 2 f) ≤ edgeU a b f

/-- four derivatives on `[0,1]`, the last one nonpositive -/
def Fourth (F : ℝ → ℝ) : Prop := ∃ F1 F2 F3 F4 : ℝ → ℝ, ∀ f ∈ Set.Icc (0 : ℝ) 1,
  HasDerivAt F (F1 f) f ∧ HasDerivAt F1 (F2 f) f ∧ HasDerivAt F2 (F3 f) f ∧
  HasDerivAt F3 (F4 f) f ∧ F4 f ≤ 0
/-- Chapter 20 -/
def FourthNonpos : Prop := ∀ (w s : Fin 3 → ℝ) (A₁ : ℝ) (n : Fin 3) (I : Fin 5),
  (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ s i) → 0 ≤ A₁ →
  w 0 + 0.26 * s 0 ≤ 0.8 * (w 1 + w 2) → w 2 + 0.26 * s 2 ≤ 0.95 * w 0 + w 1 + A₁ / 2 →
  Fourth fun f => entW w s n I f + A₁ * entU I f

end KeplerHand.Long
