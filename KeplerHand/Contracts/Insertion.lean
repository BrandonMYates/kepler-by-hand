module

public import KeplerHand.Defs

/-! Contracts of Chapter 7, the degree-three insertion.
`InteriorFace` is proved by Ch7A, `ExteriorFace` by Ch7B, and Ch7A deduces
`insertion_not_iso` (`Insertion.lean`), which excludes the insertion graph.

In a face `i j k` the lifts are `a b c`, and `t X Y` are the dots opposite `i j k`. So `t` is
the dot of `j,k`, `X` that of `i,k` and `Y` that of `i,j`. -/

@[expose] public section

namespace KeplerHand

/-- The coefficient `C` on a base whose endpoint lifts are `b,c`. -/
noncomputable def insC (b c t : ℝ) : ℝ := 2 + 0.46 * (b + c) - 1.79 * (1 + t) ^ (1 / 3 : ℝ)
/-- The transfer `D_e` on a base. -/
noncomputable def insD (t : ℝ) : ℝ := 0.78 * (0.5 - t)
/-- The coefficient of formula (3) of Chapter 2 on an `F L` edge, `a` the lift at `F`,
`c` the lift at `L`, `x` the dot. -/
noncomputable def coefFL (a c x : ℝ) : ℝ :=
  max (2.46 + 0.46 * c
    - (2.218 + 0.14 * a + 0.36 * c) / (1 + (a + c) / 2) ^ (1 / 3 : ℝ) * (1 + x) ^ (1 / 3 : ℝ)) 0

/-- What the two base faces share. -/
structure InsFace (a b c t X Y : ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  sum : a + b + c ≤ 0.26
  ht : t ≤ contact (1 + b) (1 + c)
  hX : X ≤ contact (1 + a) (1 + c)
  hY : Y ≤ contact (1 + a) (1 + b)
  height : HeightGe 0.63 t X Y
  /-- each dot is in `(-.2063,.63]`; `t < .39` was shown in Section 2 -/
  t_lo : -0.2063 < t
  X_lo : -0.2063 < X
  Y_lo : -0.2063 < Y
  t_hi : t < 0.39
  X_hi : X ≤ 0.63
  Y_hi : Y ≤ 0.63

/-- The score of the face `T L L`; `a` is the lift at `T`. -/
noncomputable def insScoreIn (a b c t X Y : ℝ) : ℝ :=
  (0.26 + 0.87 * a) * (ang t X Y - Astar) + (1 + 0.46 * b) * (ang X Y t - Astar)
    + (1 + 0.46 * c) * (ang Y t X - Astar)
    + 0.916 * a + 1.06 * (b + c) - insC b c t * sgnAng t X Y + insD t
/-- The score of the exterior face `F L L`; `a` is the lift at `F`. -/
noncomputable def insScoreOut (a b c t X Y : ℝ) : ℝ :=
  1.46 * (ang t X Y - Astar) + (1 + 0.46 * b) * (ang X Y t - Astar)
    + (1 + 0.46 * c) * (ang Y t X - Astar)
    + 2.50 * a + 0.925 * (b + c) - insC b c t * sgnAng t X Y - insD t
    - coefFL a c X * sgnAng X Y t - coefFL a b Y * sgnAng Y t X

/-- Section 2. The three angles at `T` add to `2π`, which gives the last three hypotheses. -/
def InteriorFace : Prop := ∀ a b c t X Y : ℝ, InsFace a b c t X Y → 0 < X → 0 < Y →
  2 * Real.pi - 4 * 1.174 ≤ ang t X Y → 0 ≤ insScoreIn a b c t X Y
/-- Sections 3 and 4. -/
def ExteriorFace : Prop := ∀ a b c t X Y : ℝ, InsFace a b c t X Y → 0 ≤ insScoreOut a b c t X Y

/-- `T` arises from a triangulation of constant degree five by inserting a vertex in a face. -/
def IsInsertion (T : SphereTri 13) : Prop :=
  ∃ v, T.deg v = 3 ∧ ∀ w, w ≠ v → (T.Adj v w → T.deg w = 6) ∧ (¬ T.Adj v w → T.deg w = 5)

end KeplerHand
