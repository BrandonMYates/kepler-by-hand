module

public import KeplerHand.Contracts.Trig

/-! Contract of Chapter 10 and Section 6 of Chapter 9 (part Ch10).

`zeroScore` is the score (3) of a face with all lifts zero and all dots at most `1/2`, for arbitrary
data. Corner `i` has opposite dot `t i`; the other two dots are `t (i+1)`, `t (i+2)`. -/

@[expose] public section

namespace KeplerHand.ThreeRows

/-- `y = [1/2 - t - 5/54]₊` -/
noncomputable def yy (t : ℝ) : ℝ := max (1 / 2 - t - 5 / 54) 0

/-- The contribution of one corner, `t` being the opposite dot and `t', t''` the next two. -/
noncomputable def corner (w g A D E H t t' t'' : ℝ) : ℝ :=
  w * (ang t t' t'' - Astar) - g * min Ggap (max (ang t t' t'' - Astar) 0)
    - A * yy t ^ 2 * (rdot t t' t'' / √(gramM2 t t' t''))
    + (D * (1 / 2 - t) + E * yy t + H * yy t ^ 2)

/-- The score at zero lifts when all dots are at most `1/2`. -/
noncomputable def zeroScore (R₀ : ℝ) (w g A D E H t : Fin 3 → ℝ) : ℝ :=
  R₀ + ∑ i, corner (w i) (g i) (A i) (D i) (E i) (H i) (t i) (t (i + 1)) (t (i + 2))

/-- One row of the table of Chapter 10, divided by 1000: the two choices of `q`. -/
def Row (K a l L d e f B m v b t u r h : ℝ) : Prop :=
  m ≤ K * b + a * t + v * L + B * ((0.5 + v) * (d + e) + f * h) ∧
  m ≤ K * u + a * r - (1.214 - v) * l + v * L + B * ((0.5 + v) * (d + e) + f * h)

/-- `m` is a lower bound for `min_l (U_l + B V_l)` over the seven rows. -/
def Rows (K a l L d e f B m : ℝ) : Prop :=
  Row K a l L d 0 f B m 0 0.083 0 0.286 0 0 ∧
  Row K a l L d 0 f B m 0.093 0.086 0 0.322 0 0 ∧
  Row K a l L d e f B m 0.093 0.086 0 0.322 0 0 ∧
  Row K a l L d e f B m 0.227 0.085 (-0.101) 0.369 (-0.377) 0.160 ∧
  Row K a l L d e f B m 0.358 0.068 (-0.128) 0.394 (-0.638) 0.406 ∧
  Row K a l L d e f B m 0.483 0.029 (-0.041) 0.388 (-0.652) 0.725 ∧
  Row K a l L d e f B m 0.601 (-0.042) 0.084 0.339 (-0.511) 1.096 ∧
  Row K a l L d e f B m 0.707 (-0.158) 0.193 0.228 (-0.316) 1.483

/-- The hypotheses of the lemma of Chapter 10, Section 3, with auxiliary numbers `l i`. -/
structure Test (w g A D E H l : Fin 3 → ℝ) : Prop where
  g_nonneg : ∀ i, 0 ≤ g i
  g_le : ∀ i, g i ≤ w i
  A_nonneg : ∀ i, 0 ≤ A i
  size : ∀ i, (w (i+1) + w (i+2) - g (i+1) - g (i+2)) + A i + |l i| + |l (i+1) + l (i+2)|
    + |D i| + |E i| + |H i| ≤ 6
  rows : ∀ B, B = 0.59 ∨ B = 1 → ∃ m : Fin 3 → ℝ, 0.009 ≤ ∑ i, m i ∧
    ∀ i, Rows (w (i+1) + w (i+2) - g (i+1) - g (i+2)) (A i) (l i) (l (i+1) + l (i+2))
      (D i) (E i) (H i) B (m i)

/-- Chapter 10: the motion. The score does not increase, the height bound is kept, and one dot
becomes `1/2`. -/
def Motion : Prop := ∀ (R₀ : ℝ) (w g A D E H l t : Fin 3 → ℝ), Test w g A D E H l →
  (∀ i, |t i| ≤ 1) → (∀ i, t i ≤ 1 / 2) → HeightGe 0.63 (t 0) (t 1) (t 2) →
  ∃ t' : Fin 3 → ℝ, (∀ i, |t' i| ≤ 1) ∧ (∀ i, t' i ≤ 1 / 2) ∧ (∃ i, t' i = 1 / 2) ∧
    (∀ i, t i ≤ t' i) ∧ HeightGe 0.63 (t' 0) (t' 1) (t' 2) ∧
    zeroScore R₀ w g A D E H t' ≤ zeroScore R₀ w g A D E H t

end KeplerHand.ThreeRows
