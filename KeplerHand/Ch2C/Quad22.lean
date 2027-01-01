module

public import KeplerHand.Ch2C.Draws
public import KeplerHand.Ch2C.Rect

/-! Chapter 2, section 8: the quadratic in `(a, L)` left by (21) and (22), written with its
coefficients. The printed table lists its minima on `[0, D₀] × I`. -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

/-- the quadratic of (21), (22) for an outcome with `m` nonzero draws -/
noncomputable def quad (posL : Bool) (i j k : Lab) (m : ℕ) (a D : ℝ) : ℝ :=
  Q22 posL i j k m a D + D0 * (Gm posL i j k m D + m * kap18 posL j k * a / 2)

lemma quad_le {i j k : Lab} (hr : Row i j k) (posL : Bool) (m : ℕ) {a D : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 0.26) (hD : Llo posL j k ≤ D) (hD1 : D ≤ Lhi posL) :
    quad posL i j k m a D ≤ outcome posL i j k m a D := by
  have := eq22 hr posL m ha ha1 hD hD1
  unfold quad outcome; linarith

/-- `ℓ(a) = ell1 a + ell0` -/
noncomputable def ell0 (posL : Bool) (m : ℕ) : ℝ := if posL then (if m = 0 then -D0 ^ 2 else 0) else 0
noncomputable def ell1 (posL : Bool) (m : ℕ) : ℝ := if posL then (if m = 0 then 2 * D0 else 0) else D0

/-- the coefficients; `g₀`, `g₁` are the values of `G_m` at the ends `l`, `u` of `I` -/
lemma quad_eq (posL : Bool) (i j k : Lab) (m : ℕ) {l u g0 g1 c0 c1 c2 d0 d1 Q : ℝ}
    (hl : Llo posL j k = l) (hu : Lhi posL = u)
    (h0 : Gend posL i j k m l = g0) (h1 : Gend posL i j k m u = g1)
    (e0 : wt i * (piB - 2 * AB) - (wt j + wt k) * TT / 2 + D0 * ((u * g0 - l * g1) / (u - l)) = c0)
    (e1 : price i j k + sl i * (piB - 2 * AB) - M0 i j k * RB + D0 * (m * (1.30 + 1.60 * l) / 2) = c1)
    (e2 : (M0 i j k + sl i * D0) * (0.1964 - 0.103 * D0) - sl i * RB = c2)
    (e3 : M0 i j k - Bz j k + kG posL * Bz j k * ell0 posL m + D0 * ((g1 - g0) / (u - l)) = d0)
    (e4 : sl i - Bz j k / 3 + kG posL * Bz j k * ell1 posL m = d1) (e5 : QQ posL j k = Q) (a D : ℝ) :
    quad posL i j k m a D = qd c0 c1 c2 d0 d1 Q a D := by
  have hE : ell posL m a = ell1 posL m * a + ell0 posL m := by
    unfold ell ell0 ell1; split_ifs <;> ring
  unfold quad Gm interp kap18
  rw [hl, hu, h0, h1]
  unfold Q22 qd
  rw [hE, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5]
  ring

/-- `n` is the minimum of the quadratic on `[0, D₀] × I`, rounded down in millionths -/
def TabMin (posL : Bool) (i j k : Lab) (m : ℕ) (n : ℤ) : Prop :=
  ∃ v a₀ L₀ : ℝ, 0 ≤ a₀ ∧ a₀ ≤ 0.26 ∧ Llo posL j k ≤ L₀ ∧ L₀ ≤ Lhi posL ∧ quad posL i j k m a₀ L₀ = v ∧
    (∀ a D, 0 ≤ a → a ≤ 0.26 → Llo posL j k ≤ D → D ≤ Lhi posL → v ≤ quad posL i j k m a D) ∧
    ⌊v * 10 ^ 6⌋ = n

end KeplerHand.Ch2C
