module

public import KeplerHand.Contracts.Ch2Loc

/-! Chapter 2, section 7: the function `F` of formula (17), in the paper's notation.
`posL = true` is the half `L ≥ 0` of the displacement interval, `posL = false` the half `L ≤ 0`. -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

/-- `π` rounded down, `A_*` rounded up, `√2/3` rounded up -/
noncomputable def piB : ℝ := 3.14159265358
noncomputable def AB : ℝ := 1.23095941735
noncomputable def RB : ℝ := 0.471404521
/-- `f` with `R` in place of `ρ` -/
noncomputable def ff (t : ℝ) : ℝ := RB * t - 0.1964 * t ^ 2 + 0.103 * t ^ 3
/-- `x = a + y - 2.2 a y`, `y = (b+c)/2` -/
noncomputable def xr (a b c : ℝ) : ℝ := a + (b + c) / 2 - 2.2 * a * ((b + c) / 2)
/-- `q = (b-c)/(2(1-y))` -/
noncomputable def qr (b c : ℝ) : ℝ := (b - c) / (2 - b - c)
/-- `M = W_i + K/2` as an affine function of the lifts -/
noncomputable def M0 (i j k : Lab) : ℝ := wt i + (wt j + wt k) / 2
noncomputable def MM (i j k : Lab) (a b c : ℝ) : ℝ := M0 i j k + sl i * a + (sl j * b + sl k * c) / 2
/-- `δ = (W_j - W_k)/2` -/
noncomputable def dl (j k : Lab) (b c : ℝ) : ℝ := (W j b - W k c) / 2
/-- `λ = B/(1+p)^{1/3}`; `B = B₀ + B_b b + B_c c` -/
noncomputable def Bz : Lab → Lab → ℝ
  | L, L => 1.814 | H, L => 2.02261 | H, H => 2.212 | F, L => 2.218 | _, _ => 0
noncomputable def Bb : Lab → Lab → ℝ
  | L, L => 0.33222 | H, L => -0.18372 | H, H => 0.09 | F, L => 0.14 | _, _ => 0
noncomputable def Bc : Lab → Lab → ℝ
  | L, L => 0.33222 | H, L => 0.19722 | H, H => 0.09 | F, L => 0.36 | _, _ => 0
noncomputable def BB (j k : Lab) (b c : ℝ) : ℝ := Bz j k + Bb j k * b + Bc j k * c
/-- `p = y` in rows 4, 5, 7 -/
def PY (j k : Lab) : Prop := (j = H ∧ k = H) ∨ (j = F ∧ k = L)
instance (j k : Lab) : Decidable (PY j k) := by unfold PY; infer_instance
noncomputable def pp (j k : Lab) (b c : ℝ) : ℝ := if PY j k then (b + c) / 2 else 0
/-- `w = (x-p)/(1+p)` -/
noncomputable def ww (j k : Lab) (a b c : ℝ) : ℝ := (xr a b c - pp j k b c) / (1 + pp j k b c)
noncomputable def kG (posL : Bool) : ℝ := if posL then 0.093 else 1 / 9
noncomputable def GG (posL : Bool) (w : ℝ) : ℝ := w / 3 - kG posL * w ^ 2
noncomputable def QQ (posL : Bool) (j k : Lab) : ℝ := if posL then Qpos j k else Qneg j k
/-- rows 2, 3, 7 are the ones with an unlike free edge -/
def Unl (j k : Lab) : Prop := (j = H ∨ j = F) ∧ k = L
instance (j k : Lab) : Decidable (Unl j k) := by unfold Unl; infer_instance
/-- the skew term `E` on `b < c` and on `b ≥ c` -/
noncomputable def Elt (j k : Lab) (a b c L : ℝ) : ℝ :=
  if Unl j k then dl j k b c * qr b c * (0.948 + 0.16 * xr a b c - L) else 0
noncomputable def Ege (posL : Bool) (j k : Lab) (a b c L : ℝ) : ℝ :=
  if j = F ∧ posL = true then 0.115 * (b - c) * (1 - 3 * a) * (0.9428 - L) else 0
noncomputable def EE (posL : Bool) (j k : Lab) (a b c L : ℝ) : ℝ :=
  if b < c then Elt j k a b c L else Ege posL j k a b c L
/-- `N = M - B(1+G(w))` -/
noncomputable def NN (posL : Bool) (i j k : Lab) (a b c : ℝ) : ℝ :=
  MM i j k a b c - BB j k b c * (1 + GG posL (ww j k a b c))
/-- `F` without its skew term -/
noncomputable def F17s (posL : Bool) (i j k : Lab) (a b c L : ℝ) : ℝ :=
  W i a * (piB - 2 * AB) - (W j b + W k c) * (3 * AB - piB) / 2
    + (price i j k * a + price j k i * b + price k i j * c)
    - MM i j k a b c * (ff (xr a b c) + 0.16 * qr b c ^ 2)
    + L * NN posL i j k a b c + QQ posL j k * L ^ 2
/-- the right side of (17) -/
noncomputable def F17 (posL : Bool) (i j k : Lab) (a b c L : ℝ) : ℝ :=
  F17s posL i j k a b c L + EE posL j k a b c L

/-- the half intervals `I = [L₋, L₊]` -/
noncomputable def Llo (posL : Bool) (j k : Lab) : ℝ := if posL then 0 else -Lneg j k
noncomputable def Lhi (posL : Bool) : ℝ := if posL then 0.64 else 0
/-- `κ = 1.30 + 1.60 L₋` -/
noncomputable def kap18 (posL : Bool) (j k : Lab) : ℝ := 1.30 + 1.60 * Llo posL j k

end KeplerHand.Ch2C
