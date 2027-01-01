module

public import KeplerHand.Contracts.HexHHM
public import KeplerHand.Contracts.Circle

/-! Chapter 8, Section 3: the quantities `q, k, L, B` and the two purely numerical statements,
the one for `z ≤ .45` and (R7). Here `p = 1 - h²`, `r = sin² q = .185/p`. -/

@[expose] public section

open Real
namespace KeplerHand.HexHHM

/-- `q = arcsin √(.185/p)` -/
noncomputable def qq (h : ℝ) : ℝ := arcsin √(0.185 / (1 - h ^ 2))
/-- `c` of (R5) -/
noncomputable def cR5 (h : ℝ) : ℝ := if 0.185 / (1 - h ^ 2) < 0.333 then 0.965 else 1
/-- `k` of (R5) -/
noncomputable def kk (h : ℝ) : ℝ := cR5 h * (2.66 * 2 ^ (1 / 4 : ℝ) / (4 * h ^ (5 / 2 : ℝ)))
noncomputable def Lw (w : ℝ) : ℝ := 1.178 * sin (2 * w) - 5.56 * sin w ^ 4
noncomputable def BB (h : ℝ) : ℝ :=
  (2.66 * 2 ^ (1 / 4 : ℝ) * h ^ (-(1 / 2) : ℝ) - 2.25 * 2 ^ (1 / 3 : ℝ) * h ^ (-(1 / 3) : ℝ))
    / (1 - h ^ 2)

/-- "If `z ≤ .45`": the displayed inequality before the tangents at `.333` and `.44`. -/
def SmallZ : Prop := ∀ h z, 0.63 ≤ h → h < 1 → 0.315 ≤ 1 - h ^ 2 → 0 ≤ z → z ≤ 0.45 →
  0 < (kk h - 2.356 * sin (2 * qq h)) * sin (2 * z)
    + (1.30 - 2.356 * cos (2 * qq h)) * cos (2 * z)

/-- (R7) -/
def R7 : Prop := ∀ h z, 0.63 ≤ h → h < 1 → 0.315 ≤ 1 - h ^ 2 → 0.45 ≤ z →
  z ≤ π / 2 - qq h - 0.03 →
  0 < kk h * sin z ^ 2 + 0.65 * sin (2 * z) + Lw (qq h - z) - BB h

/-- "The short bare interval": there is no minimum with `HM` bare and free and `0 < x < .20`. -/
def ShortBare : Prop := ∀ a b c h z x y : ℝ, Lifts a b c → 0.63 ≤ h → h < 1 → IsComp z x y →
  IsMin a b c (circT h z) (circT h x) (circT h y) → circT h x < contact (1 + b) (1 + a) →
  0 < x → x < 0.20 → KHM b a ≤ lamHM b a * (1 + circT h x) ^ (1 / 3 : ℝ) → False

end KeplerHand.HexHHM
