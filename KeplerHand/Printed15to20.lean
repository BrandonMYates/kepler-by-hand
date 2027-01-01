module

public import KeplerHand.OuterSquare.PrintedFinal
public import KeplerHand.Strip.Printed
public import KeplerHand.InnerSquare
public import KeplerHand.Trig
public import KeplerHand.Ch17.PrintedA
public import KeplerHand.Ch17.PrintedB
public import KeplerHand.Ch18.Printed
public import KeplerHand.Ch18.PrintedEdge
public import KeplerHand.Ch20.Printed

/-! Sections 15 to 20 as printed: one import for all the files behind `coverage/Sec15.md` to
`coverage/Sec20.md`, and two links between them. Nothing depends on this file. -/

@[expose] public section

namespace KeplerHand.Printed15to20
open Ch9

/-- Section 16, "At `x=k` continue by Section 11. The final gap is `x-y`": without hypotheses. -/
theorem final_gap {x y u : ℝ} (a b c : Lab) (hf : IsFace a b c) (h : StripPrinted.Str x y u) :
    score (face a b c) (sqDots (x - y) 0 u) (sqLift u) ≤ score (face a b c) (sqDots x y u) (sqLift u) ∧
    score (face a b c) (sqDots (x - y) 0 u) (sqLift' u) ≤ score (face a b c) (sqDots x y u) (sqLift' u) :=
  StripPrinted.final_gap (innerSquareMotion angDeriv) a b c hf h

/-- The `Û` of Section 20, in `(v,d)` and `f`, is the `Û` of Section 19, in `(a,b)` and `λ = .6 f`. -/
theorem Uh_link (a b f : ℝ) :
    Ch20Printed.Uh (Ch19Printed.v a b) (Ch19Printed.d a) f = Ch19Printed.Uh (0.6 * f) a b := by
  have h : Ch20Printed.p (Ch19Printed.v a b) f = Ch19Printed.pg (0.6 * f) (Ch19Printed.g a b) := by
    unfold Ch20Printed.p Ch20Printed.t Ch20Printed.K Ch20Printed.ell Ch20Printed.g Ch19Printed.pg Ch19Printed.g
    ring
  unfold Ch20Printed.Uh Ch19Printed.Uh Ch19Printed.H Ch19Printed.p0
  rw [h, Ch20Printed.c_eq]
  unfold Ch20Printed.g Ch20Printed.K Ch19Printed.g
  ring

end KeplerHand.Printed15to20
