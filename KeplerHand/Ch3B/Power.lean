module

public import KeplerHand.Ch3B.Motion
public import KeplerHand.Ch2B.Twelve

/-! Formula (12) of Chapter 2 in the notation of this part. -/

@[expose] public section

open Real
namespace KeplerHand.Supported
variable {a b c X Y t : ℝ}

theorem setup (h : Two a b c X Y) (ht : TriDots t X Y) : Ch2B.Setup X Y t :=
  ⟨by linarith [h.X0], by linarith [h.X1], by linarith [h.Y0], by linarith [h.Y1], h.v0,
    ht.lo₁, ht.hi₁, ht.pos⟩

/-- (12) of Chapter 2, multiplied by `W^m` -/
theorem twelve (_ : TrigLib) (h : Two a b c X Y) (ht : TriDots t X Y) {m : ℝ}
    (hm : m = 1 / 4 ∨ m = 1 / 3) (hs : |sgnAng t X Y| ≤ 0.81) :
    (X + Y) ^ m * (|sgnAng t X Y| * (rr X Y * sin |sgnAng t X Y|) *
        (2 * m - 1 / 2 - 0.045 * |sgnAng t X Y| ^ 2
          + 1 / 2 * (2 * m) ^ 2 * (rr X Y * sin (sgnAng t X Y))))
      ≤ (1 + t) ^ m * sgnAng t X Y + (X + Y) ^ m * (ang t X Y - ang (X + Y - 1) X Y) := by
  have k := (setup h ht).twelve hm hs
  have e : 1 + (X + Y - 1) = X + Y := by ring
  have er : Ch2B.rr X Y = rr X Y := by unfold Ch2B.rr rr; rw [e]
  rw [er, e, le_div_iff₀ (rpow_pos_of_pos h.W0 m)] at k
  linarith

end KeplerHand.Supported
