module

public import KeplerHand.Ch2B.Eleven
public import KeplerHand.Insertion.Displacement

/-! Chapter 7, Section 2: (I2), from the quadratic gain of Chapter 2 ("Quadratic gain", through
(12)) with the two columns `S = .56`, `C = .1446` for `L ≤ 0` and `S = .589`, `C = .120` for
`L ≥ 0`. -/

@[expose] public section

namespace KeplerHand.Ins

/-- **(I2)** -/
theorem i2 : I2 := i2_of (fun _ _ _ h b0 b1 => h.gain_L_pos Ch2B.tab_589 b0 b1)
  (fun _ _ _ h b0 b1 => h.gain_L_neg Ch2B.tab_56 b0 b1)

end KeplerHand.Ins
