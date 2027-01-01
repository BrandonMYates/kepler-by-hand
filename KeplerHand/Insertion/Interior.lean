module

public import KeplerHand.Insertion.Gain
public import KeplerHand.Insertion.Collect

/-! Chapter 7, Section 2: the interior face, by the argument of the text.

* "An angle restriction", "Two contacts at fixed `Z`": `Motion.lean` (`two_contacts`)
* "A displacement estimate", (I2): `DispDefs.lean`, `Range.lean`, `Displacement.lean`,
  `Gain.lean` (`i2`), with (12) of Chapter 2 from `Ch2B/Twelve.lean`
* "Collecting terms": `Collect.lean` (`collected`) -/

@[expose] public section

namespace KeplerHand

open Ins in
/-- **Chapter 7, Section 2.** The interior estimate. -/
theorem interiorFace : InteriorFace := by
  intro a b c t X Y h X0 Y0 hZ
  obtain ⟨t', hT, hh, t0, t1, -, hs⟩ := two_contacts h X0 Y0 hZ
  exact (collected i2 a b c t' ⟨h.a0, h.b0, h.c0, h.sum, hT, hh, t0, t1⟩).trans hs

end KeplerHand
