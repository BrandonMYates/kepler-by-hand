module

public import KeplerHand.VolLong.Regions
public import KeplerHand.VolLong.Reduction
public import KeplerHand.VolSpoke

/-! Chapter 23 (Volume.tex), section 7: the bound (eq:A2) and the columns `A₂`, `A₃`.

* `longA2`: tetrahedra with two long edges, both bounds of column `A₂` (table with `ℓ₋, P, ℓ_max`).
* `longA3`: tetrahedra with three long edges, column `A₃` (star and path).

`VolLong/Reduction.lean` shortens the short edges to `2` and gets the budgets from the moment of inertia;
`VolLong/Regions.lean` proves the bounds on the three regions from convexity and the corner values. -/

@[expose] public section

namespace KeplerHand.Vol

theorem longA2 : LongA2 := Long.longA2_of spokesC Long.regionA2
theorem longA3 : LongA3 := Long.longA3_of Long.regionStar Long.regionPath

end KeplerHand.Vol
