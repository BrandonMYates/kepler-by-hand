module

public import KeplerHand.VolLong.Defs
public import KeplerHand.Contracts.VolSpoke

/-! Chapter 23, section 7: the three regions, as statements between the two halves of the proof.
First half (convexity and corners): `RegionA2`, `RegionStar`, `RegionPath`.
Second half (reduction to the regions, moment of inertia, relabelling):
`SpokesC → RegionA2 → LongA2` and `RegionStar → RegionPath → LongA3`. -/

@[expose] public section

namespace KeplerHand.Vol.Long

/-- `A₂` after shortening: the long edges `x`, `q` in `[ℓ₋, ℓ_max]`, all others `2`. -/
def RegionA2 : Prop := ∀ x q : ℝ, 2.463 ≤ x → x ≤ 2.726 → 2.463 ≤ q → q ≤ 2.726 →
  0.0138 < Gs (ptA2 (x ^ 2) (q ^ 2)) ∧
  0.07458 < Gs (ptA2 (x ^ 2) (q ^ 2)) + 0.05 * th 0 (ptA2 (x ^ 2) (q ^ 2))
/-- `A₃`, one corner: long edges `x p a` at `A`, masses `(2,1,1,1)`. -/
def RegionStar : Prop := ∀ s : Fin 6 → ℝ, (∀ i, βStar i ≤ s i) → (∑ i, s i ≤ 32) →
  ∑ i, massStar i * s i ≤ 2 * 5 ^ 2 → 0.0534 < Gs s
/-- `A₃`, path `A B C D`: long edges `p q b`, masses `(2,3,3,2)`. -/
def RegionPath : Prop := ∀ s : Fin 6 → ℝ, (∀ i, βPath i ≤ s i) → (∑ i, s i ≤ 32) →
  ∑ i, massPath i * s i ≤ 2 * 10 ^ 2 → 0.0534 < Gs s

end KeplerHand.Vol.Long
