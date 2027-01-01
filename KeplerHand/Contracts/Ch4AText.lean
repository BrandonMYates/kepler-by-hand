module

public import KeplerHand.Contracts.Ch4A
public import KeplerHand.Contracts.DiskCounts

/-! Contracts for the printed argument at `H = 5` without vertices of degree three:
"A seven on a triangulation without threes" and "Four vertices of degree four". -/

@[expose] public section

namespace KeplerHand

/-- "Four vertices of degree four": the case of `H = 5` without degree three. -/
def ExcessFiveNoThree : Prop := ∀ T : SphereTri 13, T.excess = 5 → (∀ v, T.deg v ≠ 3) →
  (∀ v, T.deg v ≤ 7) → (∀ v w, T.deg v = 7 → T.deg w = 7 → v = w) → T.NoIndepThree →
  (∀ a b c d, T.Tri a b c → T.Tri a b d → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
    5 ≤ T.deg c ∨ 5 ≤ T.deg d) → ∃ S, IsSupported T S ∧ T.GoodSum S
/-- "Small disks" at excess five without degree three: every triangle is facial. -/
def ExcessFiveFlag : Prop := ∀ T : SphereTri 13, T.excess = 5 → (∀ v, T.deg v ≠ 3) →
  (∀ v, T.deg v ≤ 7) → (∀ v w, T.deg v = 7 → T.deg w = 7 → v = w) → T.Flag
/-- "Two ways to fill a pentagon": the high vertices are five sixes on a chordless cycle. -/
def PentagonGood : Prop := ∀ (T : SphereTri 13) (C : Finset (Fin 13)), T.excess = 5 →
  (∀ v, 4 ≤ T.deg v ∧ T.deg v ≤ 6) → T.Flag → (∀ v, v ∈ C ↔ T.deg v = 6) → C.card = 5 →
  T.IsHole C → (∀ a b c, a ∈ C → b ∈ C → c ∈ C → ¬ T.Tri a b c) →
  (∀ a b c d, T.Tri a b c → T.Tri a b d → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
    5 ≤ T.deg c ∨ 5 ≤ T.deg d) → ∃ S, IsSupported T S ∧ T.GoodSum S

end KeplerHand
