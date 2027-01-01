module

public import KeplerHand.Graph.Count

/-! Contracts for the disk lemmas of Appendix A, Chapter 2. A disk is a side `S`
(`SphereTri.Side`); the length of its boundary cycle is `facesMeet S 1`. -/

@[expose] public section

namespace KeplerHand

/-- No separating triangle. -/
def NoSep : Prop := ∀ (n : ℕ) (T : SphereTri n), n = 13 ∨ n = 14 → (∀ v, 4 ≤ T.deg v) →
  (Finset.univ.filter fun v => T.deg v = 4).card ≤ 2 →
  ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c → ({a, b, c} : Finset (Fin n)) ∈ T.faces

/-- With at most one vertex of degree four, a 4-cycle without chords surrounds such a vertex. -/
def FourCycle : Prop := ∀ (n : ℕ) (T : SphereTri n), n = 13 ∨ n = 14 → (∀ v, 4 ≤ T.deg v) →
  (Finset.univ.filter fun v => T.deg v = 4).card ≤ 1 →
  ∀ a b c d, T.Adj a b → T.Adj b c → T.Adj c d → T.Adj d a → a ≠ c → b ≠ d → ¬ T.Adj a c →
    ¬ T.Adj b d → ∃ x, T.deg x = 4 ∧ T.Adj x a ∧ T.Adj x b ∧ T.Adj x c ∧ T.Adj x d

/-- No disk inside a 3- or 4-cycle has seven vertices, all of degree at least five. -/
def SevenDisk : Prop := ∀ (n : ℕ) (T : SphereTri n) (S : Finset (Fin n)), T.Side S →
  S.card = 7 → (∀ v ∈ S, 5 ≤ T.deg v) → T.facesMeet S 1 ≠ 3 ∧ T.facesMeet S 1 ≠ 4

end KeplerHand
