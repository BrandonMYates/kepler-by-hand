module

public import KeplerHand.Contracts.Ch5
public import KeplerHand.Ch9A.Ring
public import KeplerHand.Tri.Flag

/-! The steps of the ring lemma of Chapter 5 (`Ring13.tex`), as statements passed between its
parts. `SphereTri.F v a b` is the face `v a b`. `SphereTri.Flag`: no separating triangle. -/

@[expose] public section

namespace KeplerHand

/-- "At most two vertices of degree four with all others of degree at least five." -/
def SphereTri.FewLow {n : ℕ} (T : SphereTri n) : Prop :=
  (∀ v, 4 ≤ T.deg v) ∧ (Finset.univ.filter fun v => T.deg v = 4).card ≤ 2

/-- "Every chordless four-cycle has a singleton side", for twelve or thirteen vertices. -/
def FourCycleTwo (n : ℕ) : Prop := ∀ T : SphereTri n, T.FewLow → ∀ a b c d, a ≠ c → b ≠ d →
  T.Adj a b → T.Adj b c → T.Adj c d → T.Adj d a → ¬ T.Adj a c → ¬ T.Adj b d →
  ∃ v, T.deg v = 4 ∧ T.Adj v a ∧ T.Adj v b ∧ T.Adj v c ∧ T.Adj v d

/-- "In particular two degree-four vertices cannot be adjacent." -/
def NoAdjFour (n : ℕ) : Prop := ∀ T : SphereTri n, T.FewLow → ∀ u v, T.deg u = 4 → T.deg v = 4 →
  ¬ T.Adj u v

open Classical in
/-- (A2) as a count, with at most two exceptions: for a high vertex `A` of degree `d` the outside
ring has `d + k - x ≤ n - 1 - d` vertices, `k` the excess and `x` the number of exceptions on the
link of `A`. -/
def RingCount (n : ℕ) : Prop := ∀ T : SphereTri n, T.FewLow → ∀ A, 6 ≤ T.deg A →
  2 * T.deg A + 1 + ∑ v ∈ Finset.univ.filter (T.Adj A), (T.deg v - 5) ≤
    n + (Finset.univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card

/-- The case of a degree-three vertex. -/
def DegThree : Prop := ∀ T : SphereTri 13, T.excess = 3 → ∀ v, T.deg v = 3 →
  T.IsoTo insertionFaces

/-- Two rings: the link `R` of `A` and the outside ring `S`, with the numbering of "Positions in
the ring": `B = r 0`, `I = s 0`, `X = r x`, `M = s x`, and `s (i + [i < x])` is the third vertex
outside on `r i, r (i+1)`. The seven other vertices of the graph are `A` and `R`. -/
structure IsRing (T : SphereTri 13) (x : Fin 6) (A : Fin 13) (r s : Fin 6 → Fin 13) : Prop where
  r_inj : Function.Injective r
  s_inj : Function.Injective s
  A_r : ∀ i, r i ≠ A
  A_s : ∀ i, s i ≠ A
  r_s : ∀ i j, r i ≠ s j
  wheel : ∀ i, T.F A (r i) (r (i + 1))
  out : ∀ i, T.F (r i) (r (i + 1)) (s (i + if i < x then 1 else 0))
  fanB₁ : T.F (r 0) (s 5) (s 0)
  fanB₂ : T.F (r 0) (s 0) (s 1)
  fan : ∀ i, i ≠ 0 → i ≠ x →
    T.F (r i) (s (i - 1 + if i - 1 < x then 1 else 0)) (s (i + if i < x then 1 else 0))
  degA : T.deg A = 6
  degB : T.deg (r 0) = 6
  degX : T.deg (r x) = 4
  degR : ∀ i, i ≠ 0 → i ≠ x → T.deg (r i) = 5
  /-- the other exception `Y` is on `S` -/
  low : ∃ y, T.deg (s y) = 4 ∧ ∀ i, i ≠ y → 5 ≤ T.deg (s i)

/-- The rest of the lemma: two vertices of degree four. The numbering has `X` on a shorter arc
from `B`. -/
def RingExists : Prop := ∀ T : SphereTri 13, T.excess = 3 → T.NoIndepThree →
  (∀ v, T.deg v ≠ 3) → ∃ x A r s, (x = 1 ∨ x = 2 ∨ x = 3) ∧ IsRing T x A r s

/-- "Positions in the ring". -/
def RingPositions : Prop := ∀ (T : SphereTri 13) x A r s, T.Flag → IsRing T x A r s →
  (x = 1 ∨ x = 2 ∨ x = 3) →
  T.IsoTo ringFanFaces ∨ T.IsoTo ringEars1Faces ∨ T.IsoTo ringEars2Faces

end KeplerHand
