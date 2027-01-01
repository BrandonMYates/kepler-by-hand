module

public import KeplerHand.Ch4B.Twelve

/-! Excess at most two on twelve vertices: a high vertex `U` with exactly one low vertex on its link.
Chapter 4, "One degree-three vertex `T` and one degree-four `X`": the outside ring is the pentagon
`M, S₁, S₂, S₃, S₄` with the merger `M = w 0 = w 5` and `S_k = w k`. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {T : SphereTri 12}
namespace Twelve
open Finset

/-- What is common to the case of one low vertex on the ring, placed at `r 0`. -/
structure One (T : SphereTri 12) (U : Fin 12) (r w : ZMod 6 → Fin 12) : Prop where
  ring : T.Ring U r w
  l0 : T.deg (r 0) = 4
  five : ∀ i, i ≠ 0 → T.deg (r i) = 5
  cover : ∀ x, x = U ∨ (∃ i, x = r i) ∨ ∃ i, x = w i

variable (h : Twelve T) {U : Fin 12} {r w : ZMod 6 → Fin 12}
include h

theorem One.facts (o : One T U r w) (hU : 6 ≤ T.deg U) :
    w 5 = w 0 ∧ (∀ i j, i ≠ 5 → j ≠ 5 → i ≠ j → w i ≠ w j) ∧
    T.Tri (r 1) (r 2) (w 1) ∧ T.Tri (r 2) (r 3) (w 2) ∧ T.Tri (r 3) (r 4) (w 3) ∧
    T.Tri (r 4) (r 5) (w 4) ∧ T.Tri (r 5) (r 0) (w 0) ∧ T.Tri (r 0) (r 1) (w 0) ∧
    T.Tri (r 1) (w 0) (w 1) ∧ T.Tri (r 2) (w 1) (w 2) ∧ T.Tri (r 3) (w 2) (w 3) ∧
    T.Tri (r 4) (w 3) (w 4) ∧ T.Tri (r 5) (w 4) (w 0) := by
  have m : w 0 = w 5 := o.ring.deg_merge (by norm_num) 5 o.l0
  have x5 : T.Tri (r 5) (w 4) (w 5) := o.ring.wedge (by norm_num) 4 (o.five 5 (by decide))
  have t5 : T.Tri (r 5) (r 0) (w 5) := o.ring.rim 5
  rw [← m] at x5 t5
  refine ⟨m.symm, fun i j hi hj hij e => ?_, o.ring.rim 1, o.ring.rim 2, o.ring.rim 3, o.ring.rim 4, t5,
    o.ring.rim 0, o.ring.wedge (by norm_num) 0 (o.five 1 (by decide)),
    o.ring.wedge (by norm_num) 1 (o.five 2 (by decide)), o.ring.wedge (by norm_num) 2 (o.five 3 (by decide)),
    o.ring.wedge (by norm_num) 3 (o.five 4 (by decide)), x5⟩
  -- only `i = 0` or `j = 0` could be low, and then the coincidence is with the third before it
  rcases o.ring.coin h.flag le_rfl h.four (h.hlow o.ring.cyc) e hij with ⟨a, b⟩ | ⟨a, b⟩ | ⟨-, h1, h2, h3, h4⟩
  · by_cases j0 : j = 0
    · subst j0; apply hi; revert a; clear * -; revert i; decide
    · have := o.five j j0; omega
  · by_cases i0 : i = 0
    · subst i0; apply hj; revert a; clear * -; revert j; decide
    · have := o.five i i0; omega
  · rcases h.hw6 o.ring hU i j e hij with b | b
    · have : i = 0 := by by_contra x; have := o.five i x; omega
      subst this
      exact h.coin3 o.ring hU (by
        have : j = 3 := by revert hij h1 h2 h3 h4; clear * -; revert j; decide
        rw [← this]; exact e)
    · have : j = 0 := by by_contra x; have := o.five j x; omega
      subst this
      exact h.coin3 o.ring hU (by
        have : i = 3 := by revert hij h1 h2 h3 h4; clear * -; revert i; decide
        rw [← this]; exact e.symm)

/-- Excess one: one low vertex on the ring and all other vertices except `U` of degree five. -/
theorem One.absurd1 (o : One T U r w) (hU : 6 ≤ T.deg U) (h5 : ∀ i, T.deg (w i) = 5) : False := by
  obtain ⟨-, wn, r1, r2, r3, r4, r5, r0, x1, x2, x3, x4, x5⟩ := One.facts h o hU
  have rn : ∀ i j : ZMod 6, i ≠ j → r i ≠ r j := fun i j h e => h (o.ring.cyc.inj e)
  have wr := h.wr o.ring
  have m : T.Tri (w 0) (w 4) (w 1) := close5 (h5 0) (a := w 1) (b := r 1) (c := r 0) (d := r 5) (e := w 4)
    (by perm x1) (by perm r0) (by perm r5) (by perm x5) (wr _ _) (rn _ _ (by decide)) (wr _ _).symm
  have a : T.Tri (w 1) (w 4) (w 2) := close5 (h5 1) (a := w 2) (b := r 2) (c := r 1) (d := w 0) (e := w 4)
    (by perm x2) (by perm r1) (by perm x1) (by perm m) (wr _ _) (wr _ _).symm (wr _ _).symm
  have b : T.Tri (w 4) (w 1) (w 3) := close5 (h5 4) (a := w 3) (b := r 4) (c := r 5) (d := w 0) (e := w 1)
    (by perm x4) (by perm r4) (by perm x5) (by perm m) (wr _ _) (wr _ _).symm (wr _ _).symm
  rcases Tri.three_ne (v := w 1) (x := w 4) (p := w 0) (q := w 2) (s := w 3) (by perm m) (by perm a) (by perm b) with e | e | e
  · exact wn 0 2 (by decide) (by decide) (by decide) e
  · exact wn 0 3 (by decide) (by decide) (by decide) e
  · exact wn 2 3 (by decide) (by decide) (by decide) e

theorem One.refl (o : One T U r w) : One T U (fun i => r (-i)) fun i => w (-i - 1) where
  ring := o.ring.refl
  l0 := by simpa using o.l0
  five i hi := o.five (-i) (by simpa using hi)
  cover x := by
    rcases o.cover x with e | ⟨i, e⟩ | ⟨i, e⟩
    · exact .inl e
    · exact .inr (.inl ⟨-i, by simpa using e⟩)
    · exact .inr (.inr ⟨-i - 1, by rw [e]; congr 1; ring⟩)

/-- The other low vertex is not `w 1`. -/
theorem One.not_w1 (o : One T U r w) (hU : 6 ≤ T.deg U) (l1 : T.deg (w 1) = 4)
    (hh : ∀ i j, i ≠ 5 → j ≠ 5 → i ≠ j → 6 ≤ T.deg (w i) → T.deg (w j) ≤ 5) (h6 : ∀ v, T.deg v ≤ 6) : False := by
  obtain ⟨-, wn, r1, r2, r3, r4, r5, r0, x1, x2, x3, x4, x5⟩ := One.facts h o hU
  have rn : ∀ i j : ZMod 6, i ≠ j → r i ≠ r j := fun i j h e => h (o.ring.cyc.inj e)
  have wr := h.wr o.ring
  have low : ∀ i, i ≠ 1 → i ≠ 5 → 5 ≤ T.deg (w i) := fun i h1 h5 =>
    h.lows3 (a := r 0) (b := w 1) (wr _ _).symm (wr _ _).symm (wn 1 i (by decide) h5 h1.symm) o.l0 l1
  have a : T.Tri (w 1) (w 2) (w 0) := close4 l1 (a := w 0) (b := r 1) (c := r 2) (d := w 2)
    (by perm x1) (by perm r1) (by perm x2) (wr _ _) (wr _ _).symm
  have p1 : T.Tri (w 0) (w 2) (w 1) := by perm a
  have p2 : T.Tri (w 0) (w 1) (r 1) := by perm x1
  have p3 : T.Tri (w 0) (r 1) (r 0) := by perm r0
  have p4 : T.Tri (w 0) (r 0) (r 5) := by perm r5
  have p5 : T.Tri (w 0) (r 5) (w 4) := by perm x5
  have g0 := low 0 (by decide) (by decide)
  have g0' := h6 (w 0)
  have d : T.deg (w 0) = 5 ∨ T.deg (w 0) = 6 := by omega
  rcases d with d | d
  · have q := close5 d p1 p2 p3 p4 (wr _ _) (wr _ _) (rn _ _ (by decide))
    have := p4.swap.last (d := w 4) p5 (wr _ _).symm q (wr _ _)
    exact wn 2 4 (by decide) (by decide) (by decide) this
  · have q := close6 d p1 p2 p3 p4 p5 (wr _ _) (wr _ _) (rn _ _ (by decide)) (wr _ _).symm
    have d2 : T.deg (w 2) = 5 := by
      have := hh 0 2 (by decide) (by decide) (by decide) (by omega)
      have := low 2 (by decide) (by decide); omega
    have q2 : T.Tri (w 2) (w 3) (w 0) := close5 d2 (a := w 0) (b := w 1) (c := r 2) (d := r 3) (e := w 3)
      (by perm a) (by perm x2) (by perm r2) (by perm x3) (wr _ _) (wr _ _) (wr _ _).symm
    rcases Tri.three_ne (v := w 0) (x := w 2) (p := w 1) (q := w 4) (s := w 3) p1 (by perm q) (by perm q2) with e | e | e
    · exact wn 1 4 (by decide) (by decide) (by decide) e
    · exact wn 1 3 (by decide) (by decide) (by decide) e
    · exact wn 4 3 (by decide) (by decide) (by decide) e

/-- "The low ear is `S_k` with `k = 2` or `3`": if it is `w 2`, the vertex `w 1` is high and sees it. -/
theorem One.w2 (o : One T U r w) (hU : 6 ≤ T.deg U) (l2 : T.deg (w 2) = 4)
    (hh : ∀ i j, i ≠ 5 → j ≠ 5 → i ≠ j → 6 ≤ T.deg (w i) → T.deg (w j) ≤ 5) (h6 : ∀ v, T.deg v ≤ 6) :
    6 ≤ T.deg (w 1) ∧ T.Adj (w 1) (w 2) := by
  obtain ⟨w5, wn, r1, r2, r3, r4, r5, r0, x1, x2, x3, x4, x5⟩ := One.facts h o hU
  have rn : ∀ i j : ZMod 6, i ≠ j → r i ≠ r j := fun i j h e => h (o.ring.cyc.inj e)
  have wr := h.wr o.ring
  have low : ∀ i, i ≠ 2 → i ≠ 5 → 5 ≤ T.deg (w i) := fun i h1 h5 =>
    h.lows3 (a := r 0) (b := w 2) (wr _ _).symm (wr _ _).symm (wn 2 i (by decide) h5 h1.symm) o.l0 l2
  have a : T.Tri (w 2) (w 3) (w 1) := close4 l2 (a := w 1) (b := r 2) (c := r 3) (d := w 3)
    (by perm x2) (by perm r2) (by perm x3) (wr _ _) (wr _ _).symm
  have g0 := low 0 (by decide) (by decide)
  have g0' := h6 (w 0)
  have d : T.deg (w 0) = 5 ∨ T.deg (w 0) = 6 := by omega
  rcases d with d | d
  swap
  · exfalso
    have d1 : T.deg (w 1) = 5 := by
      have := hh 0 1 (by decide) (by decide) (by decide) (by omega)
      have := low 1 (by decide) (by decide); omega
    have d3 : T.deg (w 3) = 5 := by
      have := hh 0 3 (by decide) (by decide) (by decide) (by omega)
      have := low 3 (by decide) (by decide); omega
    have q1 : T.Tri (w 1) (w 0) (w 3) := close5 d1 (a := w 3) (b := w 2) (c := r 2) (d := r 1) (e := w 0)
      (by perm a) (by perm x2) (by perm r1) (by perm x1) (wr _ _) (wr _ _) (wr _ _).symm
    have q3 : T.Tri (w 3) (w 4) (w 1) := close5 d3 (a := w 1) (b := w 2) (c := r 3) (d := r 4) (e := w 4)
      (by perm a) (by perm x3) (by perm r3) (by perm x4) (wr _ _) (wr _ _) (wr _ _).symm
    rcases Tri.three_ne (v := w 1) (x := w 3) (p := w 2) (q := w 0) (s := w 4) (by perm a) (by perm q1) (by perm q3) with e | e | e
    · exact wn 2 0 (by decide) (by decide) (by decide) e
    · exact wn 2 4 (by decide) (by decide) (by decide) e
    · exact wn 0 4 (by decide) (by decide) (by decide) e
  have m : T.Tri (w 0) (w 4) (w 1) := close5 d (a := w 1) (b := r 1) (c := r 0) (d := r 5) (e := w 4)
    (by perm x1) (by perm r0) (by perm r5) (by perm x5) (wr _ _) (rn _ _ (by decide)) (wr _ _).symm
  have p1 : T.Tri (w 1) (w 3) (w 2) := by perm a
  have p2 : T.Tri (w 1) (w 2) (r 2) := by perm x2
  have p3 : T.Tri (w 1) (r 2) (r 1) := by perm r1
  have p4 : T.Tri (w 1) (r 1) (w 0) := by perm x1
  have p5 : T.Tri (w 1) (w 0) (w 4) := by perm m
  have g1 := low 1 (by decide) (by decide)
  have g1' := h6 (w 1)
  have d1 : T.deg (w 1) = 5 ∨ T.deg (w 1) = 6 := by omega
  rcases d1 with d1 | d1
  · exfalso
    have q := close5 d1 p1 p2 p3 p4 (wr _ _) (wr _ _) (wr _ _).symm
    have := p4.swap.last (d := w 4) p5 (wr _ _).symm q (wr _ _)
    exact wn 3 4 (by decide) (by decide) (by decide) this
  · exact ⟨d1.ge, p2.adj⟩

end Twelve
end SphereTri
end KeplerHand
