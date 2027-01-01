module

public import KeplerHand.Ch4B.TwelveMain
public import KeplerHand.Ch4B.FarSide
public import KeplerHand.Contracts.Ch4A
public import KeplerHand.Ch4B.Good
public import KeplerHand.Tri.Delete

/-! Chapter 4, "One degree-three vertex `T` and one degree-four `X`": delete `T` (here `t`), whose
neighbors are `a, b, c`, and look at the triangulation `T'` on twelve vertices. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
open Finset

theorem LowPair.symm {n : ℕ} {T : SphereTri n} {a b c p s q : Fin n} (L : T.LowPair b c a p s q) :
    T.LowPair c b a p q s :=
  ⟨L.bca.rot.swap, L.bcp.rot.swap, L.caq, L.cqp, L.bas, L.bsp, L.ap, L.qb, L.sc⟩

/-- Case `r = 2`: no edge has the low vertices `b` and `X` as its opposites. -/
theorem LowPair.no_far {T : SphereTri 12} {a b c p s q X x y : Fin 12}
    (L : T.LowPair b c a p s q) (hb : T.deg b = 4)
    (hX : ¬ T.Tri X a s ∧ ¬ T.Tri X s p ∧ ¬ T.Tri X p q ∧ ¬ T.Tri X q a)
    (hxc : x ≠ c) (hyc : y ≠ c) (h : T.Tri b x y) (h' : T.Tri X x y) : False := by
  obtain ⟨r, hr, h0, h1⟩ := exists_cyc hb L.bca
  have f1 := hr.face 1; have f3 := hr.face 3
  rw [show (1 + 1 : ZMod 4) = 2 from rfl, h1] at f1
  rw [show (3 + 1 : ZMod 4) = 0 from rfl, h0] at f3
  have e2 : r 2 = s := by
    refine L.bca.swap.last L.bas (fun e => L.sc e.symm) f1 fun e => ?_
    rw [← h0] at e; exact absurd (hr.inj e) (by decide)
  have e3 : r 3 = p := by
    refine L.bca.last L.bcp L.ap f3.swap fun e => ?_
    rw [← h1] at e; exact absurd (hr.inj e) (by decide)
  have key : ∀ i, r i = c ∨ r (i + 1) = c ∨ ¬ T.Tri X (r i) (r (i + 1)) := by
    intro i
    fin_cases i
    · exact .inl h0
    · right; right
      change ¬ T.Tri X (r 1) (r 2)
      rw [h1, e2]; exact hX.1
    · right; right
      change ¬ T.Tri X (r 2) (r 3)
      rw [e2, e3]; exact hX.2.1
    · right; left; exact h0
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hr.all x y h
  · rcases key i with k | k | k
    exacts [hxc k, hyc k, k h']
  · rcases key i with k | k | k
    exacts [hyc k, hxc k, k h'.swap]

/-- Case `r = 2`: the vertices other than the three low ones are supported. -/
theorem Flag.off_lows {T : SphereTri 12} (hF : T.Flag) {b c X : Fin 12} (hbc : T.Adj b c)
    (hb : T.deg b = 4) (hc : T.deg c = 4) (hXb : X ≠ b) (hXc : X ≠ c) (hX : T.deg X = 4)
    (h5 : ∀ v, v ≠ b → v ≠ c → v ≠ X → 5 ≤ T.deg v) {x y : Fin 12} (hxy : T.Adj x y)
    (hx : x ≠ b ∧ x ≠ c ∧ x ≠ X) (hy : y ≠ b ∧ y ≠ c ∧ y ≠ X) :
    ∃ z, T.Tri x y z ∧ z ≠ b ∧ z ≠ c ∧ z ≠ X := by
  obtain ⟨a, p, s, q, L⟩ := hF.exists_low_pair hbc hb hc
  have fl := L.far_low hF hXb hXc hX h5
  have fl' : ¬ T.Tri X a q ∧ ¬ T.Tri X q p ∧ ¬ T.Tri X p s ∧ ¬ T.Tri X s a :=
    ⟨fun h => fl.2.2.2 h.swap, fun h => fl.2.2.1 h.swap, fun h => fl.2.1 h.swap, fun h => fl.1 h.swap⟩
  have nb : T.Tri x y b → T.Tri x y X → False := fun h h' =>
    L.no_far hb fl hx.2.1 hy.2.1 h.rot.rot h'.rot.rot
  have nc : T.Tri x y c → T.Tri x y X → False := fun h h' =>
    L.symm.no_far hc fl' hx.1 hy.1 h.rot.rot h'.rot.rot
  have nbc : T.Tri x y b → T.Tri x y c → False := fun h h' => by
    have h1 := hF b c x hbc h'.rot.rot.adj h.rot.rot.adj
    have h2 := hF b c y hbc h'.rot.rot.swap.adj h.rot.rot.swap.adj
    have n := L.nap hF
    rcases L.bca.two L.bcp L.ap h1 with rfl | rfl <;> rcases L.bca.two L.bcp L.ap h2 with rfl | rfl
    exacts [hxy.ne rfl, n hxy, n hxy.symm, hxy.ne rfl]
  obtain ⟨z, hz⟩ := hxy.tri
  obtain ⟨w, hwz, hw, -⟩ := hz.other
  by_contra hc
  push Not at hc
  have cz := hc z hz
  have cw := hc w hw
  by_cases z1 : z = b
  · subst z1
    by_cases w2 : w = c
    · subst w2; exact nbc hz hw
    · obtain rfl := cw hwz w2; exact nb hz hw
  by_cases z2 : z = c
  · subst z2
    by_cases w1 : w = b
    · subst w1; exact nbc hw hz
    · obtain rfl := cw w1 hwz; exact nc hz hw
  obtain rfl := cz z1 z2
  by_cases w1 : w = b
  · subst w1; exact nb hw hz
  by_cases w2 : w = c
  · subst w2; exact nc hw hz
  exact hwz (cw w1 w2)

end SphereTri
end KeplerHand
