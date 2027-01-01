module

public import KeplerHand.Graph.Count
public import KeplerHand.Ch4A.Link

/-! Triangulations without separating triangles. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {n : ℕ}

/-- Three pairwise adjacent vertices always form a face. -/
def Flag (T : SphereTri n) : Prop := ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c → T.Tri a b c

/-- Every separating triangle cuts off one vertex of degree three ("Small disks", Chapter 4). -/
def SepThree (T : SphereTri n) : Prop := ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c →
  T.Tri a b c ∨ ∃ t, T.deg t = 3 ∧ T.Adj t a ∧ T.Adj t b ∧ T.Adj t c

theorem SepThree.flag {T : SphereTri n} (h : T.SepThree) (h3 : ∀ v, T.deg v ≠ 3) : T.Flag :=
  fun a b c h1 h2 h3' => (h a b c h1 h2 h3').resolve_right fun ⟨t, ht, _⟩ => h3 t ht

end SphereTri
end KeplerHand
