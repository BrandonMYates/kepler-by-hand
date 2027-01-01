module

public import KeplerHand.Strip.Bern

/-! Chapter 16: expressions for the quadratic test. `E.x, E.z` stand for `s = x - k` and `u`. -/

@[expose] public section

namespace KeplerHand.Strip
open StripBern
namespace P
def q (r : ℚ) : E := E.c r
def s : E := E.x
def u : E := E.z
def x : E := q (5/54) + s
def p : E := q (71/100) - q (94/100) * x + q (1/2) * (q (26/100) - u)
def qq : E := q (664/1000) - q (276/1000) * x + (q (531/1000) - q (3/4) * x) * (q (26/100) - u)
/-- interpolation of the edge table, linear in `u` and then in `s` on `[s₀,s₁]` -/
def bil (s₀ s₁ a₀ a₁ b₀ b₁ : ℚ) : E :=
  let z := q (1 / (s₁ - s₀)) * (s - q s₀)
  let w := q (100/26) * u
  (q 1 - z) * ((q 1 - w) * q a₀ + w * q b₀) + z * ((q 1 - w) * q a₁ + w * q b₁)
end P
macro "pgoal" : tactic => `(tactic| simp only [P.q, P.s, P.u, P.x, P.p, P.qq, P.bil, E.val_add, E.val_sub,
  E.val_mul, E.val_sq, E.val_c, E.val_x, E.val_z])
/-- the edge table on its two intervals -/
def Bt0 : E := P.bil 0 (19/100) (1707/1000) (817/1000) (1452/1000) (528/1000)
def Bt1 : E := P.bil (19/100) (615/1000) (817/1000) (-121/1000) (528/1000) (-412/1000)
end KeplerHand.Strip
