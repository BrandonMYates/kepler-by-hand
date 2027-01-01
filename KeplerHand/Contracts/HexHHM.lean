module

public import KeplerHand.Contracts.Trig

/-! Chapter 8, the `HHM` face of (R2), Sections 3, 5 and 6 (parts Ch8B, Ch8D).

Corners `M, H, H'` with lifts `a, b, c`. The dots are `t` (edge `HH'`, opposite `M`),
`X` (edge `MH`, opposite `H'`) and `Y` (edge `MH'`, opposite `H`). So the lifts `b, c` belong to
the edges of dots `X, Y`, as in Section 5. The score is (R2) with `Σ Wᵢ αᵢ` rewritten as
`Σ (Wⱼ + W_k) bᵢ` (`sum_weights` in `Contracts/Circle.lean`): then `K - C = min (K, λ (1+t)^m)`. -/

@[expose] public section

namespace KeplerHand.HexHHM

noncomputable def KHH (b c : ℝ) : ℝ := 2.92 + 0.26 * (b + c)
/-- `b` is the lift of `H`, `a` that of `M` -/
noncomputable def KHM (b a : ℝ) : ℝ := 2.44 + 0.26 * b + 0.72 * a
noncomputable def lamHM (b a : ℝ) : ℝ := 2.25 + 0.25 * b + 0.45 * a
/-- `K - C` on `HH` -/
noncomputable def FHH (b c t : ℝ) : ℝ := min (KHH b c) (2.66 * (1 + t) ^ (1 / 4 : ℝ))
/-- `K - C` on `HM` -/
noncomputable def FHM (b a t : ℝ) : ℝ := min (KHM b a) (lamHM b a * (1 + t) ^ (1 / 3 : ℝ))

/-- the part of the score not depending on the dots -/
noncomputable def base (a b c : ℝ) : ℝ :=
  a + 0.875 * (b + c) - ((0.98 + 0.72 * a) + (1.46 + 0.26 * b) + (1.46 + 0.26 * c)) * Astar
    + 0.325 * contact (1 + b) (1 + c) - 0.589 * contact (1 + b) (1 + a)
    - 0.589 * contact (1 + c) (1 + a)

/-- (R2) for `HHM`. -/
noncomputable def score (a b c t X Y : ℝ) : ℝ :=
  base a b c + (FHH b c t * sgnAng t X Y - 0.325 * t)
    + (FHM b a X * sgnAng X Y t + 0.589 * X) + (FHM c a Y * sgnAng Y t X + 0.589 * Y)

structure Lifts (a b c : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  sum : a + b + c ≤ 0.26

/-- the closed set of dots at fixed lifts -/
structure Feas (a b c t X Y : ℝ) : Prop where
  ht : t ≤ contact (1 + b) (1 + c)
  hX : X ≤ contact (1 + b) (1 + a)
  hY : Y ≤ contact (1 + c) (1 + a)
  height : HeightGe 0.63 t X Y

/-- a minimum of the score over the dots, at fixed lifts -/
def IsMin (a b c t X Y : ℝ) : Prop := Feas a b c t X Y ∧
  ∀ t' X' Y', Feas a b c t' X' Y' → score a b c t X Y ≤ score a b c t' X' Y'

/-- the edge `HM` is on the branch with the power -/
def Active (b a X : ℝ) : Prop := lamHM b a * (1 + X) ^ (1 / 3 : ℝ) ≤ KHM b a

/-- Section 3: at a minimum `HH` is a contact or both `HM` edges are. -/
def Section3 : Prop := ∀ a b c t X Y, Lifts a b c → IsMin a b c t X Y →
  t = contact (1 + b) (1 + c) ∨ (X = contact (1 + b) (1 + a) ∧ Y = contact (1 + c) (1 + a))

/-- Section 4 (part Ch8C): with `HH` a contact and both `HM` edges free, both are active. -/
def Section4 : Prop := ∀ a b c t X Y, Lifts a b c → IsMin a b c t X Y →
  t = contact (1 + b) (1 + c) → X < contact (1 + b) (1 + a) → Y < contact (1 + c) (1 + a) →
  Active b a X ∧ Active c a Y

/-- Section 5: then the height is `.63`. -/
def Section5 : Prop := ∀ a b c t X Y, Lifts a b c → IsMin a b c t X Y →
  t = contact (1 + b) (1 + c) → X < contact (1 + b) (1 + a) → Y < contact (1 + c) (1 + a) →
  Active b a X → Active c a Y →
  2 * 0.63 ^ 2 * ((1 - t) * (1 - X) * (1 - Y)) = (1 - 0.63 ^ 2) * gramD t X Y

/-- Section 6: the score is nonnegative on the bottom section. -/
def Section6 : Prop := ∀ a b c t X Y, Lifts a b c → Feas a b c t X Y →
  t = contact (1 + b) (1 + c) → Active b a X → Active c a Y →
  2 * 0.63 ^ 2 * ((1 - t) * (1 - X) * (1 - Y)) = (1 - 0.63 ^ 2) * gramD t X Y →
  0 ≤ score a b c t X Y

/-- interchange of the two `H` corners -/
theorem score_swap (a b c t X Y : ℝ) : score a c b t Y X = score a b c t X Y := by
  unfold score base FHH KHH
  rw [sgnAng_swap t Y X, sgnAng_swap Y X t, sgnAng_swap X t Y, contact_comm (1 + c) (1 + b),
    add_comm c b]
  ring

theorem HeightGe_swap {h t X Y : ℝ} (H : HeightGe h t X Y) : HeightGe h t Y X := by
  obtain ⟨h1, h2⟩ := H
  refine ⟨by rw [gramD_swap]; exact h1, ?_⟩
  rw [gramD_swap]; linarith

theorem Feas.swap {a b c t X Y : ℝ} (H : Feas a b c t X Y) : Feas a c b t Y X :=
  ⟨by rw [contact_comm]; exact H.ht, H.hY, H.hX, HeightGe_swap H.height⟩

theorem IsMin.swap {a b c t X Y : ℝ} (H : IsMin a b c t X Y) : IsMin a c b t Y X :=
  ⟨H.1.swap, fun t' X' Y' h => by
    rw [score_swap, score_swap a b c t' Y' X']; exact (H.2 t' Y' X' h.swap)⟩

theorem Lifts.swap {a b c : ℝ} (H : Lifts a b c) : Lifts a c b :=
  ⟨H.ha, H.hc, H.hb, by linarith [H.sum]⟩

end KeplerHand.HexHHM
