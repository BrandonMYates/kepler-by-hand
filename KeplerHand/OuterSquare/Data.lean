module

public import KeplerHand.OuterSquare.Core
public import KeplerHand.Contracts.Square

/-! Chapter 15: the numbers of the 33 ordered faces and the passage of the test
`Good` from `ℚ` to `ℝ`. The test itself is made in `Paper.lean`. -/

@[expose] public section

namespace KeplerHand
namespace OuterSq
open Ch9

/-- a record of integers, in units of `10⁻⁴` -/
def SqP.scale (p : SqP ℚ) : SqP ℚ :=
  ⟨p.c/10000, p.P/10000, p.w1/10000, p.w2/10000, p.w3/10000, p.s1/10000, p.g1/10000, p.g2/10000,
    p.m1/10000, p.A1/10000, p.A2/10000, p.D1/10000, p.D2/10000, p.D3/10000, p.E1/10000, p.E2/10000,
    p.H1/10000, p.H2/10000, p.L2/10000, p.N/10000, p.s2/10000⟩
def SqP.toReal (p : SqP ℚ) : SqP ℝ :=
  ⟨p.c, p.P, p.w1, p.w2, p.w3, p.s1, p.g1, p.g2, p.m1, p.A1, p.A2, p.D1, p.D2, p.D3, p.E1, p.E2,
    p.H1, p.H2, p.L2, p.N, p.s2⟩

/-- `c, P₁, w₁, w₂, w₃, s₁, g₁, g₂, m₁, A₁, A₂, D₁, D₂, D₃, E₁, E₂, H₁, H₂, L₂, N₃₁, s₂` -/
def par : Lab → Lab → Lab → SqP ℚ
  | .A, .C, .X => ⟨56, 6998, 11009, 5145, 1840, 0, 0, 0, 0, 0, 8853, 0, 0, 4561, 0, 0, 0, 0, 0, -3500, 6678⟩
  | .A, .X, .C => ⟨56, 6998, 11009, 1840, 5145, 0, 0, 0, 0, 0, 12353, 0, 4561, 0, 0, 2132, 0, 326, 4090, 0, 6387⟩
  | .C, .A, .X => ⟨56, 7647, 5145, 11009, 1840, 6678, 0, 0, 0, 8853, 0, 0, 0, 4561, 0, 0, 0, 0, 0, 16532, 0⟩
  | .C, .X, .A => ⟨56, 7647, 5145, 1840, 11009, 6678, 0, 0, 0, 8853, 12353, 0, 4561, 0, 0, 2132, 0, 326, 4090, 0, 6387⟩
  | .X, .A, .C => ⟨56, 7332, 1840, 11009, 5145, 6387, 0, 0, 0, 12353, 0, 4561, 0, 0, 2132, 0, 326, 0, 0, 0, 0⟩
  | .X, .C, .A => ⟨56, 7332, 1840, 5145, 11009, 6387, 0, 0, 0, 12353, 8853, 4561, 0, 0, 2132, 0, 326, 0, 0, 0, 6678⟩
  | .A, .B, .C => ⟨0, 6113, 11009, 11956, 5145, 0, 0, 3103, 0, 390, 12353, 3873, -4561, 3831, -2499, -2132, -194, -326, -4090, 11316, 802⟩
  | .A, .C, .B => ⟨0, 6113, 11009, 5145, 11956, 0, 0, 0, 0, 390, 11813, 3873, 3831, -4561, -2499, 3328, -194, -1131, 4145, 3500, 6678⟩
  | .B, .A, .C => ⟨0, 7649, 11956, 11009, 5145, 802, 3103, 0, 9456, 12353, 390, -4561, 3873, 3831, -2132, -2499, -326, -194, 302, 12209, 0⟩
  | .B, .C, .A => ⟨0, 7649, 11956, 5145, 11009, 802, 3103, 0, 9456, 12353, 11813, -4561, 3831, 3873, -2132, 3328, -326, -1131, 4145, -3349, 6678⟩
  | .C, .A, .B => ⟨0, 8442, 5145, 11009, 11956, 6678, 0, 0, 0, 11813, 390, 3831, 3873, -4561, 3328, -2499, -1131, -194, 302, -16532, 0⟩
  | .C, .B, .A => ⟨0, 8442, 5145, 11956, 11009, 6678, 0, 3103, 0, 11813, 12353, 3831, -4561, 3873, 3328, -2132, -1131, -326, -4090, 4279, 802⟩
  | .A, .B, .E => ⟨0, 5894, 11009, 11956, 14708, 0, 0, 3103, 0, 3754, 7855, 2090, 0, -3831, 3279, 0, -1876, 0, 0, -11316, 802⟩
  | .A, .E, .B => ⟨0, 5894, 11009, 14708, 11956, 0, 0, 4038, 0, 3754, 11813, 2090, -3831, 0, 3279, -3328, -1876, 1131, -4145, 0, 0⟩
  | .B, .A, .E => ⟨0, 7080, 11956, 11009, 14708, 802, 3103, 0, 9456, 7855, 3754, 0, 2090, -3831, 0, 3279, 0, -1876, 2967, -12209, 0⟩
  | .B, .E, .A => ⟨0, 7080, 11956, 14708, 11009, 802, 3103, 4038, 9456, 7855, 11813, 0, -3831, 2090, 0, -3328, 0, 1131, -4145, 5055, 0⟩
  | .E, .A, .B => ⟨0, 6842, 14708, 11009, 11956, 0, 4038, 0, 10153, 11813, 3754, -3831, 2090, 0, -3328, 3279, 1131, -1876, 2967, 0, 0⟩
  | .E, .B, .A => ⟨0, 6842, 14708, 11956, 11009, 0, 4038, 3103, 10153, 11813, 7855, -3831, 0, 2090, -3328, 0, 1131, 0, 0, 2588, 802⟩
  | .B, .B, .C => ⟨0, 5163, 11956, 11956, 5145, 802, 3103, 3103, 9456, 390, 390, -3873, -3873, 5057, 2499, 2499, 194, 194, -302, 7298, 802⟩
  | .B, .C, .B => ⟨0, 5163, 11956, 5145, 11956, 802, 3103, 0, 9456, 390, 16913, -3873, 5057, -3873, 2499, 1880, 194, 57, 4954, 3349, 6678⟩
  | .C, .B, .B => ⟨0, 4975, 5145, 11956, 11956, 6678, 0, 3103, 0, 16913, 390, 5057, -3873, -3873, 1880, 2499, 57, 194, -302, -4279, 802⟩
  | .B, .D, .E => ⟨0, 8176, 11956, 15342, 14708, 802, 3103, 3461, 9456, 11747, 3754, 2066, -2090, -1764, 2458, -3279, -4196, 1876, -2967, -16905, 842⟩
  | .B, .E, .D => ⟨0, 8176, 11956, 14708, 15342, 802, 3103, 4038, 9456, 11747, 8095, 2066, -1764, -2090, 2458, -586, -4196, -1717, 4859, -5055, 0⟩
  | .D, .B, .E => ⟨0, 7122, 15342, 11956, 14708, 842, 3461, 3103, 9030, 3754, 11747, -2090, 2066, -1764, -3279, 2458, 1876, -4196, 2261, -1411, 802⟩
  | .D, .E, .B => ⟨0, 7122, 15342, 14708, 11956, 842, 3461, 4038, 9030, 3754, 8095, -2090, -1764, 2066, -3279, -586, 1876, -1717, 4859, 2090, 0⟩
  | .E, .B, .D => ⟨0, 7827, 14708, 11956, 15342, 0, 4038, 3103, 10153, 8095, 11747, -1764, 2066, -2090, -586, 2458, -1717, -4196, 2261, -2588, 802⟩
  | .E, .D, .B => ⟨0, 7827, 14708, 15342, 11956, 0, 4038, 3461, 10153, 8095, 3754, -1764, -2090, 2066, -586, -3279, -1717, 1876, -2967, 1802, 842⟩
  | .B, .B, .D => ⟨0, 8628, 11956, 11956, 15342, 802, 3103, 3103, 9456, 8095, 8095, 1764, 1764, -5057, 586, 586, 1717, 1717, -4859, -7298, 802⟩
  | .B, .D, .B => ⟨0, 8628, 11956, 15342, 11956, 802, 3103, 3461, 9456, 8095, 16913, 1764, -5057, 1764, 586, -1880, 1717, -57, -4954, 16905, 842⟩
  | .D, .B, .B => ⟨0, 7437, 15342, 11956, 11956, 842, 3461, 3103, 9030, 16913, 8095, -5057, 1764, 1764, -1880, 586, -57, 1717, -4859, 1411, 802⟩
  | .D, .D, .E => ⟨0, 7532, 15342, 15342, 14708, 842, 3461, 3461, 9030, 11747, 11747, -2066, -2066, 0, -2458, -2458, 4196, 4196, -2261, 0, 842⟩
  | .D, .E, .D => ⟨0, 7532, 15342, 14708, 15342, 842, 3461, 4038, 9030, 11747, 9728, -2066, 0, -2066, -2458, 0, 4196, 0, 0, -2090, 0⟩
  | .E, .D, .D => ⟨0, 7369, 14708, 15342, 15342, 0, 4038, 3461, 10153, 9728, 11747, 0, -2066, -2066, 0, -2458, 0, 4196, -2261, -1802, 842⟩
  | _, _, _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-! ### From `ℚ` to `ℝ` -/
theorem pos_cast (x : ℚ) : ((pos x : ℚ) : ℝ) = pos (x : ℝ) := by unfold pos; push_cast; rfl
theorem pick_cast (x y : ℚ) (i : ℕ) : ((pick x y i : ℚ) : ℝ) = pick (x : ℝ) y i := by
  unfold pick; split <;> simp
theorem mm_cast : ((mm : ℚ) : ℝ) = mm := by unfold mm; push_cast; rfl
theorem hh_cast : ((hh : ℚ) : ℝ) = hh := by unfold hh; push_cast; rfl
theorem Gp_cast : ((Gp : ℚ) : ℝ) = Gp := by unfold Gp; push_cast; rfl
theorem Q_cast (p : SqP ℚ) (b1 b3 u : ℚ) : ((Q p b1 b3 u : ℚ) : ℝ) = Q p.toReal b1 b3 u := by
  unfold Q SqP.toReal; push_cast [Gp_cast]; rfl
theorem Xone_cast (S L U V : ℚ) : ((Xone S L U V : ℚ) : ℝ) = Xone (S:ℝ) L U V := by
  unfold Xone; push_cast [mm_cast, pos_cast]; rfl
theorem Xtwo_cast (S H E U V : ℚ) : ((Xtwo S H E U V : ℚ) : ℝ) = Xtwo (S:ℝ) H E U V := by
  unfold Xtwo; push_cast [mm_cast, pos_cast]; rfl
theorem LL_cast (p : SqP ℚ) (u : ℚ) : ((LL p u : ℚ) : ℝ) = LL p.toReal u := by
  unfold LL SqP.toReal; push_cast [pos_cast]; rfl
theorem NN_cast (p : SqP ℚ) (u : ℚ) : ((NN p u : ℚ) : ℝ) = NN p.toReal u := by
  unfold NN SqP.toReal; push_cast [pos_cast]; rfl
theorem CC_cast (p : SqP ℚ) (u : ℚ) : ((CC p u : ℚ) : ℝ) = CC p.toReal u := by
  unfold CC SqP.toReal; push_cast; rfl
theorem Bsq_cast (p : SqP ℚ) (J I u s r : ℚ) :
    ((Bsq p J I u s r : ℚ) : ℝ) = Bsq p.toReal J I u s r := by
  unfold Bsq; push_cast [pos_cast, mm_cast, LL_cast, NN_cast, CC_cast]; rfl
theorem Z0_cast (p : SqP ℚ) (i j : ℕ) : ((Z0 p i j : ℚ) : ℝ) = Z0 p.toReal i j := by
  unfold Z0 Q0 X1_0 X2_0 M_0; push_cast [pick_cast, Q_cast, Xone_cast, Xtwo_cast, Bsq_cast, mm_cast]; rfl
theorem Zh_cast (p : SqP ℚ) (i j : ℕ) : ((Zh p i j : ℚ) : ℝ) = Zh p.toReal i j := by
  unfold Zh Qh X1_h X2_h M_h; push_cast [pick_cast, Q_cast, Xone_cast, Xtwo_cast, Bsq_cast, mm_cast, hh_cast]; rfl
theorem ee_cast (p : SqP ℚ) (i j : ℕ) : ((ee p i j : ℚ) : ℝ) = ee p.toReal i j := by
  unfold ee cost1 cost2; push_cast [mm_cast, hh_cast]; rfl

theorem Good.toReal {p : SqP ℚ} (h : Good p) : Good p.toReal := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hZ⟩ := h
  refine ⟨⟨Rat.cast_nonneg.2 h1, Rat.cast_nonneg.2 h2, Rat.cast_nonneg.2 h3, Rat.cast_nonneg.2 h4,
    Rat.cast_nonneg.2 h5, Rat.cast_nonneg.2 h6, ?_, ?_,
    Rat.cast_nonneg.2 h9⟩, fun i hi j hj => ?_⟩
  · have := (Rat.cast_le (K := ℝ)).2 h7
    push_cast [hh_cast] at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 h8
    push_cast at this; exact this
  · obtain ⟨a, b, c⟩ := hZ i hi j hj
    rw [← Z0_cast, ← Zh_cast, ← ee_cast]
    exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c⟩

/-- `p` holds the numbers of `F` which enter the outer square, and the credits have the sign
used in the reduction. -/
structure Match (F : Face) (p : SqP ℝ) : Prop where
  c : F.c = p.c
  P : F.P 0 = p.P
  w1 : F.w 0 = p.w1
  w2 : F.w 1 = p.w2
  w3 : F.w 2 = p.w3
  s1 : F.s 0 = p.s1
  g1 : F.g 0 = p.g1
  g2 : F.g 1 = p.g2
  m1 : F.m 0 = p.m1
  A1 : F.A 0 = p.A1
  A2 : F.A 1 = p.A2
  D1 : F.D 0 = p.D1
  D2 : F.D 1 = p.D2
  D3 : F.D 2 = p.D3
  E1 : F.E 0 = p.E1
  E2 : F.E 1 = p.E2
  H1 : F.H 0 = p.H1
  H2 : F.H 1 = p.H2
  L2 : F.L 1 = p.L2
  N : F.N₁ 2 = p.N
  s2 : F.s 1 = p.s2
  m0 : 0 ≤ F.m 0
  g0 : F.m 0 * 0.26 ≤ F.g 0
  g1' : 0 ≤ F.g 1

end OuterSq
end KeplerHand
