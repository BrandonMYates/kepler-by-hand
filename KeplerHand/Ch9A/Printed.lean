module

public import KeplerHand.Ch9A.Lifts

/-! Chapter 9: printed numbers that the proof of `Score3` and of the summation uses only through
weaker inequalities. The table of Section 5, the constants of Section 4 in units of `10⁻⁹`, and the
excess `.00096673`. Nothing depends on this file. Added by the second reader. -/

@[expose] public section

namespace KeplerHand.Ch9.Printed
open Real

/-- `π₁, π₂, π₃`, rounded down in units of `10⁻⁵` (`piZ` is in units of `10⁻⁸`) -/
def pis (x y z : Lab) : ℤ × ℤ × ℤ := (piZ x y z / 1000, piZ y z x / 1000, piZ z x y / 1000)
theorem table_pi : pis .A .C .X = (69980, 9501, 29824) ∧ pis .A .B .C = (17535, 55156, 4496) ∧
    pis .A .B .E = (29668, 29494, 65055) ∧ pis .B .B .C = (32327, 32327, 7) ∧
    pis .B .D .E = (55345, 62768, 54974) ∧ pis .B .B .D = (11518, 11518, 7) ∧
    pis .D .D .E = (53618, 53618, 41755) := by decide +kernel

/-- `wᵢ - gᵢ` in units of `10⁻⁴`, and `wᵢ + .26 sᵢ` in units of `10⁻⁶` -/
def wg (x : Lab) : ℤ := vertZ x 0 - vertZ x 2
def ws (x : Lab) : ℤ := 100 * vertZ x 0 + 26 * vertZ x 1
def ell (x y z : Lab) : ℤ := min (wg x) (min (wg y) (wg z))
/-- the second least `wᵢ - gᵢ` -/
def bee (x y z : Lab) : ℤ := wg x + wg y + wg z - ell x y z - max (wg x) (max (wg y) (wg z))
def Wmx (x y z : Lab) : ℤ := max (ws x) (max (ws y) (ws z))
/-- `50ℓ - W` and `ℓ + .908 b - .527 W`, rounded down in units of `10⁻⁵` -/
def tests (x y z : Lab) : ℤ × ℤ := ((5000 * ell x y z - Wmx x y z) / 10,
  (100000 * ell x y z + 90800 * bee x y z - 527 * Wmx x y z) / 10000)
theorem table_tests : tests .A .C .X = (809910, 7099) ∧ tests .A .B .C = (2450854, 67728) ∧
    tests .A .B .E = (4279420, 107902) ∧ tests .B .B .C = (2450854, 67728) ∧
    tests .B .D .E = (4270890, 103407) ∧ tests .B .B .D = (4270890, 86909) ∧
    tests .D .D .E = (5179390, 132573) := by decide +kernel

/-- `Y_d = d A_* - 2π` -/
noncomputable def Yd (d : ℝ) : ℝ := d * Astar - 2 * π

/-- the left side of (4): `∑ (w Y_d + g G) - ∑ c_T`, with the counts `2,4,2,2,2,1` and `m_{ACX} = 4` -/
noncomputable def left4 : ℝ :=
  2 * (1.1009 * Yd 6) + 4 * (1.1956 * Yd 5 + 0.3103 * Ggap) + 2 * (0.5145 * Yd 5)
    + 2 * (1.5342 * Yd 5 + 0.3461 * Ggap) + 2 * (1.4708 * Yd 5 + 0.4038 * Ggap)
    + 0.1840 * Yd 4 - 4 * 0.0056
theorem left4_ge : 0.989304898 ≤ left4 := by
  have a1 := Astar_gt; have a2 := Astar_lt; have a3 := pi_gt; have a4 := pi_lt
  unfold left4 Yd Ggap; norm_num at *; linarith

/-- the prices at the corners of one vertex, counted with the multiplicities (1), unit `10⁻⁴`:
each sum over the faces is divided by the number of vertices of the letter -/
def prices : Lab → ℤ
  | .A => (4*6998 + 4*6113 + 4*5894) / 2
  | .B => (4*7649 + 4*7080 + 2*(2*5163) + 4*8176 + 2*(2*8628)) / 4
  | .C => (4*7647 + 4*8442 + 2*4975) / 2
  | .D => (4*7122 + 2*7437 + 2*(2*7532)) / 2
  | .E => (4*6842 + 4*7827 + 2*7369) / 2
  | .X => 4*7332
def dgr : Lab → ℝ
  | .A => 6 | .X => 4 | _ => 5
/-- `M_v = ∑ P - s Y_d + m G` -/
noncomputable def Mv (x : Lab) : ℝ :=
  prices x / 10000 - vertZ x 1 / 10000 * Yd (dgr x) + vertZ x 3 / 10000 * Ggap
theorem Mv_le : Mv .A ≤ 3.801000000 ∧ Mv .B ≤ 3.801300637 ∧ Mv .C ≤ 3.801037654 ∧
    Mv .D ≤ 3.801244852 ∧ Mv .E ≤ 3.801052561 ∧ Mv .X ≤ 3.801015337 := by
  have a1 := Astar_gt; have a2 := Astar_lt; have a3 := pi_gt; have a4 := pi_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Mv Yd Ggap <;>
    norm_num [prices, vertZ, dgr] at * <;> linarith
/-- the excess over `.26 max M_v` is greater than `.00096673` -/
theorem excess (x : Lab) : 0.00096673 < left4 - 0.26 * Mv x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Mv_le
  have := left4_ge
  cases x <;> norm_num at * <;> linarith

/-- Section 5: `(1+x+y)/(3+x+y) ≤ 1.26/3.26 < 1/2.58` -/
theorem quot {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 0.26) :
    (1 + s) / (3 + s) ≤ 1.26 / 3.26 ∧ (1.26 / 3.26 : ℝ) < 1 / 2.58 := by
  refine ⟨?_, by norm_num⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- Section 2: `(3+s)/(1+s/2)² > 2.5` for `0 ≤ s ≤ .26` -/
theorem contact_factor {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 0.26) : 2.5 < (3 + s) / (1 + s / 2) ^ 2 := by
  rw [lt_div_iff₀ (by positivity)]; nlinarith

end KeplerHand.Ch9.Printed
