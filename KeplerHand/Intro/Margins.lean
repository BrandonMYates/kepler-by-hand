module

public import KeplerHand.Ch9A.Sum
public import KeplerHand.Ch9A.Printed
public import KeplerHand.Ch9Short.Hand
public import KeplerHand.Ch2C.Table
public import KeplerHand.VolSector.LemmaPts
public import KeplerHand.VolLong.CornersA22
public import KeplerHand.HarmonicPrinted

/-! The last display of Section 21, and the margins quoted in Section 25 ("Discussion").
Nothing later depends on this file. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Margins

/-! ### Section 21 -/

/-- "`v_i·v_j ≤ c(1+u_i,1+u_j) ≤ .5+(u_i+u_j)/2 ≤ .63`" for thirteen points with `U ≤ .26` -/
theorem dots {n : ℕ} {p : Fin n → V3} (hp : IsLocal p) (hU : U p ≤ 0.26) {i j : Fin n} (h : i ≠ j) :
    dot p i j ≤ contact (1 + lift p i) (1 + lift p j) ∧
    contact (1 + lift p i) (1 + lift p j) ≤ 0.5 + (lift p i + lift p j) / 2 ∧
    0.5 + (lift p i + lift p j) / 2 ≤ 0.63 := by
  have l : ∀ i, 0 ≤ lift p i := fun i => sub_nonneg.2 (hp.one_le i)
  have pos : ∀ i, 0 < ‖p i‖ := fun i => by linarith [hp.one_le i]
  have hn : ∀ i, ‖dir p i‖ = 1 := fun i => by
    rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (pos i).ne']
  have e : ∀ i, p i = (1 + lift p i) • dir p i := fun i => by
    rw [dir, smul_smul, lift, add_sub_cancel, mul_inv_cancel₀ (pos i).ne', one_smul]
  refine ⟨?_, ?_, ?_⟩
  · refine (HarmonicPrinted.sep_iff_le_contact _ _ (hn i) (hn j) _ _ (by linarith [l i])
      (by linarith [l j])).1 ?_
    rw [← e, ← e]; exact hp.sep i j h
  · rw [HarmonicPrinted.contact_expansion (by linarith [l i]) (by linarith [l j])]
    have := l i; have := l j
    have : 0 ≤ (3 + lift p i + lift p j) / (2 * (1 + lift p i) * (1 + lift p j)) *
      (lift p i * lift p j) := by positivity
    linarith
  · have : lift p i + lift p j ≤ U p := by
      rw [U, ← Finset.sum_pair h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => l k
    linarith

/-- "the strict lower dot bound `2(.63)² - 1 = -.2062`" -/
theorem lower_dot : 2 * (0.63 : ℝ) ^ 2 - 1 = -0.2062 := by norm_num
/-- "`3.801300637(.26) = .98833816562`" -/
theorem product : (3.801300637 : ℝ) * 0.26 = 0.98833816562 := by norm_num

open Ch9.Printed in
/-- every `M_v` is at most `3.801300637` -/
theorem Mv_max (x : Ch9.Lab) : Mv x ≤ 3.801300637 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Mv_le
  cases x <;> norm_num at * <;> linarith

open Ch9.Printed in
/-- "`.989304898 ≤ ∑ M_v u_v ≤ 3.801300637 U ≤ 3.801300637(.26) = .98833816562`. This contradiction
excludes the last graph": from (9.4), the sum of the 22 scores. -/
theorem last_display {n : ℕ} (l : Fin n → Ch9.Lab) (u : Fin n → ℝ) (hu : ∀ v, 0 ≤ u v)
    (hU : ∑ v, u v ≤ 0.26) :
    ∑ v, Mv (l v) * u v ≤ 3.801300637 * ∑ v, u v ∧
    3.801300637 * ∑ v, u v ≤ 3.801300637 * 0.26 ∧
    ¬ left4 ≤ ∑ v, Mv (l v) * u v := by
  have a : ∑ v, Mv (l v) * u v ≤ 3.801300637 * ∑ v, u v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (Mv_max _) (hu v)
  have b : 3.801300637 * ∑ v, u v ≤ 3.801300637 * 0.26 :=
    mul_le_mul_of_nonneg_left hU (by norm_num)
  refine ⟨a, b, fun h => ?_⟩
  have := left4_ge
  rw [product] at b
  linarith

/-! ### Section 25 -/

/-- "Fifteen or more neighbors leave `.009` below twelve." -/
theorem fifteen (h15 : HarmonicBound) {n : ℕ} (hn : 15 ≤ n) (p : Fin n → V3) (hp : IsLocal p) :
    0.009 < 12 - ((n : ℝ) - U p / 0.26) := by
  have := h15 n p hn hp; linarith

open Ch2.Lab in
/-- "On fourteen vertices the triangle inequality holds with least entry `.000034` in the table":
`34` millionths is an entry (row 4, `m = 0`, `L ≤ 0`) … -/
theorem fourteen_entry : Ch2C.tab false L H H 0 = 34 := rfl
/-- … and no entry of the table is smaller. -/
theorem fourteen_least {i j k : Ch2.Lab} (hr : Ch2.Row i j k) (posL : Bool) {m : ℕ} (hm : m ≤ 2) :
    34 ≤ Ch2C.tab posL i j k m :=
  Ch2C.row_elim (P := fun i j k => 34 ≤ Ch2C.tab posL i j k m)
    (by cases posL <;> interval_cases m <;> decide) (by cases posL <;> interval_cases m <;> decide)
    (by cases posL <;> interval_cases m <;> decide) (by cases posL <;> interval_cases m <;> decide)
    (by cases posL <;> interval_cases m <;> decide) (by cases posL <;> interval_cases m <;> decide)
    (by cases posL <;> interval_cases m <;> decide) (by cases posL <;> interval_cases m <;> decide) hr

/-- "the global contradiction … has a margin of `.00096`" -/
theorem thirteen_margin : (0.00096 : ℝ) < 0.989304898 - 3.801300637 * 0.26 := by norm_num

open Ch9 Short in
/-- "the closest single entry, for the triangle `BBD` with three short sides, is `10⁻⁷`": in the
table of minima (rows 1, 3, 4, in units of `10⁻⁷`) the entry of `BBD` in row 3 is `1` and all others
are at least `6`. That the entries are the minima is `Short.minTable`; the exact fractions printed for
this entry are `Short.closest`. -/
theorem closest_entry : ((.B, .B, .D), (502, 199, 1, 7938)) ∈ faceMin ∧
    ∀ f ∈ faceMin, 6 ≤ f.2.2.1 ∧ 6 ≤ f.2.2.2.2 ∧ (f.1 ≠ (.B, .B, .D) → 6 ≤ f.2.2.2.1) := by
  decide +kernel

/-- "`2·10⁻⁶`, for tetrahedra with five contacts and a sixth edge of length `2.6508`" -/
theorem five_contacts : 0.000002 < Vol.G₀ 2 2.6508 := Vol.Printed.g_2v

/-- "and for tetrahedra with two long edges of length `2.52`" -/
theorem two_long : 0.000002 < Vol.Long.lowA2 0.0138 (Vol.Long.ptA2 (2.52 ^ 2) (2.52 ^ 2)) := Vol.Long.cA2G_PP

end KeplerHand.Margins
