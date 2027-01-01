module

public import KeplerHand.Ch2C.TableA
public import KeplerHand.Ch2C.TableB
public import KeplerHand.Ch2C.TableC
public import KeplerHand.Ch2C.TableD

/-! Chapter 2, section 8: the printed table of minima of (21), (22), and the conclusion `F ≥ 0`. -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

/-- the printed table, in millionths; the last argument is the number `m` of nonzero draws,
the first is `true` for `L ≥ 0` -/
def tab : Bool → Lab → Lab → Lab → ℕ → ℤ
  | false, L, L, L, 0 => 19606
  | false, L, L, L, 1 => 50976
  | false, L, L, L, 2 => 57170
  | true, L, L, L, 0 => 98992
  | true, L, L, L, 1 => 93003
  | true, L, L, L, 2 => 41055
  | false, H, L, L, 0 => 3098
  | false, H, L, L, 1 => 48834
  | false, H, L, L, 2 => 94571
  | true, H, L, L, 0 => 141675
  | true, H, L, L, 1 => 162285
  | true, H, L, L, 2 => 182896
  | false, L, H, L, 0 => 19169
  | false, L, H, L, 1 => 2144
  | false, L, H, L, 2 => 3447
  | true, L, H, L, 0 => 49077
  | true, L, H, L, 1 => 29975
  | true, L, H, L, 2 => 3784
  | false, H, H, L, 0 => 12558
  | false, H, H, L, 1 => 32374
  | false, H, H, L, 2 => 74497
  | true, H, H, L, 0 => 108401
  | true, H, H, L, 1 => 146021
  | true, H, H, L, 2 => 186179
  | false, L, H, H, 0 => 34
  | false, L, H, H, 1 => 2324
  | false, L, H, H, 2 => 3157
  | true, L, H, H, 0 => 121
  | true, L, H, H, 1 => 2374
  | true, L, H, H, 2 => 1317
  | false, H, H, H, 0 => 293
  | false, H, H, H, 1 => 20522
  | false, H, H, H, 2 => 40540
  | true, H, H, H, 0 => 51727
  | true, H, H, H, 1 => 101744
  | true, H, H, H, 2 => 151055
  | false, F, L, L, 0 => 60913
  | false, F, L, L, 1 => 139764
  | false, F, L, L, 2 => 218615
  | true, F, L, L, 0 => 307094
  | true, F, L, L, 1 => 360819
  | true, F, L, L, 2 => 414544
  | false, L, F, L, 0 => 92
  | false, L, F, L, 1 => 462
  | false, L, F, L, 2 => 2574
  | true, L, F, L, 0 => 1563
  | true, L, F, L, 1 => 604
  | true, L, F, L, 2 => 4173
  | _, _, _, _, _ => 0

/-- **The table**: every entry is the minimum of the quadratic of (21), (22) on `[0, D₀] × I`,
rounded down in millionths. -/
theorem table {i j k : Lab} (hr : Row i j k) (posL : Bool) (m : ℕ) (hm : m ≤ 2) :
    TabMin posL i j k m (tab posL i j k m) := by
  refine row_elim (P := fun i j k => TabMin posL i j k m (tab posL i j k m))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr <;> cases posL <;> interval_cases m
  · exact LLL_n_t0
  · exact LLL_n_t1
  · exact LLL_n_t2
  · exact LLL_p_t0
  · exact LLL_p_t1
  · exact LLL_p_t2
  · exact HLL_n_t0
  · exact HLL_n_t1
  · exact HLL_n_t2
  · exact HLL_p_t0
  · exact HLL_p_t1
  · exact HLL_p_t2
  · exact LHL_n_t0
  · exact LHL_n_t1
  · exact LHL_n_t2
  · exact LHL_p_t0
  · exact LHL_p_t1
  · exact LHL_p_t2
  · exact HHL_n_t0
  · exact HHL_n_t1
  · exact HHL_n_t2
  · exact HHL_p_t0
  · exact HHL_p_t1
  · exact HHL_p_t2
  · exact LHH_n_t0
  · exact LHH_n_t1
  · exact LHH_n_t2
  · exact LHH_p_t0
  · exact LHH_p_t1
  · exact LHH_p_t2
  · exact HHH_n_t0
  · exact HHH_n_t1
  · exact HHH_n_t2
  · exact HHH_p_t0
  · exact HHH_p_t1
  · exact HHH_p_t2
  · exact FLL_n_t0
  · exact FLL_n_t1
  · exact FLL_n_t2
  · exact FLL_p_t0
  · exact FLL_p_t1
  · exact FLL_p_t2
  · exact LFL_n_t0
  · exact LFL_n_t1
  · exact LFL_n_t2
  · exact LFL_p_t0
  · exact LFL_p_t1
  · exact LFL_p_t2

lemma tab_nonneg (posL : Bool) (i j k : Lab) (m : ℕ) : 0 ≤ tab posL i j k m := by
  unfold tab; split <;> norm_num

lemma outcome_nonneg {i j k : Lab} (hr : Row i j k) (posL : Bool) {a D : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 0.26) (h0 : Llo posL j k ≤ D) (h1 : D ≤ Lhi posL) (m : ℕ) (hm : m ≤ 2) :
    0 ≤ outcome posL i j k m a D := by
  obtain ⟨v, _, _, _, _, _, _, _, hv, hf⟩ := table hr posL m hm
  have h2 : 0 ≤ ⌊v * 10 ^ 6⌋ := hf ▸ tab_nonneg posL i j k m
  have h3 : 0 ≤ v * 10 ^ 6 := Int.floor_nonneg.1 h2
  have h4 : 0 ≤ v := by linarith
  exact (h4.trans (hv a D ha ha1 h0 h1)).trans (quad_le hr posL m ha ha1 h0 h1)

/-- `F ≥ 0`, from (21), (22) and the table -/
theorem F17_nonneg {i j k : Lab} (hr : Row i j k) (posL : Bool) {a b c D : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 0.26) (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26)
    (hz : a + (b+c)/2 ≤ 0.39) (hD : Llo posL j k ≤ D) (hD1 : D ≤ Lhi posL) :
    0 ≤ F17 posL i j k a b c D := by
  refine le_trans ?_ (eq21 hr posL ha ha1 hb hb1 hc hc1 hz hD hD1)
  have t := fun m hm => outcome_nonneg hr posL ha ha1 hD hD1 m hm
  have d0 : (0:ℝ) < D0 := by norm_num [D0]
  have b0 : 0 ≤ b / D0 := by positivity
  have c0 : 0 ≤ c / D0 := by positivity
  have b1 : 0 ≤ 1 - b / D0 := by rw [sub_nonneg, div_le_one d0]; exact hb1
  have c1 : 0 ≤ 1 - c / D0 := by rw [sub_nonneg, div_le_one d0]; exact hc1
  exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg b1 c1) (t 0 (by norm_num)))
    (mul_nonneg (add_nonneg (mul_nonneg b0 c1) (mul_nonneg b1 c0)) (t 1 (by norm_num))))
    (mul_nonneg (mul_nonneg b0 c0) (t 2 le_rfl))

end KeplerHand.Ch2C
