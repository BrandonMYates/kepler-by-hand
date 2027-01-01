module

public import KeplerHand.Ch2C.Quad22

/-! Chapter 2, section 8: the printed table, rows 0, 1. For each row and half: the numbers
`min {h_j(0), h_j(D₀)}` at the ends of `I`, exactly; the coefficients of the quadratic of (21), (22);
its exact minimum on `[0, D₀] × I` from the four sides and the interior stationary point
(`rect_values`), and the minimum rounded down in millionths. Written out by `wip/Ch2C/tabgen2.py`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

private lemma LLL_n_Blo : mB false L L L (-49/100) = (14775001090513/236531250000000) := by
  have e0 : hB false L L L (-49/100) 0 = (2400927740557/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false L L L (-49/100) D0 = (14775001090513/236531250000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LLL_n_Clo : mC false L L L (-49/100) = (14775001090513/236531250000000) := by
  have e0 : hC false L L L (-49/100) 0 = (2400927740557/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false L L L (-49/100) D0 = (14775001090513/236531250000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LLL_n_Bhi : mB false L L L 0 = (-85841747100247/630750000000000) := by
  have e0 : hB false L L L 0 0 = (-1182002086481/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false L L L 0 D0 = (-85841747100247/630750000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LLL_n_Chi : mC false L L L 0 = (-85841747100247/630750000000000) := by
  have e0 : hC false L L L 0 0 = (-1182002086481/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false L L L 0 D0 = (-85841747100247/630750000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LLL_n_e0 (a D : ℝ) : quad false L L L 0 a D = qd (12838822041/100000000000) (-46924714161/312500000000) (7134023617/50000000000) (93/500) (-20759/225000) 0 a D := by
  refine quad_eq false L L L 0 (l := (-49/100)) (u := 0) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LLL`, `m = 0`, L ≤ 0: the minimum is at `a = 13/50`, `L = -49/100` -/
lemma LLL_n_t0 : TabMin false L L L 0 19606 := by
  refine ⟨(22057048428011/1125000000000000), (13/50), (-49/100), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LLL_n_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-49/100) ≤ D := (show Llo false L L = (-49/100) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [LLL_n_e0]
    refine rect_values (A := 0.26) (l := (-49/100)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LLL_n_e1 (a D : ℝ) : quad false L L L 1 a D = qd (733275197219291/7884375000000000) (-25962214161/312500000000) (7134023617/50000000000) (18144361667/225000000000) (-20759/225000) 0 a D := by
  refine quad_eq false L L L 1 (l := (-49/100)) (u := 0) (g0 := (14775001090513/236531250000000)) (g1 := (-85841747100247/630750000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LLL_n_Blo, LLL_n_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [LLL_n_Bhi, LLL_n_Chi]; exact min_eq_left (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LLL`, `m = 1`, L ≤ 0: the minimum is at `a = 213022104898/1605155313825`, `L = -49/100` -/
lemma LLL_n_t1 : TabMin false L L L 1 50976 := by
  refine ⟨(1548330607909927657461689377/30373551425853562500000000000), (213022104898/1605155313825), (-49/100), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LLL_n_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-49/100) ≤ D := (show Llo false L L = (-49/100) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [LLL_n_e1]
    refine rect_values (A := 0.26) (l := (-49/100)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LLL_n_e2 (a D : ℝ) : quad false L L L 2 a D = qd (1817158076573953/31537500000000000) (-4999714161/312500000000) (7134023617/50000000000) (-2780638333/112500000000) (-20759/225000) 0 a D := by
  refine quad_eq false L L L 2 (l := (-49/100)) (u := 0) (g0 := (14775001090513/118265625000000)) (g1 := (-85841747100247/315375000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LLL_n_Blo, LLL_n_Clo]; norm_num) (by unfold Gend; simp only []; rw [LLL_n_Bhi, LLL_n_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LLL`, `m = 2`, L ≤ 0: the minimum is at `a = 9999428322/178350590425`, `L = 0` -/
lemma LLL_n_t2 : TabMin false L L L 2 57170 := by
  refine ⟨(64313700862599023542978541/1124946349105687500000000000), (9999428322/178350590425), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LLL_n_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-49/100) ≤ D := (show Llo false L L = (-49/100) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [LLL_n_e2]
    refine rect_values (A := 0.26) (l := (-49/100)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

private lemma LLL_p_Blo : mB true L L L 0 = (-85841747100247/630750000000000) := by
  have e0 : hB true L L L 0 0 = (-1182002086481/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true L L L 0 D0 = (-85841747100247/630750000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LLL_p_Clo : mC true L L L 0 = (-85841747100247/630750000000000) := by
  have e0 : hC true L L L 0 0 = (-1182002086481/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true L L L 0 D0 = (-85841747100247/630750000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LLL_p_Bhi : mB true L L L (16/25) = (-6258147690390167/15768750000000000) := by
  have e0 : hB true L L L (16/25) 0 = (-11313430259443/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true L L L (16/25) D0 = (-6258147690390167/15768750000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LLL_p_Chi : mC true L L L (16/25) = (-6258147690390167/15768750000000000) := by
  have e0 : hC true L L L (16/25) 0 = (-11313430259443/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true L L L (16/25) D0 = (-6258147690390167/15768750000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LLL_p_e0 (a D : ℝ) : quad true L L L 0 a D = qd (12838822041/100000000000) (-46924714161/312500000000) (7134023617/50000000000) (218244681/1250000000) (-2135311/37500000) 0 a D := by
  refine quad_eq true L L L 0 (l := 0) (u := (16/25)) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LLL`, `m = 0`, L ≥ 0: the minimum is at `a = 13/50`, `L = 0` -/
lemma LLL_p_t0 : TabMin true L L L 0 98992 := by
  refine ⟨(12374007269779/125000000000000), (13/50), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LLL_p_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true L L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [LLL_p_e0]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LLL_p_e1 (a D : ℝ) : quad true L L L 1 a D = qd (733275197219291/7884375000000000) (5887785839/312500000000) (7134023617/50000000000) (6004495813393/75000000000000) (-217/1500) 0 a D := by
  refine quad_eq true L L L 1 (l := 0) (u := (16/25)) (g0 := (-85841747100247/630750000000000)) (g1 := (-6258147690390167/15768750000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LLL_p_Blo, LLL_p_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [LLL_p_Bhi, LLL_p_Chi]; exact min_eq_left (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LLL`, `m = 1`, L ≥ 0: the minimum is at `a = 0`, `L = 0` -/
lemma LLL_p_t1 : TabMin true L L L 1 93003 := by
  refine ⟨(733275197219291/7884375000000000), 0, 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LLL_p_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true L L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [LLL_p_e1]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LLL_p_e2 (a D : ℝ) : quad true L L L 2 a D = qd (1817158076573953/31537500000000000) (58700285839/312500000000) (7134023617/50000000000) (-970504186607/37500000000000) (-217/1500) 0 a D := by
  refine quad_eq true L L L 2 (l := 0) (u := (16/25)) (g0 := (-85841747100247/315375000000000)) (g1 := (-6258147690390167/7884375000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LLL_p_Blo, LLL_p_Clo]; norm_num) (by unfold Gend; simp only []; rw [LLL_p_Bhi, LLL_p_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LLL`, `m = 2`, L ≥ 0: the minimum is at `a = 0`, `L = 16/25` -/
lemma LLL_p_t2 : TabMin true L L L 2 41055 := by
  refine ⟨(32369847579365033/788437500000000000), 0, (16/25), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LLL_p_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true L L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [LLL_p_e2]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

private lemma HLL_n_Blo : mB false H L L (-49/100) = (823730820875281/7569000000000000) := by
  have e0 : hB false H L L (-49/100) 0 = (3804582143107/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false H L L (-49/100) D0 = (823730820875281/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HLL_n_Clo : mC false H L L (-49/100) = (823730820875281/7569000000000000) := by
  have e0 : hC false H L L (-49/100) 0 = (3804582143107/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false H L L (-49/100) D0 = (823730820875281/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HLL_n_Bhi : mB false H L L 0 = (-679170179224099/7569000000000000) := by
  have e0 : hB false H L L 0 0 = (-714117285631/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false H L L 0 D0 = (-679170179224099/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HLL_n_Chi : mC false H L L 0 = (-679170179224099/7569000000000000) := by
  have e0 : hC false H L L 0 0 = (-714117285631/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false H L L 0 D0 = (-679170179224099/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HLL_n_e0 (a D : ℝ) : quad false H L L 0 a D = qd (711782996881/2500000000000) (-1610112822687/2500000000000) (9029011679/25000000000) (52/125) (-115259/225000) 0 a D := by
  refine quad_eq false H L L 0 (l := (-49/100)) (u := 0) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HLL`, `m = 0`, L ≤ 0: the minimum is at `a = 13/50`, `L = -49/100` -/
lemma HLL_n_t0 : TabMin false H L L 0 3098 := by
  refine ⟨(3485384869589/1125000000000000), (13/50), (-49/100), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HLL_n_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-49/100) ≤ D := (show Llo false L L = (-49/100) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [HLL_n_e0]
    refine rect_values (A := 0.26) (l := (-49/100)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma HLL_n_e1 (a D : ℝ) : quad false H L L 1 a D = qd (98920497737932493/378450000000000000) (-1442412822687/2500000000000) (9029011679/25000000000) (69894361667/225000000000) (-115259/225000) 0 a D := by
  refine quad_eq false H L L 1 (l := (-49/100)) (u := 0) (g0 := (823730820875281/7569000000000000)) (g1 := (-679170179224099/7569000000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [HLL_n_Blo, HLL_n_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [HLL_n_Bhi, HLL_n_Chi]; exact min_eq_left (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HLL`, `m = 1`, L ≤ 0: the minimum is at `a = 13/50`, `L = -49/100` -/
lemma HLL_n_t1 : TabMin false H L L 1 48834 := by
  refine ⟨(30802424835847321/630750000000000000), (13/50), (-49/100), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HLL_n_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-49/100) ≤ D := (show Llo false L L = (-49/100) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [HLL_n_e1]
    refine rect_values (A := 0.26) (l := (-49/100)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma HLL_n_e2 (a D : ℝ) : quad false H L L 2 a D = qd (45045642704009603/189225000000000000) (-1274712822687/2500000000000) (9029011679/25000000000) (23094361667/112500000000) (-115259/225000) 0 a D := by
  refine quad_eq false H L L 2 (l := (-49/100)) (u := 0) (g0 := (823730820875281/3784500000000000)) (g1 := (-679170179224099/3784500000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [HLL_n_Blo, HLL_n_Clo]; norm_num) (by unfold Gend; simp only []; rw [HLL_n_Bhi, HLL_n_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HLL`, `m = 2`, L ≤ 0: the minimum is at `a = 13/50`, `L = -49/100` -/
lemma HLL_n_t2 : TabMin false H L L 2 94571 := by
  refine ⟨(44738032916108807/473062500000000000), (13/50), (-49/100), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HLL_n_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-49/100) ≤ D := (show Llo false L L = (-49/100) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [HLL_n_e2]
    refine rect_values (A := 0.26) (l := (-49/100)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

private lemma HLL_p_Blo : mB true H L L 0 = (-679170179224099/7569000000000000) := by
  have e0 : hB true H L L 0 0 = (-714117285631/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true H L L 0 D0 = (-679170179224099/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HLL_p_Clo : mC true H L L 0 = (-679170179224099/7569000000000000) := by
  have e0 : hC true H L L 0 0 = (-714117285631/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true H L L 0 D0 = (-679170179224099/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HLL_p_Bhi : mB true H L L (16/25) = (-66324502635210379/189225000000000000) := by
  have e0 : hB true H L L (16/25) 0 = (-9909775856893/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true H L L (16/25) D0 = (-66324502635210379/189225000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HLL_p_Chi : mC true H L L (16/25) = (-66324502635210379/189225000000000000) := by
  have e0 : hC true H L L (16/25) 0 = (-9909775856893/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true H L L (16/25) D0 = (-66324502635210379/189225000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HLL_p_e0 (a D : ℝ) : quad true H L L 0 a D = qd (711782996881/2500000000000) (-1610112822687/2500000000000) (9029011679/25000000000) (505744681/1250000000) (-17885311/37500000) 0 a D := by
  refine quad_eq true H L L 0 (l := 0) (u := (16/25)) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HLL`, `m = 0`, L ≥ 0: the minimum is at `a = 13/50`, `L = 0` -/
lemma HLL_p_t0 : TabMin true H L L 0 141675 := by
  refine ⟨(17709489096621/125000000000000), (13/50), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HLL_p_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true L L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [HLL_p_e0]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma HLL_p_e1 (a D : ℝ) : quad true H L L 1 a D = qd (98920497737932493/378450000000000000) (-1187612822687/2500000000000) (9029011679/25000000000) (23254495813393/75000000000000) (-847/1500) 0 a D := by
  refine quad_eq true H L L 1 (l := 0) (u := (16/25)) (g0 := (-679170179224099/7569000000000000)) (g1 := (-66324502635210379/189225000000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [HLL_p_Blo, HLL_p_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [HLL_p_Bhi, HLL_p_Chi]; exact min_eq_left (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HLL`, `m = 1`, L ≥ 0: the minimum is at `a = 13/50`, `L = 0` -/
lemma HLL_p_t1 : TabMin true H L L 1 162285 := by
  refine ⟨(307085649295082263/1892250000000000000), (13/50), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HLL_p_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true L L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [HLL_p_e1]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma HLL_p_e2 (a D : ℝ) : quad true H L L 2 a D = qd (45045642704009603/189225000000000000) (-765112822687/2500000000000) (9029011679/25000000000) (7654495813393/37500000000000) (-847/1500) 0 a D := by
  refine quad_eq true H L L 2 (l := 0) (u := (16/25)) (g0 := (-679170179224099/3784500000000000)) (g1 := (-66324502635210379/94612500000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [HLL_p_Blo, HLL_p_Clo]; norm_num) (by unfold Gend; simp only []; rw [HLL_p_Bhi, HLL_p_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HLL`, `m = 2`, L ≥ 0: the minimum is at `a = 13/50`, `L = 0` -/
lemma HLL_p_t2 : TabMin true H L L 2 182896 := by
  refine ⟨(86521263161378957/473062500000000000), (13/50), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HLL_p_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true L L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [HLL_p_e2]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

end KeplerHand.Ch2C
