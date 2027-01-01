module

public import KeplerHand.Ch2C.Quad22

/-! Chapter 2, section 8: the printed table, rows 4, 5. For each row and half: the numbers
`min {h_j(0), h_j(D₀)}` at the ends of `I`, exactly; the coefficients of the quadratic of (21), (22);
its exact minimum on `[0, D₀] × I` from the four sides and the interior stationary point
(`rect_values`), and the minimum rounded down in millionths. Written out by `wip/Ch2C/tabgen2.py`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

private lemma LHH_n_Blo : mB false L H H (-3/4) = (420151642712129/7569000000000000) := by
  have e0 : hB false L H H (-3/4) 0 = (152145617789/2500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false L H H (-3/4) D0 = (420151642712129/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LHH_n_Clo : mC false L H H (-3/4) = (420151642712129/7569000000000000) := by
  have e0 : hC false L H H (-3/4) 0 = (152145617789/2500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false L H H (-3/4) D0 = (420151642712129/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LHH_n_Bhi : mB false L H H 0 = (22779142712129/7569000000000000) := by
  have e0 : hB false L H H 0 0 = (20895617789/2500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false L H H 0 D0 = (22779142712129/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LHH_n_Chi : mC false L H H 0 = (22779142712129/7569000000000000) := by
  have e0 : hC false L H H 0 0 = (20895617789/2500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false L H H 0 D0 = (22779142712129/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LHH_n_e0 (a D : ℝ) : quad false L H H 0 a D = qd (15925327619/10000000000000) (-47705312863/2500000000000) (9084653617/50000000000) (9/500) (-24011/112500) (13/250) a D := by
  refine quad_eq false L H H 0 (l := (-3/4)) (u := 0) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LHH`, `m = 0`, L ≤ 0: the minimum is at `a = 0`, `L = -9/52` -/
lemma LHH_n_t0 : TabMin false L H H 0 34 := by
  refine ⟨(4529259047/130000000000000), 0, (-9/52), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LHH_n_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-3/4) ≤ D := (show Llo false H H = (-3/4) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [LHH_n_e0]
    refine rect_values (A := 0.26) (l := (-3/4)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LHH_n_e1 (a D : ℝ) : quad false L H H 1 a D = qd (224705719749683/94612500000000000) (-15205312863/2500000000000) (9084653617/50000000000) (-1/5000) (-24011/112500) (13/250) a D := by
  refine quad_eq false L H H 1 (l := (-3/4)) (u := 0) (g0 := (420151642712129/7569000000000000)) (g1 := (22779142712129/7569000000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LHH_n_Blo, LHH_n_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [LHH_n_Bhi, LHH_n_Chi]; exact min_eq_left (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LHH`, `m = 1`, L ≤ 0: the minimum is at `a = 1169639451/69881950900`, `L = 0` -/
lemma LHH_n_t1 : TabMin false L H H 1 2324 := by
  refine ⟨(6146536979746917875511683/2644682431810500000000000000), (1169639451/69881950900), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LHH_n_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-3/4) ≤ D := (show Llo false H H = (-3/4) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [LHH_n_e1]
    refine rect_values (A := 0.26) (l := (-3/4)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LHH_n_e2 (a D : ℝ) : quad false L H H 2 a D = qd (1194951734256409/378450000000000000) (17294687137/2500000000000) (9084653617/50000000000) (-23/1250) (-24011/112500) (13/250) a D := by
  refine quad_eq false L H H 2 (l := (-3/4)) (u := 0) (g0 := (420151642712129/3784500000000000)) (g1 := (22779142712129/3784500000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LHH_n_Blo, LHH_n_Clo]; norm_num) (by unfold Gend; simp only []; rw [LHH_n_Bhi, LHH_n_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LHH`, `m = 2`, L ≤ 0: the minimum is at `a = 0`, `L = 0` -/
lemma LHH_n_t2 : TabMin false L H H 2 3157 := by
  refine ⟨(1194951734256409/378450000000000000), 0, 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LHH_n_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-3/4) ≤ D := (show Llo false H H = (-3/4) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [LHH_n_e2]
    refine rect_values (A := 0.26) (l := (-3/4)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

private lemma LHH_p_Blo : mB true L H H 0 = (22779142712129/7569000000000000) := by
  have e0 : hB true L H H 0 0 = (20895617789/2500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true L H H 0 D0 = (22779142712129/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LHH_p_Clo : mC true L H H 0 = (22779142712129/7569000000000000) := by
  have e0 : hC true L H H 0 0 = (20895617789/2500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true L H H 0 D0 = (22779142712129/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LHH_p_Bhi : mB true L H H (16/25) = (-316312057287871/7569000000000000) := by
  have e0 : hB true L H H (16/25) 0 = (-91104382211/2500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true L H H (16/25) D0 = (-316312057287871/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LHH_p_Chi : mC true L H H (16/25) = (-316312057287871/7569000000000000) := by
  have e0 : hC true L H H (16/25) 0 = (-91104382211/2500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true L H H (16/25) D0 = (-316312057287871/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LHH_p_e0 (a D : ℝ) : quad true L H H 0 a D = qd (15925327619/10000000000000) (-47705312863/2500000000000) (9084653617/50000000000) (2558499/625000000) (-3194269/18750000) (23/500) a D := by
  refine quad_eq true L H H 0 (l := 0) (u := (16/25)) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LHH`, `m = 0`, L ≥ 0: the minimum is at `a = 243542693223/1014675072100`, `L = 202915803020277/507337536050000` -/
lemma LHH_p_t0 : TabMin true L H H 0 121 := by
  refine ⟨(122903026440846762257/1014675072100000000000000), (243542693223/1014675072100), (202915803020277/507337536050000), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LHH_p_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true H H = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [LHH_p_e0]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LHH_p_e1 (a D : ℝ) : quad true L H H 1 a D = qd (224705719749683/94612500000000000) (374794687137/2500000000000) (9084653617/50000000000) (-1/5000) (-104/375) (23/500) a D := by
  refine quad_eq true L H H 1 (l := 0) (u := (16/25)) (g0 := (22779142712129/7569000000000000)) (g1 := (-316312057287871/7569000000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LHH_p_Blo, LHH_p_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [LHH_p_Bhi, LHH_p_Chi]; exact min_eq_left (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LHH`, `m = 1`, L ≥ 0: the minimum is at `a = 0`, `L = 1/460` -/
lemma LHH_p_t1 : TabMin true L H H 1 2374 := by
  refine ⟨(5167758491742709/2176087500000000000), 0, (1/460), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LHH_p_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true H H = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [LHH_p_e1]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LHH_p_e2 (a D : ℝ) : quad true L H H 2 a D = qd (1194951734256409/378450000000000000) (797294687137/2500000000000) (9084653617/50000000000) (-23/1250) (-104/375) (23/500) a D := by
  refine quad_eq true L H H 2 (l := 0) (u := (16/25)) (g0 := (22779142712129/3784500000000000)) (g1 := (-316312057287871/3784500000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LHH_p_Blo, LHH_p_Clo]; norm_num) (by unfold Gend; simp only []; rw [LHH_p_Bhi, LHH_p_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LHH`, `m = 2`, L ≥ 0: the minimum is at `a = 0`, `L = 1/5` -/
lemma LHH_p_t2 : TabMin true L H H 2 1317 := by
  refine ⟨(498603734256409/378450000000000000), 0, (1/5), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LHH_p_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true H H = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [LHH_p_e2]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

private lemma HHH_n_Blo : mB false H H H (-3/4) = (287144214345497/3784500000000000) := by
  have e0 : hB false H H H (-3/4) 0 = (408233636003/5000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false H H H (-3/4) D0 = (287144214345497/3784500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HHH_n_Clo : mC false H H H (-3/4) = (287144214345497/3784500000000000) := by
  have e0 : hC false H H H (-3/4) 0 = (408233636003/5000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false H H H (-3/4) D0 = (287144214345497/3784500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HHH_n_Bhi : mB false H H H 0 = (88457964345497/3784500000000000) := by
  have e0 : hB false H H H 0 0 = (145733636003/5000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false H H H 0 D0 = (88457964345497/3784500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HHH_n_Chi : mC false H H H 0 = (88457964345497/3784500000000000) := by
  have e0 : hC false H H H 0 0 = (145733636003/5000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false H H H 0 D0 = (88457964345497/3784500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HHH_n_e0 (a D : ℝ) : quad false H H H 0 a D = qd (1579175111043/10000000000000) (-640585211131/1250000000000) (10004326679/25000000000) (31/125) (-71261/112500) (13/250) a D := by
  refine quad_eq false H H H 0 (l := (-3/4)) (u := 0) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HHH`, `m = 0`, L ≤ 0: the minimum is at `a = 140230633393/3001298003700`, `L = -3/4` -/
lemma HHH_n_t0 : TabMin false H H H 0 293 := by
  refine ⟨(1653933764486706737969/5627433756937500000000000), (140230633393/3001298003700), (-3/4), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HHH_n_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-3/4) ≤ D := (show Llo false H H = (-3/4) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [HHH_n_e0]
    refine rect_values (A := 0.26) (l := (-3/4)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma HHH_n_e1 (a D : ℝ) : quad false H H H 1 a D = qd (62063789150405257/378450000000000000) (-624335211131/1250000000000) (10004326679/25000000000) (1149/5000) (-71261/112500) (13/250) a D := by
  refine quad_eq false H H H 1 (l := (-3/4)) (u := 0) (g0 := (287144214345497/3784500000000000)) (g1 := (88457964345497/3784500000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [HHH_n_Blo, HHH_n_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [HHH_n_Bhi, HHH_n_Chi]; exact min_eq_left (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HHH`, `m = 1`, L ≤ 0: the minimum is at `a = 91480633393/3001298003700`, `L = -3/4` -/
lemma HHH_n_t1 : TabMin false H H H 1 20522 := by
  refine ⟨(64752115606917553307734651/3155114526389625000000000000), (91480633393/3001298003700), (-3/4), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HHH_n_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-3/4) ≤ D := (show Llo false H H = (-3/4) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [HHH_n_e1]
    refine rect_values (A := 0.26) (l := (-3/4)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma HHH_n_e2 (a D : ℝ) : quad false H H H 2 a D = qd (64363696223388179/378450000000000000) (-608085211131/1250000000000) (10004326679/25000000000) (529/2500) (-71261/112500) (13/250) a D := by
  refine quad_eq false H H H 2 (l := (-3/4)) (u := 0) (g0 := (287144214345497/1892250000000000)) (g1 := (88457964345497/1892250000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [HHH_n_Blo, HHH_n_Clo]; norm_num) (by unfold Gend; simp only []; rw [HHH_n_Bhi, HHH_n_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HHH`, `m = 2`, L ≤ 0: the minimum is at `a = 42730633393/3001298003700`, `L = -3/4` -/
lemma HHH_n_t2 : TabMin false H H H 2 40540 := by
  refine ⟨(23983255499196167444571503/591583973698054687500000000), (42730633393/3001298003700), (-3/4), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HHH_n_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-3/4) ≤ D := (show Llo false H H = (-3/4) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [HHH_n_e2]
    refine rect_values (A := 0.26) (l := (-3/4)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

private lemma HHH_p_Blo : mB true H H H 0 = (88457964345497/3784500000000000) := by
  have e0 : hB true H H H 0 0 = (145733636003/5000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true H H H 0 D0 = (88457964345497/3784500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HHH_p_Clo : mC true H H H 0 = (88457964345497/3784500000000000) := by
  have e0 : hC true H H H 0 0 = (145733636003/5000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true H H H 0 D0 = (88457964345497/3784500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HHH_p_Bhi : mB true H H H (16/25) = (-81087635654503/3784500000000000) := by
  have e0 : hB true H H H (16/25) 0 = (-78266363997/5000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true H H H (16/25) D0 = (-81087635654503/3784500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HHH_p_Chi : mC true H H H (16/25) = (-81087635654503/3784500000000000) := by
  have e0 : hC true H H H (16/25) 0 = (-78266363997/5000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true H H H (16/25) D0 = (-81087635654503/3784500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HHH_p_e0 (a D : ℝ) : quad true H H H 0 a D = qd (1579175111043/10000000000000) (-640585211131/1250000000000) (10004326679/25000000000) (146308499/625000000) (-11069269/18750000) (23/500) a D := by
  refine quad_eq true H H H 0 (l := 0) (u := (16/25)) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HHH`, `m = 0`, L ≥ 0: the minimum is at `a = 13/50`, `L = 0` -/
lemma HHH_p_t0 : TabMin true H H H 0 51727 := by
  refine ⟨(12931871632267/250000000000000), (13/50), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HHH_p_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true H H = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [HHH_p_e0]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma HHH_p_e1 (a D : ℝ) : quad true H H H 1 a D = qd (62063789150405257/378450000000000000) (-429335211131/1250000000000) (10004326679/25000000000) (1149/5000) (-523/750) (23/500) a D := by
  refine quad_eq true H H H 1 (l := 0) (u := (16/25)) (g0 := (88457964345497/3784500000000000)) (g1 := (-81087635654503/3784500000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [HHH_p_Blo, HHH_p_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [HHH_p_Bhi, HHH_p_Chi]; exact min_eq_left (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HHH`, `m = 1`, L ≥ 0: the minimum is at `a = 13/50`, `L = 0` -/
lemma HHH_p_t1 : TabMin true H H H 1 101744 := by
  refine ⟨(192526336749543533/1892250000000000000), (13/50), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HHH_p_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true H H = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [HHH_p_e1]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma HHH_p_e2 (a D : ℝ) : quad true H H H 2 a D = qd (64363696223388179/378450000000000000) (-218085211131/1250000000000) (10004326679/25000000000) (529/2500) (-523/750) (23/500) a D := by
  refine quad_eq true H H H 2 (l := 0) (u := (16/25)) (g0 := (88457964345497/1892250000000000)) (g1 := (-81087635654503/1892250000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [HHH_p_Blo, HHH_p_Clo]; norm_num) (by unfold Gend; simp only []; rw [HHH_p_Bhi, HHH_p_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HHH`, `m = 2`, L ≥ 0: the minimum is at `a = 218085211131/1000432667900`, `L = 0` -/
lemma HHH_p_t2 : TabMin true H H H 2 151055 := by
  refine ⟨(89362087549543860033634003/591583973698054687500000000), (218085211131/1000432667900), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HHH_p_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true H H = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [HHH_p_e2]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

end KeplerHand.Ch2C
