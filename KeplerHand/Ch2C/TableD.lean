module

public import KeplerHand.Ch2C.Quad22

/-! Chapter 2, section 8: the printed table, rows 6, 7. For each row and half: the numbers
`min {h_j(0), h_j(D₀)}` at the ends of `I`, exactly; the coefficients of the quadratic of (21), (22);
its exact minimum on `[0, D₀] × I` from the four sides and the interior stationary point
(`rect_values`), and the minimum rounded down in millionths. Written out by `wip/Ch2C/tabgen2.py`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

private lemma FLL_n_Blo : mB false F L L (-49/100) = (297958434475691/1261500000000000) := by
  have e0 : hB false F L L (-49/100) 0 = (7638236545657/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false F L L (-49/100) D0 = (297958434475691/1261500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma FLL_n_Clo : mC false F L L (-49/100) = (297958434475691/1261500000000000) := by
  have e0 : hC false F L L (-49/100) 0 = (7638236545657/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false F L L (-49/100) D0 = (297958434475691/1261500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma FLL_n_Bhi : mB false F L L 0 = (142424803377383/3784500000000000) := by
  have e0 : hB false F L L 0 0 = (563767515219/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false F L L 0 D0 = (142424803377383/3784500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma FLL_n_Chi : mC false F L L 0 = (142424803377383/3784500000000000) := by
  have e0 : hC false F L L 0 0 = (563767515219/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false F L L 0 D0 = (142424803377383/3784500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma FLL_n_e0 (a D : ℝ) : quad false F L L 0 a D = qd (1102595442737/2500000000000) (-31182756083/50000000000) (1043163/2500000) (323/500) (-124259/225000) 0 a D := by
  refine quad_eq false F L L 0 (l := (-49/100)) (u := 0) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `FLL`, `m = 0`, L ≤ 0: the minimum is at `a = 13/50`, `L = -49/100` -/
lemma FLL_n_t0 : TabMin false F L L 0 60913 := by
  refine ⟨(685273276061/11250000000000), (13/50), (-49/100), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [FLL_n_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-49/100) ≤ D := (show Llo false L L = (-49/100) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [FLL_n_e0]
    refine rect_values (A := 0.26) (l := (-49/100)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma FLL_n_e1 (a D : ℝ) : quad false F L L 1 a D = qd (85306971504669509/189225000000000000) (-27828756083/50000000000) (1043163/2500000) (121644361667/225000000000) (-124259/225000) 0 a D := by
  refine quad_eq false F L L 1 (l := (-49/100)) (u := 0) (g0 := (297958434475691/1261500000000000)) (g1 := (142424803377383/3784500000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [FLL_n_Blo, FLL_n_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [FLL_n_Bhi, FLL_n_Chi]; exact min_eq_left (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `FLL`, `m = 1`, L ≤ 0: the minimum is at `a = 13/50`, `L = -49/100` -/
lemma FLL_n_t1 : TabMin false F L L 1 139764 := by
  refine ⟨(26446910827897969/189225000000000000), (13/50), (-49/100), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [FLL_n_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-49/100) ≤ D := (show Llo false L L = (-49/100) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [FLL_n_e1]
    refine rect_values (A := 0.26) (l := (-49/100)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma FLL_n_e2 (a D : ℝ) : quad false F L L 2 a D = qd (340462866986623/739160156250000) (-24474756083/50000000000) (1043163/2500000) (48969361667/112500000000) (-124259/225000) 0 a D := by
  refine quad_eq false F L L 2 (l := (-49/100)) (u := 0) (g0 := (297958434475691/630750000000000)) (g1 := (142424803377383/1892250000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [FLL_n_Blo, FLL_n_Clo]; norm_num) (by unfold Gend; simp only []; rw [FLL_n_Bhi, FLL_n_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `FLL`, `m = 2`, L ≤ 0: the minimum is at `a = 13/50`, `L = -49/100` -/
lemma FLL_n_t2 : TabMin false F L L 2 218615 := by
  refine ⟨(20683762576224959/94612500000000000), (13/50), (-49/100), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [FLL_n_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-49/100) ≤ D := (show Llo false L L = (-49/100) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [FLL_n_e2]
    refine rect_values (A := 0.26) (l := (-49/100)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

private lemma FLL_p_Blo : mB true F L L 0 = (142424803377383/3784500000000000) := by
  have e0 : hB true F L L 0 0 = (563767515219/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true F L L 0 D0 = (142424803377383/3784500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma FLL_p_Clo : mC true F L L 0 = (142424803377383/3784500000000000) := by
  have e0 : hC true F L L 0 0 = (563767515219/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true F L L 0 D0 = (142424803377383/3784500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma FLL_p_Bhi : mB true F L L (16/25) = (-21112003992869377/94612500000000000) := by
  have e0 : hB true F L L (16/25) 0 = (-6076121454343/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true F L L (16/25) D0 = (-21112003992869377/94612500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma FLL_p_Chi : mC true F L L (16/25) = (-21112003992869377/94612500000000000) := by
  have e0 : hC true F L L (16/25) 0 = (-6076121454343/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true F L L (16/25) D0 = (-21112003992869377/94612500000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma FLL_p_e0 (a D : ℝ) : quad true F L L 0 a D = qd (1102595442737/2500000000000) (-31182756083/50000000000) (1043163/2500000) (793244681/1250000000) (-19385311/37500000) 0 a D := by
  refine quad_eq true F L L 0 (l := 0) (u := (16/25)) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `FLL`, `m = 0`, L ≥ 0: the minimum is at `a = 13/50`, `L = 0` -/
lemma FLL_p_t0 : TabMin true F L L 0 307094 := by
  refine ⟨(383868716229/1250000000000), (13/50), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [FLL_p_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true L L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [FLL_p_e0]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma FLL_p_e1 (a D : ℝ) : quad true F L L 1 a D = qd (85306971504669509/189225000000000000) (-22732756083/50000000000) (1043163/2500000) (40504495813393/75000000000000) (-907/1500) 0 a D := by
  refine quad_eq true F L L 1 (l := 0) (u := (16/25)) (g0 := (142424803377383/3784500000000000)) (g1 := (-21112003992869377/94612500000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [FLL_p_Blo, FLL_p_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [FLL_p_Bhi, FLL_p_Chi]; exact min_eq_left (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `FLL`, `m = 1`, L ≥ 0: the minimum is at `a = 13/50`, `L = 0` -/
lemma FLL_p_t1 : TabMin true F L L 1 360819 := by
  refine ⟨(68276115206651999/189225000000000000), (13/50), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [FLL_p_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true L L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [FLL_p_e1]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma FLL_p_e2 (a D : ℝ) : quad true F L L 2 a D = qd (340462866986623/739160156250000) (-14282756083/50000000000) (1043163/2500000) (16279495813393/37500000000000) (-907/1500) 0 a D := by
  refine quad_eq true F L L 2 (l := 0) (u := (16/25)) (g0 := (142424803377383/1892250000000000)) (g1 := (-21112003992869377/47306250000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [FLL_p_Blo, FLL_p_Clo]; norm_num) (by unfold Gend; simp only []; rw [FLL_p_Bhi, FLL_p_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `FLL`, `m = 2`, L ≥ 0: the minimum is at `a = 13/50`, `L = 0` -/
lemma FLL_p_t2 : TabMin true F L L 2 414544 := by
  refine ⟨(39221092075278989/94612500000000000), (13/50), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [FLL_p_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true L L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [FLL_p_e2]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

private lemma LFL_n_Blo : mB false L F L (-81/100) = (181157183245973/1513800000000000) := by
  have e0 : hB false L F L (-81/100) 0 = (24756791817/200000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false L F L (-81/100) D0 = (181157183245973/1513800000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LFL_n_Clo : mC false L F L (-81/100) = (137182714369/10000000000000) := by
  have e0 : hC false L F L (-81/100) 0 = (137182714369/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false L F L (-81/100) D0 = (178433364775901/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_left (by norm_num)
private lemma LFL_n_Bhi : mB false L F L 0 = (9492263245973/1513800000000000) := by
  have e0 : hB false L F L 0 0 = (2076791817/200000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false L F L 0 D0 = (9492263245973/1513800000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LFL_n_Chi : mC false L F L 0 = (-18882635224099/7569000000000000) := by
  have e0 : hC false L F L 0 0 = (15682714369/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false L F L 0 D0 = (-18882635224099/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LFL_n_e0 (a D : ℝ) : quad false L F L 0 a D = qd (15925327619/10000000000000) (61044687137/2500000000000) (9084653617/50000000000) (3/250) (-48433/225000) (3/125) a D := by
  refine quad_eq false L F L 0 (l := (-81/100)) (u := 0) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LFL`, `m = 0`, L ≤ 0: the minimum is at `a = 0`, `L = -1/4` -/
lemma LFL_n_t0 : TabMin false L F L 0 92 := by
  refine ⟨(925327619/10000000000000), 0, (-1/4), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LFL_n_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-81/100) ≤ D := (show Llo false F L = (-81/100) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [LFL_n_e0]
    refine rect_values (A := 0.26) (l := (-81/100)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LFL_n_e1 (a D : ℝ) : quad false L F L 1 a D = qd (44652470728471/47306250000000000) (62344687137/2500000000000) (9084653617/50000000000) (20832229875100637/3065445000000000000) (-48433/225000) (3/125) a D := by
  refine quad_eq false L F L 1 (l := (-81/100)) (u := 0) (g0 := (137182714369/10000000000000)) (g1 := (-18882635224099/7569000000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LFL_n_Blo, LFL_n_Clo]; exact min_eq_right (by norm_num)) (by unfold Gend; simp only []; rw [LFL_n_Bhi, LFL_n_Chi]; exact min_eq_right (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LFL`, `m = 1`, L ≤ 0: the minimum is at `a = 0`, `L = -20832229875100637/147141360000000000` -/
lemma LFL_n_t1 : TabMin false L F L 1 462 := by
  refine ⟨(417519393467989308547705122194231/902107492610400000000000000000000000), 0, (-20832229875100637/147141360000000000), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LFL_n_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-81/100) ≤ D := (show Llo false F L = (-81/100) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [LFL_n_e1]
    refine rect_values (A := 0.26) (l := (-81/100)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LFL_n_e2 (a D : ℝ) : quad false L F L 2 a D = qd (324738958938671/126150000000000000) (63644687137/2500000000000) (9084653617/50000000000) (-90749968124899363/3065445000000000000) (-48433/225000) (3/125) a D := by
  refine quad_eq false L F L 2 (l := (-81/100)) (u := 0) (g0 := (10096195127357611/75690000000000000)) (g1 := (4763113500961/1261500000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LFL_n_Blo, LFL_n_Clo]; norm_num) (by unfold Gend; simp only []; rw [LFL_n_Bhi, LFL_n_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LFL`, `m = 2`, L ≤ 0: the minimum is at `a = 0`, `L = 0` -/
lemma LFL_n_t2 : TabMin false L F L 2 2574 := by
  refine ⟨(324738958938671/126150000000000000), 0, 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LFL_n_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-81/100) ≤ D := (show Llo false F L = (-81/100) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [LFL_n_e2]
    refine rect_values (A := 0.26) (l := (-81/100)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

private lemma LFL_p_Blo : mB true L F L 0 = (173621486845973/1513800000000000) := by
  have e0 : hB true L F L 0 0 = (23761191817/200000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true L F L 0 D0 = (173621486845973/1513800000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LFL_p_Clo : mC true L F L 0 = (-18882635224099/7569000000000000) := by
  have e0 : hC true L F L 0 0 = (15682714369/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true L F L 0 D0 = (-18882635224099/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LFL_p_Bhi : mB true L F L (16/25) = (-73430673154027/1513800000000000) := by
  have e0 : hB true L F L (16/25) 0 = (-8878808183/200000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true L F L (16/25) D0 = (-73430673154027/1513800000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LFL_p_Chi : mC true L F L (16/25) = (-174786635224099/7569000000000000) := by
  have e0 : hC true L F L (16/25) 0 = (-80317285631/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true L F L (16/25) D0 = (-174786635224099/7569000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LFL_p_e0 (a D : ℝ) : quad true L F L 0 a D = qd (15925327619/10000000000000) (61044687137/2500000000000) (9084653617/50000000000) (-2430153/1250000000) (-6452657/37500000) (33/1000) a D := by
  refine quad_eq true L F L 0 (l := 0) (u := (16/25)) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LFL`, `m = 0`, L ≥ 0: the minimum is at `a = 0`, `L = 73641/2500000` -/
lemma LFL_p_t0 : TabMin true L F L 0 1563 := by
  refine ⟨(4887185432401/3125000000000000), 0, (73641/2500000), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LFL_p_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true F L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [LFL_p_e0]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LFL_p_e1 (a D : ℝ) : quad true L F L 1 a D = qd (44652470728471/47306250000000000) (483544687137/2500000000000) (9084653617/50000000000) (-405255874274617/60552000000000000) (-419/1500) (33/1000) a D := by
  refine quad_eq true L F L 1 (l := 0) (u := (16/25)) (g0 := (-18882635224099/7569000000000000)) (g1 := (-73430673154027/1513800000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LFL_p_Blo, LFL_p_Clo]; exact min_eq_right (by norm_num)) (by unfold Gend; simp only []; rw [LFL_p_Bhi, LFL_p_Chi]; exact min_eq_left (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LFL`, `m = 1`, L ≥ 0: the minimum is at `a = 0`, `L = 405255874274617/3996432000000000` -/
lemma LFL_p_t1 : TabMin true L F L 1 604 := by
  refine ⟨(292601117385627346832389503311/483983900928000000000000000000000), 0, (405255874274617/3996432000000000), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LFL_p_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true F L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [LFL_p_e1]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LFL_p_e2 (a D : ℝ) : quad true L F L 2 a D = qd (3880872136938671/126150000000000000) (906044687137/2500000000000) (9084653617/50000000000) (-54521/870000) (-419/1500) (33/1000) a D := by
  refine quad_eq true L F L 2 (l := 0) (u := (16/25)) (g0 := (141537466500961/1261500000000000)) (g1 := (-30107777833013/420500000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LFL_p_Blo, LFL_p_Clo]; norm_num) (by unfold Gend; simp only []; rw [LFL_p_Bhi, LFL_p_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LFL`, `m = 2`, L ≥ 0: the minimum is at `a = 0`, `L = 16/25` -/
lemma LFL_p_t2 : TabMin true L F L 2 4173 := by
  refine ⟨(175489218979557/42050000000000000), 0, (16/25), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LFL_p_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true F L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [LFL_p_e2]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

end KeplerHand.Ch2C
