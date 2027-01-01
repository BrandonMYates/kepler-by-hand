module

public import KeplerHand.Ch2C.Quad22

/-! Chapter 2, section 8: the printed table, rows 2, 3. For each row and half: the numbers
`min {h_j(0), h_j(D₀)}` at the ends of `I`, exactly; the coefficients of the quadratic of (21), (22);
its exact minimum on `[0, D₀] × I` from the four sides and the interior stationary point
(`rect_values`), and the minimum rounded down in millionths. Written out by `wip/Ch2C/tabgen2.py`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

private lemma LHL_n_Blo : mB false L H L (-31/50) = (-331798704895829/5046000000000000) := by
  have e0 : hB false L H L (-31/50) 0 = (-1405180787807/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false L H L (-31/50) D0 = (-331798704895829/5046000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LHL_n_Clo : mC false L H L (-31/50) = (203300492729/3750000000000) := by
  have e0 : hC false L H L (-31/50) 0 = (203300492729/3750000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false L H L (-31/50) D0 = (120895007105313/1682000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_left (by norm_num)
private lemma LHL_n_Bhi : mB false L H L 0 = (-2038673500554607/15138000000000000) := by
  have e0 : hB false L H L 0 0 = (-1295359929269/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false L H L 0 D0 = (-2038673500554607/15138000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LHL_n_Chi : mC false L H L 0 = (-123519960757/1250000000000) := by
  have e0 : hC false L H L 0 0 = (-123519960757/1250000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false L H L 0 D0 = (-1410058656427063/15138000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_left (by norm_num)
private lemma LHL_n_e0 (a D : ℝ) : quad false L H L 0 a D = qd (1299807531719/20000000000000) (-516853026151/5000000000000) (8109338617/50000000000) (9239/100000) (-7009757/45000000) (3/100) a D := by
  refine quad_eq false L H L 0 (l := (-31/50)) (u := 0) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LHL`, `m = 0`, L ≤ 0: the minimum is at `a = 305627895359/14596809510600`, `L = -31/50` -/
lemma LHL_n_t0 : TabMin false L H L 0 19169 := by
  refine ⟨(25183184406508465596507419/1313712855954000000000000000), (305627895359/14596809510600), (-31/50), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LHL_n_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-31/50) ≤ D := (show Llo false H L = (-31/50) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [LHL_n_e0]
    refine rect_values (A := 0.26) (l := (-31/50)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LHL_n_e1 (a D : ℝ) : quad false L H L 1 a D = qd (1418028783168479/47306250000000000) (-316653026151/5000000000000) (8109338617/50000000000) (14285023783/225000000000) (-7009757/45000000) (3/100) a D := by
  refine quad_eq false L H L 1 (l := (-31/50)) (u := 0) (g0 := (-331798704895829/5046000000000000)) (g1 := (-2038673500554607/15138000000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LHL_n_Blo, LHL_n_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [LHL_n_Bhi, LHL_n_Chi]; exact min_eq_left (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LHL`, `m = 1`, L ≤ 0: the minimum is at `a = 0`, `L = -31/50` -/
lemma LHL_n_t1 : TabMin false L H L 1 2144 := by
  refine ⟨(16906697155919/7884375000000000), 0, (-31/50), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LHL_n_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-31/50) ≤ D := (show Llo false H L = (-31/50) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [LHL_n_e1]
    refine rect_values (A := 0.26) (l := (-31/50)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LHL_n_e2 (a D : ℝ) : quad false L H L 2 a D = qd (2026294253078261/473062500000000000) (-116453026151/5000000000000) (8109338617/50000000000) (-154043717/225000000000) (-7009757/45000000) (3/100) a D := by
  refine quad_eq false L H L 2 (l := (-31/50)) (u := 0) (g0 := (-97062603132811/8410000000000000)) (g1 := (-17672748166530899/75690000000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LHL_n_Blo, LHL_n_Clo]; norm_num) (by unfold Gend; simp only []; rw [LHL_n_Bhi, LHL_n_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LHL`, `m = 2`, L ≤ 0: the minimum is at `a = 116453026151/1621867723400`, `L = 0` -/
lemma LHL_n_t2 : TabMin false L H L 2 3447 := by
  refine ⟨(84635092919388916950758483/24551833596829200000000000000), (116453026151/1621867723400), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LHL_n_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-31/50) ≤ D := (show Llo false H L = (-31/50) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [LHL_n_e2]
    refine rect_values (A := 0.26) (l := (-31/50)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

private lemma LHL_p_Blo : mB true L H L 0 = (-2038673500554607/15138000000000000) := by
  have e0 : hB true L H L 0 0 = (-1295359929269/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true L H L 0 D0 = (-2038673500554607/15138000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LHL_p_Clo : mC true L H L 0 = (-123519960757/1250000000000) := by
  have e0 : hC true L H L 0 0 = (-123519960757/1250000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true L H L 0 D0 = (-1410058656427063/15138000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_left (by norm_num)
private lemma LHL_p_Bhi : mB true L H L (16/25) = (-6447007787807/30000000000000) := by
  have e0 : hB true L H L (16/25) 0 = (-6447007787807/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true L H L (16/25) D0 = (-78453217032230167/378450000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_left (by norm_num)
private lemma LHL_p_Chi : mC true L H L (16/25) = (-100310250191458783/378450000000000000) := by
  have e0 : hC true L H L (16/25) 0 = (-962931882271/3750000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true L H L (16/25) D0 = (-100310250191458783/378450000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma LHL_p_e0 (a D : ℝ) : quad true L H L 0 a D = qd (1299807531719/20000000000000) (-516853026151/5000000000000) (8109338617/50000000000) (19918563863/250000000000) (-872924353/7500000000) (3/100) a D := by
  refine quad_eq true L H L 0 (l := 0) (u := (16/25)) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LHL`, `m = 0`, L ≥ 0: the minimum is at `a = 13/50`, `L = 0` -/
lemma LHL_p_t0 : TabMin true L H L 0 49077 := by
  refine ⟨(24538922518141/500000000000000), (13/50), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LHL_p_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true H L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [LHL_p_e0]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LHL_p_e1 (a D : ℝ) : quad true L H L 1 a D = qd (1418028783168479/47306250000000000) (328146973849/5000000000000) (8109338617/50000000000) (6630770710990043/168200000000000000) (-64261/300000) (3/100) a D := by
  refine quad_eq true L H L 1 (l := 0) (u := (16/25)) (g0 := (-2038673500554607/15138000000000000)) (g1 := (-100310250191458783/378450000000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LHL_p_Blo, LHL_p_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [LHL_p_Bhi, LHL_p_Chi]; exact min_eq_right (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LHL`, `m = 1`, L ≥ 0: the minimum is at `a = 0`, `L = 0` -/
lemma LHL_p_t1 : TabMin true L H L 1 29975 := by
  refine ⟨(1418028783168479/47306250000000000), 0, 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LHL_p_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true H L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [LHL_p_e1]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma LHL_p_e2 (a D : ℝ) : quad true L H L 2 a D = qd (2026294253078261/473062500000000000) (1173146973849/5000000000000) (8109338617/50000000000) (-31233935941954903/4036800000000000000) (-64261/300000) (3/100) a D := by
  refine quad_eq true L H L 2 (l := 0) (u := (16/25)) (g0 := (-17672748166530899/75690000000000000)) (g1 := (-22704906679330511/47306250000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [LHL_p_Blo, LHL_p_Clo]; norm_num) (by unfold Gend; simp only []; rw [LHL_p_Bhi, LHL_p_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `LHL`, `m = 2`, L ≥ 0: the minimum is at `a = 0`, `L = 31233935941954903/242208000000000000` -/
lemma LHL_p_t2 : TabMin true L H L 2 3784 := by
  refine ⟨(7400499757780013467169550714260591/1955490508800000000000000000000000000), 0, (31233935941954903/242208000000000000), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [LHL_p_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true H L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [LHL_p_e2]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

private lemma HHL_n_Blo : mB false H H L (-31/50) = (675297457270243/15138000000000000) := by
  have e0 : hB false H H L (-31/50) 0 = (1918473614743/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false H H L (-31/50) D0 = (675297457270243/15138000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HHL_n_Clo : mC false H H L (-31/50) = (2077529172191/15000000000000) := by
  have e0 : hC false H H L (-31/50) 0 = (2077529172191/15000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false H H L (-31/50) D0 = (2357591635905547/15138000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_left (by norm_num)
private lemma HHL_n_Bhi : mB false H H L 0 = (-122659976198959/5046000000000000) := by
  have e0 : hB false H H L 0 0 = (-187475128419/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB false H H L 0 D0 = (-122659976198959/5046000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HHL_n_Chi : mC false H H L 0 = (-72637442603/5000000000000) := by
  have e0 : hC false H H L 0 0 = (-72637442603/5000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC false H H L 0 D0 = (-15613564941037/1682000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_left (by norm_num)
private lemma HHL_n_e0 (a D : ℝ) : quad false H H L 0 a D = qd (4426307098567/20000000000000) (-2666283244949/5000000000000) (9516669179/25000000000) (32239/100000) (-25909757/45000000) (3/100) a D := by
  refine quad_eq false H H L 0 (l := (-31/50)) (u := 0) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HHL`, `m = 0`, L ≤ 0: the minimum is at `a = 7932499864541/34260009044400`, `L = -31/50` -/
lemma HHL_n_t0 : TabMin false H H L 0 12558 := by
  refine ⟨(38721464798961256108045919/3083400813996000000000000000), (7932499864541/34260009044400), (-31/50), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HHL_n_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-31/50) ≤ D := (show Llo false H L = (-31/50) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [HHL_n_e0]
    refine rect_values (A := 0.26) (l := (-31/50)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma HHL_n_e1 (a D : ℝ) : quad false H H L 1 a D = qd (27121642178918119/126150000000000000) (-2466083244949/5000000000000) (9516669179/25000000000) (66035023783/225000000000) (-25909757/45000000) (3/100) a D := by
  refine quad_eq false H H L 1 (l := (-31/50)) (u := 0) (g0 := (675297457270243/15138000000000000)) (g1 := (-122659976198959/5046000000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [HHL_n_Blo, HHL_n_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [HHL_n_Bhi, HHL_n_Chi]; exact min_eq_left (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HHL`, `m = 1`, L ≤ 0: the minimum is at `a = 6130699864541/34260009044400`, `L = -31/50` -/
lemma HHL_n_t1 : TabMin false H H L 1 32374 := by
  refine ⟨(83951318609421134347948143839/2593140084570636000000000000000), (6130699864541/34260009044400), (-31/50), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HHL_n_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-31/50) ≤ D := (show Llo false H L = (-31/50) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [HHL_n_e1]
    refine rect_values (A := 0.26) (l := (-31/50)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma HHL_n_e2 (a D : ℝ) : quad false H H L 2 a D = qd (66612887707327399/315375000000000000) (-2265883244949/5000000000000) (9516669179/25000000000) (51595956283/225000000000) (-25909757/45000000) (3/100) a D := by
  refine quad_eq false H H L 2 (l := (-31/50)) (u := 0) (g0 := (13859699489227001/75690000000000000)) (g1 := (-979828416369533/25230000000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [HHL_n_Blo, HHL_n_Clo]; norm_num) (by unfold Gend; simp only []; rw [HHL_n_Bhi, HHL_n_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HHL`, `m = 2`, L ≤ 0: the minimum is at `a = 4328899864541/34260009044400`, `L = -31/50` -/
lemma HHL_n_t2 : TabMin false H H L 2 74497 := by
  refine ⟨(193181180091446458052485457423/2593140084570636000000000000000), (4328899864541/34260009044400), (-31/50), by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HHL_n_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : (-31/50) ≤ D := (show Llo false H L = (-31/50) by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ 0 := (show Lhi false = 0 by norm_num [Lhi]) ▸ h1
    rw [HHL_n_e2]
    refine rect_values (A := 0.26) (l := (-31/50)) (u := 0) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

private lemma HHL_p_Blo : mB true H H L 0 = (-122659976198959/5046000000000000) := by
  have e0 : hB true H H L 0 0 = (-187475128419/10000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true H H L 0 D0 = (-122659976198959/5046000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HHL_p_Clo : mC true H H L 0 = (-72637442603/5000000000000) := by
  have e0 : hC true H H L 0 0 = (-72637442603/5000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true H H L 0 D0 = (-15613564941037/1682000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_left (by norm_num)
private lemma HHL_p_Bhi : mB true H H L (16/25) = (-3123353385257/30000000000000) := by
  have e0 : hB true H H L (16/25) 0 = (-3123353385257/30000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hB true H H L (16/25) D0 = (-12228625911095639/126150000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mB; rw [e0, e1]; exact min_eq_left (by norm_num)
private lemma HHL_p_Chi : mC true H H L (16/25) = (-22857278630838511/126150000000000000) := by
  have e0 : hC true H H L (16/25) 0 = (-2587400327809/15000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  have e1 : hC true H H L (16/25) D0 = (-22857278630838511/126150000000000000) := by norm_num [hB, hC, hc, epsP, PY, Unl, Bz, Bb, Bc, M0, kG, sl, wt, price, D0, TT, AB, piB, RB]
  unfold mC; rw [e0, e1]; exact min_eq_right (by norm_num)
private lemma HHL_p_e0 (a D : ℝ) : quad true H H L 0 a D = qd (4426307098567/20000000000000) (-2666283244949/5000000000000) (9516669179/25000000000) (77418563863/250000000000) (-4022924353/7500000000) (3/100) a D := by
  refine quad_eq true H H L 0 (l := 0) (u := (16/25)) (g0 := 0) (g1 := 0)
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (rfl) (rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HHL`, `m = 0`, L ≥ 0: the minimum is at `a = 13/50`, `L = 0` -/
lemma HHL_p_t0 : TabMin true H H L 0 108401 := by
  refine ⟨(54200849825509/500000000000000), (13/50), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HHL_p_e0]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true H L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [HHL_p_e0]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma HHL_p_e1 (a D : ℝ) : quad true H H L 1 a D = qd (27121642178918119/126150000000000000) (-1821283244949/5000000000000) (9516669179/25000000000) (43505992585990043/168200000000000000) (-190261/300000) (3/100) a D := by
  refine quad_eq true H H L 1 (l := 0) (u := (16/25)) (g0 := (-122659976198959/5046000000000000)) (g1 := (-22857278630838511/126150000000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [HHL_p_Blo, HHL_p_Clo]; exact min_eq_left (by norm_num)) (by unfold Gend; simp only []; rw [HHL_p_Bhi, HHL_p_Chi]; exact min_eq_right (by norm_num))
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HHL`, `m = 1`, L ≥ 0: the minimum is at `a = 13/50`, `L = 0` -/
lemma HHL_p_t1 : TabMin true H H L 1 146021 := by
  refine ⟨(23025769457103359/157687500000000000), (13/50), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HHL_p_e1]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true H L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [HHL_p_e1]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num
private lemma HHL_p_e2 (a D : ℝ) : quad true H H L 2 a D = qd (66612887707327399/315375000000000000) (-976283244949/5000000000000) (9516669179/25000000000) (897230064058045097/4036800000000000000) (-190261/300000) (3/100) a D := by
  refine quad_eq true H H L 2 (l := 0) (u := (16/25)) (g0 := (-979828416369533/25230000000000000)) (g1 := (-8997744903961049/31537500000000000))
    (by norm_num [Llo, Lneg]) (by norm_num [Lhi]) (by unfold Gend; simp only []; rw [HHL_p_Blo, HHL_p_Clo]; norm_num) (by unfold Gend; simp only []; rw [HHL_p_Bhi, HHL_p_Chi]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ a D <;> norm_num [ell0, ell1, QQ, Qpos, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
/-- row `HHL`, `m = 2`, L ≥ 0: the minimum is at `a = 976283244949/3806667671600`, `L = 0` -/
lemma HHL_p_t2 : TabMin true H H L 2 186179 := by
  refine ⟨(17881105689461499911703341149/96042225354468000000000000000), (976283244949/3806667671600), 0, by norm_num, by norm_num, by norm_num [Llo, Lneg], by norm_num [Lhi], ?_, ?_, ?_⟩
  · rw [HHL_p_e2]; norm_num [qd]
  · intro a D ha ha1 h0 h1
    have h0' : 0 ≤ D := (show Llo true H L = 0 by norm_num [Llo, Lneg]) ▸ h0
    have h1' : D ≤ (16/25) := (show Lhi true = (16/25) by norm_num [Lhi]) ▸ h1
    rw [HHL_p_e2]
    refine rect_values (A := 0.26) (l := 0) (u := (16/25)) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha ha1 h0' h1' <;> norm_num [qd]
  · rw [Int.floor_eq_iff]; norm_num

end KeplerHand.Ch2C
