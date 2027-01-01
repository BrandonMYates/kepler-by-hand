module

public import KeplerHand.Ch2B.Free
public import KeplerHand.Ch2B.Disp
public import KeplerHand.Ch2B.DispLow

/-! `freeEdge : SwitchBounds → FreeEdge`, sections 5 and 6 of Chapter 2. -/

@[expose] public section

open Real
namespace KeplerHand.Ch2B
open KeplerHand.Ch2 Lab

/-- (10) with (11) and (13): from the gain at the edge to the conclusion of `FreeEdge`. -/
theorem lower_of_gain {i j k : Lab} {a b c t : ℝ}
    (hg : EdgeGain j k b c (ct c a) (ct a b) t (qst a b c))
    (hC : Cedge j k b c t = W j b + W k c - lam j k b c * (1 + t) ^ (1 / 3 : ℝ))
    (hC1 : Cedge k i c a (ct c a) = 0) (hC2 : Cedge i j a b (ct a b) = 0)
    (hM : 0 ≤ W i a + (W j b + W k c) / 2)
    (hR : TriDots (vv a b c) (ct c a) (ct a b) ∧ sgnAng (vv a b c) (ct c a) (ct a b) = 0 ∧
      π - Astar - (√2 / 3 * vv a b c - 0.1964 * vv a b c ^ 2 + 0.103 * vv a b c ^ 3)
        - 0.16 * qst a b c ^ 2 ≤ ang (vv a b c) (ct c a) (ct a b) ∧
      ∃ J, 0.9428 ≤ J ∧ J ≤ 0.948 + 0.16 * vv a b c ∧
        ang (ct c a) (ct a b) (vv a b c) - ang (ct a b) (vv a b c) (ct c a) = J * qst a b c) :
    ∃ D J : ℝ,
    let v := ct c a + ct a b - 1
    let q := (ct a b - ct c a) / (1 - v)
    let K := W j b + W k c
    let M := W i a + K / 2
    let δ := (W j b - W k c) / 2
    let f := Real.sqrt 2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3
    0.9428 ≤ J ∧ J ≤ 0.948 + 0.16 * v ∧
    -Lneg j k ≤ D ∧ D ≤ 0.26 + 1.2 * v ∧
    M * (Real.pi - Astar - f - 0.16 * q ^ 2) - (W i a + K) * Astar + δ * (J * q)
      + (price i j k * a + price j k i * b + price k i j * c)
      + (M - lam j k b c * (1 + v) ^ (1 / 3 : ℝ) - δ * q) * D
      + (if 0 ≤ D then Qpos j k else Qneg j k) * D ^ 2
      ≤ R i j k a b c t (ct c a) (ct a b) := by
  obtain ⟨-, -, hZ, J, J1, J2, hJ⟩ := hR
  obtain ⟨g1, g2, g3⟩ := hg
  refine ⟨ang t (ct c a) (ct a b) - ang (ct c a + ct a b - 1) (ct c a) (ct a b), J, J1, J2, g1, g2, ?_⟩
  have hZ' := mul_le_mul_of_nonneg_left hZ hM
  have eR : R i j k a b c t (ct c a) (ct a b) =
      (W i a + (W j b + W k c) / 2) * ang t (ct c a) (ct a b)
      + lam j k b c * ((1 + t) ^ (1 / 3 : ℝ) * sgnAng t (ct c a) (ct a b))
      + (W j b - W k c) / 2 * (ang (ct c a) (ct a b) t - ang (ct a b) t (ct c a))
      - (W i a + (W j b + W k c)) * Astar
      + (price i j k * a + price j k i * b + price k i j * c) := by
    unfold R term
    rw [hC, hC1, hC2]
    unfold sgnAng; ring
  rw [eR]
  change _ at g3
  simp only [vv, qst] at *
  set v := ct c a + ct a b - 1
  set q := (ct a b - ct c a) / (1 - v)
  set Z := ang t (ct c a) (ct a b)
  set Z0 := ang v (ct c a) (ct a b)
  rw [hJ] at g3
  linarith

theorem lam_HL {b c : ℝ} (_ : 0 ≤ b) (hb' : b ≤ 0.26) (hc : 0 ≤ c) : 1.97 ≤ lam H L b c := by
  simp only [lam, W, wt, sl]; linarith

/-- the geometric facts used for every edge -/
structure Facts (X Y s : ℝ) (b c q : ℝ) : Prop where
  set : Setup X Y s
  hB : sgnAng (X + Y - 1) X Y = 0
  hq : Y - X = q * (1 - (X + Y - 1))
  v1 : X + Y - 1 ≤ 0.316
  P0 : (1 - (X + Y - 1)) ^ 2 - 0.0169 ≤ 4 * ((1 - X) * (1 - Y))
  P1 : 1 - 2 * (X + Y - 1) ≤ 4 * ((1 - X) * (1 - Y))
  hX : 1 / 2 ≤ X
  hY : 1 / 2 ≤ Y
  /-- (14) -/
  hup : s ≤ X + Y - 1 → ang s X Y - ang (X + Y - 1) X Y ≤ 0.26 + 1.2 * (X + Y - 1)
  hcap : s ≤ X + Y - 1 → -0.725 ≤ sgnAng s X Y
  yv : (b + c) / 2 ≤ X + Y - 1
  b0 : 0 ≤ b
  b1 : b ≤ 0.26
  c0 : 0 ≤ c
  c1 : c ≤ 0.26

namespace Facts
variable {X Y s b c q : ℝ} (h : Facts X Y s b c q)
include h
theorem e5 : √(gramD (X + Y - 1) X Y) ^ 2 = 2 * ((1 - X) * (1 - Y)) * (1 + (X + Y - 1)) := by
  rw [(h.set.sqrtD (s := X + Y - 1) Set.left_mem_uIcc).2]; ring
theorem e6 : √(gramD s X Y) ^ 2 = 2 * ((1 - X) * (1 - Y)) * (1 + (X + Y - 1) + (s - (X + Y - 1)))
    - (s - (X + Y - 1)) ^ 2 := by
  rw [(h.set.sqrtD (s := s) Set.right_mem_uIcc).2]; ring
theorem y0 : 0 < (1 + (b + c) / 2) ^ (1 / 3 : ℝ) := by have := h.b0; have := h.c0; positivity

/-- `(1+y)^{1/3} ≤ 1.26^{1/3} < 1.0802` -/
theorem y1 : (1 + (b + c) / 2) ^ (1 / 3 : ℝ) ≤ 1.0802 := by
  have hb := h.b0; have hb' := h.b1; have hc := h.c0; have hc' := h.c1
  have h0 : 0 ≤ 1 + (b + c) / 2 := by linarith
  refine cube_le (by norm_num) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num at *; linarith

theorem gain_LL (hqs : 0 ≤ (b - c) * q) (hl0 : 0 < lam L L b c) (T1 : s ≤ 0.451) (T2 : s - (b + c) / 2 ≤ 0.341 - 0.58 * ((b + c) / 2)) : EdgeGain L L b c X Y s q := by
  have hyv := h.yv
  have hb := h.b0; have hb' := h.b1; have hc := h.c0; have hc' := h.c1
  have hD : -0 ≤ (W L b - W L c) / 2 * q := by
    simp only [W, wt, sl]; linarith
  have hLn : X + Y - 1 ≤ s → 2 * (s - (X + Y - 1)) ≤
      Lneg L L * (√(gramD (X + Y - 1) X Y) + √(gramD s X Y)) := fun hvs =>
    low_LL h.set.v0 h.v1 h.P1 h.P0 (by linarith) (by linarith) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) h.e5 h.e6
  exact edge_gain (κ := 0) (Dst := 0) (m := 0.5) h.set h.hX h.hY hl0 (by norm_num) (by simpa using hl0.le) hD
    (by norm_num) h.hq h.v1 h.P0 (by norm_num) (by norm_num) (by linarith) h.hup h.hcap hLn
    (by norm_num [Lneg]) (by norm_num [Lneg]) (by norm_num [Qneg]) (by norm_num [Qpos])

theorem gain_HL (hqq : |q| ≤ 0.15) (hl0 : 0 < lam H L b c) (T1 : s ≤ 0.60) (T2 : s - (b + c) / 2 ≤ 0.341) : EdgeGain H L b c X Y s q := by
  have hyv := h.yv
  have hb := h.b0; have hb' := h.b1; have hc := h.c0; have hc' := h.c1
  have hl : 1.97 ≤ lam H L b c := lam_HL h.b0 h.b1 h.c0
  have hD : -0.0181 ≤ (W H b - W L c) / 2 * q := by
    obtain ⟨u1, u2⟩ := abs_le.1 hqq
    simp only [W, wt, sl]
    rcases le_total 0 q with h | h
    · have : 0 ≤ (1.23 + 0.04 * b - (1 + 0.46 * c)) / 2 * q := mul_nonneg (by linarith) h
      linarith
    · have k1 : (1.23 + 0.04 * b - (1 + 0.46 * c)) / 2 ≤ 0.1202 := by linarith
      have k2 := mul_le_mul_of_nonneg_right k1 (neg_nonneg.2 h)
      linarith
  have hLn : X + Y - 1 ≤ s → 2 * (s - (X + Y - 1)) ≤
      Lneg H L * (√(gramD (X + Y - 1) X Y) + √(gramD s X Y)) := fun hvs =>
    low_HL h.set.v0 h.v1 h.P1 h.P0 (by linarith) (by linarith) (by linarith) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) h.e5 h.e6
  exact edge_gain (κ := 1.55) (Dst := 0.0181) (m := 0.40) h.set h.hX h.hY hl0 (by norm_num) (by linarith) hD
    (by norm_num) h.hq h.v1 h.P0 (by norm_num) (by norm_num) (by linarith) h.hup h.hcap hLn
    (by norm_num [Lneg]) (by norm_num [Lneg]) (by norm_num [Qneg]) (by norm_num [Qpos])

theorem gain_HH (hqs : 0 ≤ (b - c) * q) (hl0 : 0 < lam H H b c) (T1 : s ≤ 0.67) (T2 : s - (b + c) / 2 ≤ 0.41) : EdgeGain H H b c X Y s q := by
  have hyv := h.yv
  have hb := h.b0; have hb' := h.b1; have hc := h.c0; have hc' := h.c1
  have hl : 2.047 ≤ lam H H b c := by
    simp only [lam]
    rw [le_div_iff₀ h.y0]; linarith [h.y1]
  have hD : -0 ≤ (W H b - W H c) / 2 * q := by
    simp only [W, wt, sl]; linarith
  have hLn : X + Y - 1 ≤ s → 2 * (s - (X + Y - 1)) ≤
      Lneg H H * (√(gramD (X + Y - 1) X Y) + √(gramD s X Y)) := fun hvs =>
    low_HH h.set.v0 h.v1 h.P1 h.P0 (by linarith) (by linarith) (by linarith) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) h.e5 h.e6
  exact edge_gain (κ := 1.70) (Dst := 0) (m := 0.33) h.set h.hX h.hY hl0 (by norm_num) (by linarith) hD
    (by norm_num) h.hq h.v1 h.P0 (by norm_num) (by norm_num) (by linarith) h.hup h.hcap hLn
    (by norm_num [Lneg]) (by norm_num [Lneg]) (by norm_num [Qneg]) (by norm_num [Qpos])

theorem gain_FL (q1 : |q| ≤ |qq b c|) (q4 : c ≤ b → 0 ≤ q) (hl0 : 0 < lam F L b c) (T1 : s ≤ 0.671) (T2 : s - (b + c) / 2 ≤ 0.441) : EdgeGain F L b c X Y s q := by
  have hyv := h.yv
  have hb := h.b0; have hb' := h.b1; have hc := h.c0; have hc' := h.c1
  have hl : 2.047 ≤ lam F L b c := by
    simp only [lam]
    rw [le_div_iff₀ h.y0]; linarith [h.y1]
  have hD : -0.0255 ≤ (W F b - W L c) / 2 * q := by
    simp only [W, wt, sl]
    rcases le_total 0 q with h | h
    · have : 0 ≤ (1.46 + 0 * b - (1 + 0.46 * c)) / 2 * q := mul_nonneg (by linarith) h
      linarith
    · have hy : 0 < 2 * (1 - (b + c) / 2) := by linarith
      have hcb : -(c / (2 - c)) ≤ q := by
        rcases le_total c b with h' | h'
        · have := q4 h'
          have : 0 ≤ c / (2 - c) := div_nonneg hc (by linarith)
          linarith
        · have k1 : |qq b c| = (c - b) / (2 * (1 - (b + c) / 2)) := by
            unfold qq
            rw [abs_div, abs_of_pos hy, abs_of_nonpos (by linarith)]; congr 1; ring
          have k2 : (c - b) / (2 * (1 - (b + c) / 2)) ≤ c / (2 - c) := by
            rw [div_le_div_iff₀ hy (by linarith)]; nlinarith
          have k3 := abs_le.1 (q1.trans (k1.trans_le k2))
          exact k3.1
      have k4 : c / (2 - c) * (0.23 * (1 - c)) ≤ 0.0255 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
      have k5 := mul_le_mul_of_nonneg_right hcb (by linarith : 0 ≤ 0.23 * (1 - c))
      linarith
  have hLn : X + Y - 1 ≤ s → 2 * (s - (X + Y - 1)) ≤
      Lneg F L * (√(gramD (X + Y - 1) X Y) + √(gramD s X Y)) := fun hvs =>
    low_FL h.set.v0 h.v1 h.P1 h.P0 (by linarith) (by linarith) (by linarith) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) h.e5 h.e6
  exact edge_gain (κ := 1.70) (Dst := 0.0255) (m := 0.32) h.set h.hX h.hY hl0 (by norm_num) (by linarith) hD
    (by norm_num) h.hq h.v1 h.P0 (by norm_num) (by norm_num) (by linarith) h.hup h.hcap hLn
    (by norm_num [Lneg]) (by norm_num [Lneg]) (by norm_num [Qneg]) (by norm_num [Qpos])

end Facts

set_option maxHeartbeats 800000 in
theorem freeEdge (hSw : SwitchBounds) : FreeEdge := by
  intro i j k a b c t hrow hL ht htc hH
  obtain ⟨v1, v2, v3, v4, d1, d2, q1, q2, q3, q4, q5⟩ := refBounds a b c hL
  have hL' := hL
  obtain ⟨ha, ha', hb, hb', hc, hc', hs⟩ := hL'
  have X0 := Ch2C.ct_ge hc ha hc' ha'
  have Y0 := Ch2C.ct_ge ha hb ha' hb'
  have X1 : ct c a < 1 := by have := Ch2C.ct_le hc hc' ha ha'; linarith
  have Y1 : ct a b < 1 := by have := Ch2C.ct_le ha ha' hb hb'; linarith
  have t1 : ct b c < 1 := by have := Ch2C.ct_le hb hb' hc hc'; linarith
  have hv0 : 0 ≤ vv a b c := by linarith
  have hv1 : vv a b c ≤ 0.316 := by linarith
  have hpair : (j = L ∧ k = L) ∨ (j = H ∧ k = L) ∨ (j = H ∧ k = H) ∨ (j = F ∧ k = L) := by
    revert hrow; cases i <;> cases j <;> cases k <;> decide
  obtain ⟨hK2, hl1, hl2, hT1, hT2, tLL, tHL, tHH, tFL⟩ := hSw j k b c hpair hb hb' hc hc'
  have hl0 : 0 < lam j k b c := by linarith
  have hrl := Ch2C.row_labels hrow
  have hC1 : Cedge k i c a (ct c a) = 0 := Ch2C.Cedge_contact hSw hrl.2.2.2.2.1 hc hc' ha ha'
  have hC2 : Cedge i j a b (ct a b) = 0 := Ch2C.Cedge_contact hSw hrl.2.2.2.2.2 ha ha' hb hb'
  have hTe : ((W j b + W k c) / lam j k b c) ^ 3 = 1 + TE j k b c := by unfold TE; ring
  have hKl : 0 < (W j b + W k c) / lam j k b c := div_pos (by linarith) hl0
  -- `C` on the two sides of the switch
  have hCa : ∀ s, TE j k b c ≤ s → Cedge j k b c s = 0 := fun s hs' => by
    have hs1 : 0 ≤ 1 + s := by linarith
    have e3 : ((1 + s) ^ (1 / 3 : ℝ)) ^ 3 = 1 + s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs1]; norm_num
    have := cube_le (a := (W j b + W k c) / lam j k b c) (b := (1 + s) ^ (1 / 3 : ℝ)) (by positivity)
      (by rw [hTe, e3]; linarith)
    rw [div_le_iff₀ hl0] at this
    unfold Cedge; exact max_eq_right (by linarith)
  have hCb : ∀ s, -1 < s → s ≤ TE j k b c →
      Cedge j k b c s = W j b + W k c - lam j k b c * (1 + s) ^ (1 / 3 : ℝ) := fun s hs0 hs' => by
    have hs1 : 0 ≤ 1 + s := by linarith
    have e3 : ((1 + s) ^ (1 / 3 : ℝ)) ^ 3 = 1 + s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs1]; norm_num
    have := cube_le (a := (1 + s) ^ (1 / 3 : ℝ)) (b := (W j b + W k c) / lam j k b c) hKl.le
      (by rw [hTe, e3]; linarith)
    rw [le_div_iff₀ hl0] at this
    unfold Cedge; exact max_eq_left (by linarith)
  -- the case `s ≤ T`
  have main : ∀ s, -1 < s → s ≤ TE j k b c → 0 < gramD s (ct c a) (ct a b) →
      (s ≤ vv a b c → HeightGe 0.63 s (ct c a) (ct a b)) → ∃ D J : ℝ,
      let v := ct c a + ct a b - 1
      let q := (ct a b - ct c a) / (1 - v)
      let K := W j b + W k c
      let M := W i a + K / 2
      let δ := (W j b - W k c) / 2
      let f := Real.sqrt 2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3
      0.9428 ≤ J ∧ J ≤ 0.948 + 0.16 * v ∧
      -Lneg j k ≤ D ∧ D ≤ 0.26 + 1.2 * v ∧
      M * (Real.pi - Astar - f - 0.16 * q ^ 2) - (W i a + K) * Astar + δ * (J * q)
        + (price i j k * a + price j k i * b + price k i j * c)
        + (M - lam j k b c * (1 + v) ^ (1 / 3 : ℝ) - δ * q) * D
        + (if 0 ≤ D then Qpos j k else Qneg j k) * D ^ 2
        ≤ R i j k a b c s (ct c a) (ct a b) := by
    intro s hs0 hsT hD hHs
    have hR := refAngles sgnArctan (X := ct c a) (Y := ct a b) (by linarith) X1 (by linarith) Y1
      hv0 hv1 (by have := q1.trans q2; unfold qst vv at this; exact this)
    have hSet : Setup (ct c a) (ct a b) s :=
      ⟨by linarith, X1, by linarith, Y1, hv0, hs0, by linarith, hD⟩
    refine lower_of_gain ?_ (hCb s hs0 hsT) hC1 hC2 ?_ hR
    swap
    · have := Ch2C.W_pos i ha; linarith
    have hB := hR.2.1
    have h1v : 0 < 1 - vv a b c := by linarith
    have hq : ct a b - ct c a = qst a b c * (1 - (ct c a + ct a b - 1)) := by
      unfold qst vv; rw [div_mul_cancel₀]; unfold vv at h1v; exact h1v.ne'
    have e4 : 4 * ((1 - ct c a) * (1 - ct a b)) =
        (1 - (ct c a + ct a b - 1)) ^ 2 - (ct a b - ct c a) ^ 2 := by ring
    have hd1 : (ct a b - ct c a) ^ 2 ≤ 0.0169 := by
      have := abs_le.1 d2; nlinarith [this.1, this.2]
    have hd2 : (ct a b - ct c a) ^ 2 ≤ (ct c a + ct a b - 1) ^ 2 := sq_le_sq' (abs_le.1 d1).1 (abs_le.1 d1).2
    have hP : (1 - (ct c a + ct a b - 1)) ^ 2 - 0.0169 ≤ 4 * ((1 - ct c a) * (1 - ct a b)) := by
      rw [e4]; linarith
    have hP1 : 1 - 2 * (ct c a + ct a b - 1) ≤ 4 * ((1 - ct c a) * (1 - ct a b)) := by
      rw [e4]; linarith
    have F : Facts (ct c a) (ct a b) s b c (qst a b c) :=
      ⟨hSet, hB, hq, hv1, hP, hP1, by linarith, by linarith,
        fun h => dispUpper a b c s hL hs0 h (hHs h), fun h => negCap a b c s hL hs0 h (hHs h),
        v1, hb, hb', hc, hc'⟩
    have hqs : 0 ≤ (b - c) * qst a b c := by
      rcases le_total c b with h | h
      · exact mul_nonneg (by linarith) (q4 h).1
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (q5 h)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨T1, T2⟩ := tLL rfl rfl
      exact F.gain_LL hqs hl0 (hsT.trans T1.le) (by linarith only [hsT, T2])
    · obtain ⟨T1, T2⟩ := tHL rfl rfl
      exact F.gain_HL (q1.trans q2) hl0 (hsT.trans T1.le) (by linarith only [hsT, T2])
    · obtain ⟨T1, T2⟩ := tHH rfl rfl
      exact F.gain_HH hqs hl0 (hsT.trans T1.le) (by linarith only [hsT, T2])
    · obtain ⟨T1, T2⟩ := tFL rfl rfl
      exact F.gain_FL q1 (fun h => (q4 h).1) hl0 (hsT.trans T1.le) (by linarith only [hsT, T2])
  rcases le_total t (TE j k b c) with htT | htT
  · exact Or.inr (main t ht htT hH.1 fun _ => hH)
  · have hvT : ct c a + ct a b - 1 ≤ TE j k b c := by
      have : vv a b c ≤ TE j k b c := by linarith
      exact this
    rcases Ch2C.beyondSwitch hSw i j k a b c (TE j k b c) t hrow hL hvT htT htc
      (fun s h1 _ => hCa s h1) with h | h
    · exact Or.inl h
    · right
      have hvg : 0 < gramD (ct c a + ct a b - 1) (ct c a) (ct a b) := by
        rw [gram_at]
        have := mul_pos (mul_pos (sub_pos.2 X1) (sub_pos.2 Y1))
          (by linarith : 0 < 1 + (ct c a + ct a b - 1))
        rw [sub_self]; linarith
      have hD := Ch2C.gram_between hvg (Ch2C.gram_contact_pos hL) hvT hT2.le
      obtain ⟨D, J, hh1, hh2, hh3, hh4, hh5⟩ := main (TE j k b c) (by linarith) le_rfl hD
        (fun h' => by linarith)
      exact ⟨D, J, hh1, hh2, hh3, hh4, hh5.trans h⟩

end KeplerHand.Ch2B
