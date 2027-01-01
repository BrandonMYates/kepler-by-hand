module

public import KeplerHand.Ch2C.Bridge
public import KeplerHand.Ch2C.Bound17
public import KeplerHand.Contracts.Numerics

/-! Chapter 2, section 7: formula (17). `LB` is the lower bound of `FreeEdge`, that is (10), (11)
and (13); `eq17` replaces `v` by `x`, `q_*` by `q`, and the cube roots by `1 + G(w)`. -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

/-- the lower bound of `FreeEdge` -/
noncomputable def LB (i j k : Lab) (a b c D J : ℝ) : ℝ :=
    let v := ct c a + ct a b - 1
    let q := (ct a b - ct c a) / (1 - v)
    let K := W j b + W k c
    let M := W i a + K / 2
    let δ := (W j b - W k c) / 2
    let f := Real.sqrt 2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3
    M * (Real.pi - Astar - f - 0.16 * q ^ 2) - (W i a + K) * Astar + δ * (J * q)
      + (price i j k * a + price j k i * b + price k i j * c)
      + (M - lam j k b c * (1 + v) ^ (1 / 3 : ℝ) - δ * q) * D
      + (if 0 ≤ D then Qpos j k else Qneg j k) * D ^ 2

/-- `λ = B/(1+p)^{1/3}` -/
lemma lam_eq {j k : Lab} (h : (j = L ∧ k = L) ∨ (j = H ∧ k = L) ∨ (j = H ∧ k = H) ∨ (j = F ∧ k = L))
    (b c : ℝ) : lam j k b c = BB j k b c / (1 + pp j k b c) ^ (1 / 3 : ℝ) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · norm_num [lam, BB, Bz, Bb, Bc, pp, PY, W, wt, sl]; ring
  · norm_num [lam, BB, Bz, Bb, Bc, pp, PY, W, wt, sl]; ring
  · norm_num [lam, BB, Bz, Bb, Bc, pp, PY]; ring
  · norm_num [lam, BB, Bz, Bb, Bc, pp, PY]

/-- the one-sided bounds `1 + G(w)` for the cube root -/
lemma cube_G (posL : Bool) {w D : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 0.316)
    (hD : if posL then 0 ≤ D else D ≤ 0) : (1 + w) ^ (1/3 : ℝ) * D ≤ (1 + GG posL w) * D := by
  cases posL
  · have := cube_lo h0 h1
    have e : 1 + GG false w = 1 + (1/3*w - 1/9*w^2) := by simp [GG, kG]; ring
    rw [e]; exact mul_le_mul_of_nonpos_right this (by simpa using hD)
  · have := cube_hi h0 h1
    have e : 1 + GG true w = 1 + (1/3*w - 93/1000*w^2) := by simp [GG, kG]; ring_nf
    rw [e]; exact mul_le_mul_of_nonneg_right this (by simpa using hD)

/-- **(17)** in its two parts: replacing `v` by `x` costs nothing, as `M f'(v) > .74 > |L| λ/3`. -/
lemma replace_v {Wi Wj Wk pl v x q J D l δ q2 S E Q : ℝ}
    (hA : Astar ≤ AB) (hWi : 0 ≤ Wi) (hWj : 0 ≤ Wj) (hWk : 0 ≤ Wk) (hM : 2 ≤ Wi + (Wj + Wk)/2)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 2.35) (hv : 0 ≤ v) (hvx : v ≤ x) (hx : x ≤ 0.316)
    (hD : -0.81 ≤ D) (hq : q^2 ≤ q2)
    (hS : l * (1 + x)^(1/3:ℝ) * D ≤ S * D) (hE : E ≤ δ*q*(J - D)) :
    Wi*(piB - 2*AB) - (Wj + Wk)*(3*AB - piB)/2 + pl
      - (Wi + (Wj + Wk)/2)*(ff x + 0.16*q2)
      + D*((Wi + (Wj + Wk)/2) - S) + Q*D^2 + E ≤
    (Wi + (Wj + Wk)/2) * (Real.pi - Astar - (Real.sqrt 2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3)
        - 0.16 * q ^ 2) - (Wi + (Wj + Wk)) * Astar + δ * (J * q) + pl
      + ((Wi + (Wj + Wk)/2) - l * (1 + v) ^ (1 / 3 : ℝ) - δ * q) * D + Q * D ^ 2 := by
  have hpi' : piB ≤ Real.pi := by have := Real.pi_gt_d20; unfold piB; linarith
  have h2 : Real.sqrt 2 / 3 ≤ RB := by
    have : Real.sqrt 2 ≤ 3*0.471404521 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    unfold RB; linarith
  set M := Wi + (Wj + Wk)/2 with hMd
  set r1 := (1 + v)^(1/3:ℝ)
  set r2 := (1 + x)^(1/3:ℝ)
  have c1 : r1^3 = 1 + v := cube_id (by linarith)
  have c2 : r2^3 = 1 + x := cube_id (by linarith)
  have g1 : 1 ≤ r1 := Real.one_le_rpow (by linarith) (by norm_num)
  have g2 : r1 ≤ r2 := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have g3 : 3*(r2 - r1) ≤ x - v := by
    have : x - v = (r2 - r1)*(r2^2 + r2*r1 + r1^2) := by linear_combination c1 - c2
    rw [this]
    nlinarith [mul_nonneg (sub_nonneg.2 g2) (by nlinarith : 0 ≤ r2^2 + r2*r1 + r1^2 - 3)]
  have f1 : 0.37*(x - v) ≤ ff x - ff v := by
    have : 0 ≤ RB - 0.37 - 0.1964*(x+v) + 0.103*(x^2+x*v+v^2) := by
      unfold RB
      nlinarith [sq_nonneg (x - 0.316), sq_nonneg (v - 0.316),
        mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 (hvx.trans hx))]
    unfold ff; nlinarith [mul_nonneg (sub_nonneg.2 hvx) this]
  have f2 : (Real.sqrt 2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3) ≤ ff v := by
    unfold ff; nlinarith [mul_nonneg hv (sub_nonneg.2 h2)]
  have f3 : M*(Real.sqrt 2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3) + 0.74*(x - v) ≤ M*ff x := by
    have := mul_le_mul_of_nonneg_left f1 (by linarith : 0 ≤ M)
    have := mul_le_mul_of_nonneg_left f2 (by linarith : 0 ≤ M)
    nlinarith [mul_nonneg (sub_nonneg.2 hM) (sub_nonneg.2 hvx)]
  have f4 : l*r1*D ≤ S*D + 0.74*(x - v) := by
    refine le_trans ?_ (add_le_add_left hS _)
    have k0 : 0 ≤ l*(r2 - r1) := mul_nonneg hl0 (sub_nonneg.2 g2)
    have k1 : l*(r2 - r1) ≤ 2.35*((x - v)/3) :=
      mul_le_mul hl1 (by linarith) (sub_nonneg.2 g2) (by norm_num)
    nlinarith [mul_nonneg k0 (by linarith : 0 ≤ D + 0.81)]
  have f5 : M*(0.16*q^2) ≤ M*(0.16*q2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have f6 := mul_nonneg hWi (sub_nonneg.2 hpi')
  have f7 := mul_nonneg hWi (sub_nonneg.2 hA)
  have f8 := mul_nonneg (add_nonneg hWj hWk) (sub_nonneg.2 hpi')
  have f9 := mul_nonneg (add_nonneg hWj hWk) (sub_nonneg.2 hA)
  have f10 : M*(Real.pi - Astar) - (Wi + (Wj+Wk))*Astar =
      Wi*(Real.pi - 2*Astar) - (Wj+Wk)*(3*Astar - Real.pi)/2 := by rw [hMd]; ring
  linear_combination f3 + f4 + f5 + hE + f6 + 2*f7 + f8/2 + 3/2*f9 - f10

lemma W_nonneg' (l : Lab) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ W l u := by
  cases l <;> simp only [W, wt, sl] <;> positivity

lemma row_edge {i j k : Lab} (h : Row i j k) :
    (j = L ∧ k = L) ∨ (j = H ∧ k = L) ∨ (j = H ∧ k = H) ∨ (j = F ∧ k = L) := by
  cases i <;> cases j <;> cases k <;> revert h <;> decide

set_option maxHeartbeats 2000000 in
/-- **(17)**. Either one-sided form may be used at `L = 0`. -/
theorem eq17 (hN : AstarBounds) {i j k : Lab} (hr : Row i j k) (posL : Bool) {a b c D J : ℝ}
    (h : Lifts a b c) (J0 : 0.9428 ≤ J) (J1 : J ≤ 0.948 + 0.16 * (ct c a + ct a b - 1))
    (hD : if posL then 0 ≤ D ∧ D ≤ 0.64 else -Lneg j k ≤ D ∧ D ≤ 0) :
    F17 posL i j k a b c D ≤ LB i j k a b c D J := by
  obtain ⟨v0, v1, v2⟩ := ref_pos h
  obtain ⟨s, hq, s0, s1, s2⟩ := ref_skew h
  obtain ⟨ha, ha1, hb, hb1, hc, hc1, hs⟩ := h
  have he := row_edge hr
  have ln : Lneg j k ≤ 0.81 := by unfold Lneg; split <;> norm_num
  have ln0 : 0 ≤ Lneg j k := by unfold Lneg; split <;> norm_num
  have Dl : -0.81 ≤ D := by cases posL <;> simp at hD <;> linarith [hD.1]
  have D2 : D ≤ 0.64 := by cases posL <;> simp at hD <;> linarith [hD.2]
  have JD : 0 ≤ J - D := by linarith
  have hx : a + (b+c)/2 - 11/5*a*((b+c)/2) = xr a b c := by unfold xr; ring
  rw [hx] at v1 v2
  have y0 : 0 ≤ (b+c)/2 := by linarith
  have y1 : (b+c)/2 ≤ 0.26 := by linarith
  have hd : 0 < 2 - b - c := by linarith
  -- `q_* = (b-c) s`, `0 ≤ s ≤ 1/(2(1-y))`
  have s3 : s ≤ 1 / (2 - b - c) := by rw [le_div_iff₀ hd]; linarith
  have qe : qr b c = (b - c) * (1 / (2 - b - c)) := by unfold qr; ring
  have hq2 : ((b-c)*s)^2 ≤ qr b c ^ 2 := by
    rw [qe, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0 s3 2) (sq_nonneg _)
  have pWi := (W_nonneg' i ha)
  have pWj := (W_nonneg' j hb)
  have pWk := (W_nonneg' k hc)
  have hM : 2 ≤ W i a + (W j b + W k c)/2 := by
    have w1 : ∀ l u, 0 ≤ u → 1 ≤ W l u := by
      intro l u hu; cases l <;> norm_num [W, wt, sl] <;> linarith
    linarith [w1 i a ha, w1 j b hb, w1 k c hc]
  -- the cube roots
  have p0 : 0 ≤ pp j k b c := by unfold pp; split_ifs <;> linarith
  have p1 : pp j k b c ≤ (b+c)/2 := by unfold pp; split_ifs <;> linarith
  have B0 : 0 ≤ BB j k b c ∧ BB j k b c ≤ 2.35 := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [BB, Bz, Bb, Bc] <;>
      constructor <;> linarith
  have rp : 1 ≤ (1 + pp j k b c)^(1/3:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have l0 : 0 ≤ lam j k b c := by rw [lam_eq he]; exact div_nonneg B0.1 (by linarith)
  have l1 : lam j k b c ≤ 2.35 := by rw [lam_eq he]; exact (div_le_self B0.1 rp).trans B0.2
  have xy : (b+c)/2 ≤ xr a b c := by
    unfold xr; nlinarith [mul_nonneg ha (by linarith : 0 ≤ 1 - 2.2*((b+c)/2))]
  have w0 : 0 ≤ ww j k a b c := div_nonneg (by linarith) (by linarith)
  have w1 : ww j k a b c ≤ 0.316 := by
    unfold ww; rw [div_le_iff₀ (by linarith)]; nlinarith
  have hw : 1 + ww j k a b c = (1 + xr a b c)/(1 + pp j k b c) := by
    unfold ww; have : 1 + pp j k b c ≠ 0 := by linarith
    field_simp; ring
  have hS : lam j k b c * (1 + xr a b c)^(1/3:ℝ) * D ≤
      (BB j k b c * (1 + GG posL (ww j k a b c))) * D := by
    have e : lam j k b c * (1 + xr a b c)^(1/3:ℝ) = BB j k b c * (1 + ww j k a b c)^(1/3:ℝ) := by
      rw [hw, Real.div_rpow (by linarith) (by linarith), lam_eq he]; ring
    rw [e, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (cube_G posL w0 w1 ?_) B0.1
    cases posL <;> simp at hD ⊢ <;> linarith [hD.1, hD.2]
  -- the skew term
  have hE : EE posL j k a b c D ≤ (W j b - W k c)/2*((b-c)*s)*(J - D) := by
    have hJ' : J ≤ 0.948 + 0.16 * xr a b c := by linarith
    have zero : 0 ≤ (W j b - W k c)/2*(b-c) → 0 ≤ (W j b - W k c)/2*((b-c)*s)*(J - D) := by
      intro h; have := mul_nonneg (mul_nonneg h s0) JD; linarith
    have like : ¬ Unl j k → 0 ≤ (W j b - W k c)/2*(b-c) := by
      intro hu
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · norm_num [W, wt, sl]; nlinarith [sq_nonneg (b-c)]
      · exact absurd (by decide) hu
      · norm_num [W, wt, sl]; nlinarith [sq_nonneg (b-c)]
      · exact absurd (by decide) hu
    have dpos : Unl j k → 0 ≤ (W j b - W k c)/2 := by
      rintro ⟨rfl | rfl, rfl⟩ <;> norm_num [W, wt, sl] <;> linarith
    unfold EE
    split_ifs with hbc
    · unfold Elt
      split_ifs with hu
      · have hδ := dpos hu
        have k1 : s*(J - D) ≤ 1/(2-b-c)*(0.948 + 0.16*xr a b c - D) :=
          mul_le_mul s3 (by linarith) JD (by positivity)
        have k2 := mul_le_mul_of_nonneg_left k1 (mul_nonneg hδ (sub_nonneg.2 hbc.le))
        rw [qe]; unfold dl; linarith
      · exact zero (like hu)
    · push Not at hbc
      have nn : 0 ≤ (W j b - W k c)/2*(b-c) := by
        by_cases hu : Unl j k
        · exact mul_nonneg (dpos hu) (sub_nonneg.2 hbc)
        · exact like hu
      unfold Ege
      split_ifs with hF
      · obtain ⟨rfl, rfl⟩ := hF
        have hk : k = L := by cases i <;> cases k <;> revert hr <;> decide
        subst hk
        have z1 : 1 - 3*a ≤ 2*((1-c)*s) := by
          have : s*(1-(b+c)/2) ≤ s*(1-c) := mul_le_mul_of_nonneg_left (by linarith) s0
          linarith
        have z2 : (1 - 3*a)*(0.9428 - D) ≤ 2*((1-c)*s)*(J - D) :=
          mul_le_mul z1 (by linarith) (by linarith)
            (mul_nonneg two_pos.le (mul_nonneg (by linarith) s0))
        have z3 : (W F b - W L c)/2 = 0.23*(1 - c) := by norm_num [W, wt, sl]; ring
        rw [z3]; nlinarith [mul_le_mul_of_nonneg_left z2 (sub_nonneg.2 hbc)]
      · exact zero nn
  have hQ : (if 0 ≤ D then Qpos j k else Qneg j k) * D^2 = QQ posL j k * D^2 := by
    cases posL
    · simp at hD
      split_ifs with h0
      · rw [le_antisymm hD.2 h0]; ring
      · rfl
    · simp at hD; rw [ite_eq_left hD.1]; rfl
  have hA : Astar ≤ AB := by have := hN.2; unfold AB; linarith
  have key := replace_v (pl := price i j k * a + price j k i * b + price k i j * c) (Q := QQ posL j k)
    hA pWi pWj pWk hM l0 l1 v0 v1 v2 Dl hq2 hS hE
  unfold LB
  simp only [hq, hQ]
  refine le_trans (le_of_eq ?_) key
  unfold F17 F17s NN
  have eM : MM i j k a b c = W i a + (W j b + W k c)/2 := by unfold MM M0 W; ring
  rw [eM]

end KeplerHand.Ch2C
