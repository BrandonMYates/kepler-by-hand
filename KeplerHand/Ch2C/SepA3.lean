module

public import KeplerHand.Ch2C.SepA2

/-! Chapter 2, section 7: `F ≥ F(a,0,0) + F(0,b,c) - F(0,0,0) + κ a y`, from (19), (20) and the
skew term. -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

lemma row_elim {P : Lab → Lab → Lab → Prop} (h0 : P L L L) (h1 : P H L L) (h2 : P L H L)
    (h3 : P H H L) (h4 : P L H H) (h5 : P H H H) (h6 : P F L L) (h7 : P L F L)
    {i j k : Lab} (hr : Row i j k) : P i j k := by
  simp only [Row, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption

lemma M0_ge {i j k : Lab} (hr : Row i j k) : 2 ≤ M0 i j k ∧ (PY j k → 2.23 ≤ M0 i j k) :=
  row_elim (P := fun i j k => 2 ≤ M0 i j k ∧ (PY j k → 2.23 ≤ M0 i j k))
    (by norm_num [M0, wt, PY]) (by norm_num [M0, wt, PY]) (by norm_num [M0, wt, PY])
    (by norm_num [M0, wt, PY]) (by norm_num [M0, wt, PY]) (by norm_num [M0, wt, PY])
    (by norm_num [M0, wt, PY]) (by norm_num [M0, wt, PY]) hr

/-- the first loss after (20), both cases of the constant in (19) -/
lemma main_split {i j k : Lab} (hr : Row i j k) {a b c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 0.26)
    (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26) (hz : a + (b+c)/2 ≤ 0.39) :
    (if PY j k then 2.14 else 1.89) * (a * ((b+c)/2)) ≤
      DA (fun a b c => -(MM i j k a b c * (ff (xr a b c) + 0.16 * qr b c ^ 2))) a b c := by
  have hy : 0 ≤ (b+c)/2 := by linarith
  have hay := mul_nonneg ha hy
  obtain ⟨m2, m3⟩ := M0_ge hr
  obtain ⟨si0, si1⟩ := sl_mem i
  obtain ⟨sj0, sj1⟩ := sl_mem j
  obtain ⟨sk0, sk1⟩ := sl_mem k
  have h := eq19 (S := (sl j * b + sl k * c)/2) m2 si0 si1 (by positivity)
    (by nlinarith [mul_nonneg hb (sub_nonneg.2 sj1), mul_nonneg hc (sub_nonneg.2 sk1)])
    ha ha1 hy hz (qr_sq hb hb1 hc hc1)
  have hj : 0 < jz (a + (b+c)/2) := by unfold jz; linarith
  have key : ∀ m v : ℝ, m ≤ M0 i j k → ((m = 2 ∧ v = 1.89) ∨ (m = 2.115 ∧ v = 2.02) ∨
      (m = 2.23 ∧ v = 2.14)) → v ≤ jz (a + (b+c)/2) * (M0 i j k + 0.46 * (a + (b+c)/2))
        - 0.92 * RB - 0.16 * 0.1725 * 0.46 := by
    intro m v hm hv
    have h1 := eq19_num (z := a + (b+c)/2) (by linarith) hz hv
    nlinarith [mul_le_mul_of_nonneg_left hm hj.le]
  have h2 : (if PY j k then (2.14:ℝ) else 1.89) ≤ jz (a + (b+c)/2) *
      (M0 i j k + 0.46 * (a + (b+c)/2)) - 0.92 * RB - 0.16 * 0.1725 * 0.46 := by
    split_ifs with hp
    · exact key 2.23 _ (m3 hp) (by simp)
    · exact key 2 _ m2 (by simp)
  refine (mul_le_mul_of_nonneg_right h2 hay).trans (h.trans (le_of_eq ?_))
  have q0 : qr 0 0 = 0 := by simp [qr]
  have f0 : ff 0 = 0 := by simp [ff]
  have x1 : xr a 0 0 = a := by simp [xr]
  have x2 : xr 0 b c = (b+c)/2 := by simp [xr]
  have x3 : xr 0 0 0 = 0 := by simp [xr]
  simp only [DA, MM, q0, x1, x2, x3, f0]
  unfold xr; ring

/-- (20) -/
lemma N_split {i j k : Lab} (hr : Row i j k) (posL : Bool) {a b c : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 0.26) (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26)
    (hz : a + (b+c)/2 ≤ 0.39) :
    0 ≤ DA (NN posL i j k) a b c ∧
    DA (NN posL i j k) a b c ≤ (if PY j k then 2.37 else 2.16) * (a * ((b+c)/2)) := by
  have hy : 0 ≤ (b+c)/2 := by linarith
  have hy1 : (b+c)/2 ≤ 0.26 := by linarith
  have hk : kG posL = 0.093 ∨ kG posL = 1/9 := by cases posL <;> simp [kG]
  have x1 : xr a 0 0 = a := by simp [xr]
  have x2 : xr 0 b c = (b+c)/2 := by simp [xr]
  have x3 : xr 0 0 0 = 0 := by simp [xr]
  by_cases hp : PY j k
  · have hB : 2.212 ≤ Bz j k ∧ BB j k b c ≤ 2.218 * (1 + (b+c)/2) ∧
        0 ≤ Bb j k * b + Bc j k * c ∧ Bb j k * b + Bc j k * c ≤ 0.72 * ((b+c)/2) := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [Bz, BB, Bb, Bc] <;>
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    have h := eq20_y hk ha ha1 hy hy1 hB.1 (by have := hB.2.1; unfold BB at this; linarith)
      hB.2.2.1 hB.2.2.2
    have e : DA (NN posL i j k) a b c = Bz j k * (1 + (a/3 - kG posL * a^2))
        + (Bz j k + (Bb j k * b + Bc j k * c)) * (1 + (0/3 - kG posL * 0^2))
        - (Bz j k + (Bb j k * b + Bc j k * c)) * (1 + ((a + (b+c)/2 - 2.2*a*((b+c)/2) - (b+c)/2)
            / (1 + (b+c)/2)/3 - kG posL * ((a + (b+c)/2 - 2.2*a*((b+c)/2) - (b+c)/2)
            / (1 + (b+c)/2))^2)) - Bz j k := by
      simp only [DA, NN, MM, BB, GG, ww, pp, hp, ite_true, x1, x2, x3]
      rw [show xr a b c = a + (b+c)/2 - 2.2*a*((b+c)/2) from rfl]
      simp only [sub_self, zero_div, add_zero, mul_zero, sub_zero, div_one]
      ring
    rw [e]
    simp only [hp, ite_true]
    exact h
  · have hB : 1.81 ≤ BB j k b c ∧ BB j k b c ≤ 2.13 ∧
        -0.368 * ((b+c)/2) ≤ Bb j k * b + Bc j k * c ∧
        Bb j k * b + Bc j k * c ≤ 0.665 * ((b+c)/2) := by
      revert hp
      refine row_elim (P := fun i j k => ¬ PY j k → 1.81 ≤ BB j k b c ∧ BB j k b c ≤ 2.13 ∧
        -0.368 * ((b+c)/2) ≤ Bb j k * b + Bc j k * c ∧
        Bb j k * b + Bc j k * c ≤ 0.665 * ((b+c)/2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr <;> intro hp
      all_goals first | exact absurd (by decide) hp | skip
      all_goals norm_num [BB, Bz, Bb, Bc]
      all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    unfold BB at hB
    have h := eq20_zero hk ha hy hz (B0 := Bz j k) (β := Bb j k * b + Bc j k * c)
      (by linarith [hB.1]) (by linarith [hB.2.1]) hB.2.2.1 hB.2.2.2
    have e : DA (NN posL i j k) a b c = Bz j k * (1 + (a/3 - kG posL * a^2))
        + (Bz j k + (Bb j k * b + Bc j k * c)) * (1 + ((b+c)/2/3 - kG posL * ((b+c)/2)^2))
        - (Bz j k + (Bb j k * b + Bc j k * c)) * (1 + ((a + (b+c)/2 - 2.2*a*((b+c)/2))/3
            - kG posL * (a + (b+c)/2 - 2.2*a*((b+c)/2))^2)) - Bz j k := by
      simp only [DA, NN, MM, BB, GG, ww, pp, hp, ite_false, x1, x2, x3]
      rw [show xr a b c = a + (b+c)/2 - 2.2*a*((b+c)/2) from rfl]
      ring
    rw [e]
    simp only [hp, ite_false]
    exact h

/-- the bound for the loss of `E` per `ay`: `.023` on `HL`, `.043` on `FL`, and `.651` in row 7
with `L ≥ 0` -/
noncomputable def eloss (posL : Bool) (j k : Lab) : ℝ :=
  if j = H ∧ k = L then 0.023 else if j = F ∧ k = L then (if posL then 0.651 else 0.043) else 0

lemma E_split {i j k : Lab} (hr : Row i j k) (posL : Bool) {a b c D : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26)
    (hL : posL = true → 0 ≤ D ∧ D ≤ 0.64) :
    -eloss posL j k * (a * ((b+c)/2)) ≤ DA (fun a b c => EE posL j k a b c D) a b c := by
  have hy : 0 ≤ (b+c)/2 := by linarith
  have hay := mul_nonneg ha hy
  have x2 : xr 0 b c = (b+c)/2 := by simp [xr]
  have e0 : 0 ≤ eloss posL j k := by unfold eloss; split_ifs <;> norm_num
  have z0 : ∀ a, EE posL j k a 0 0 D = 0 := by intro a; simp [EE, Ege]
  simp only [DA, z0]
  by_cases hbc : b < c
  · simp only [EE, hbc, ite_true, Elt]
    by_cases hu : Unl j k
    · simp only [hu, ite_true]
      have hd : 0 ≤ dl j k b c ∧ 0.16 * 1.15 * dl j k b c ≤ eloss posL j k := by
        obtain ⟨h | h, rfl⟩ := hu <;> subst h
        · constructor <;> norm_num [dl, W, wt, sl, eloss] <;> linarith
        · refine ⟨by norm_num [dl, W, wt, sl]; linarith, ?_⟩
          have : 0.16 * 1.15 * dl F L b c ≤ 0.043 := by norm_num [dl, W, wt, sl]; linarith
          refine this.trans ?_
          cases posL <;> norm_num [eloss]
      have h := skew_lt hd.1 (qr_bounds hb hb1 hc hc1).2 ha hy (by linarith)
      have h2 := mul_le_mul_of_nonneg_right hd.2 hay
      rw [x2]
      rw [show xr a b c = a + (b+c)/2 - 2.2*a*((b+c)/2) from rfl]
      linarith
    · simp only [hu, ite_false]; nlinarith
  · simp only [EE, hbc, ite_false, Ege]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      have hk : k = L := by revert hr; cases i <;> cases k <;> decide
      subst hk
      obtain ⟨l0, l1⟩ := hL rfl
      have : eloss true F L = 0.651 := by norm_num [eloss]
      rw [this]
      have t : a * ((b - c) * (0.9428 - D)) ≤ a * (2 * ((b+c)/2) * 0.9428) := by
        refine mul_le_mul_of_nonneg_left ?_ ha
        push Not at hbc
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith
    · nlinarith

/-- **First separate `a`** -/
theorem sepA {i j k : Lab} (hr : Row i j k) (posL : Bool) {a b c D : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 0.26) (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26)
    (hz : a + (b+c)/2 ≤ 0.39) (hD : Llo posL j k ≤ D) (hD1 : D ≤ Lhi posL) :
    F17 posL i j k a 0 0 D + F17 posL i j k 0 b c D - F17 posL i j k 0 0 0 D
      + kap18 posL j k * (a * ((b+c)/2)) ≤ F17 posL i j k a b c D := by
  have hy : 0 ≤ (b+c)/2 := by linarith
  have hay := mul_nonneg ha hy
  have h1 := main_split hr ha ha1 hb hb1 hc hc1 hz
  obtain ⟨h2, h3⟩ := N_split hr posL ha ha1 hb hb1 hc hc1 hz
  have h4 := E_split hr posL (D := D) ha hb hb1 hc hc1 (by
    rintro rfl; simpa [Llo, Lhi] using And.intro hD hD1)
  have e : F17 posL i j k a b c D - (F17 posL i j k a 0 0 D + F17 posL i j k 0 b c D
      - F17 posL i j k 0 0 0 D) =
      DA (fun a b c => -(MM i j k a b c * (ff (xr a b c) + 0.16 * qr b c ^ 2))) a b c
      + D * DA (NN posL i j k) a b c + DA (fun a b c => EE posL j k a b c D) a b c := by
    simp only [F17, F17s, DA, W]; ring
  -- the numerical conclusion, per `ay`
  have n1 : kap18 posL j k * (a * ((b+c)/2)) ≤ ((if PY j k then 2.14 else 1.89)
      - eloss posL j k) * (a * ((b+c)/2)) + D * DA (NN posL i j k) a b c := by
    cases posL
    · -- `L ≤ 0`
      have d0 : D ≤ 0 := by simpa [Lhi] using hD1
      have d1 : -Lneg j k ≤ D := by simpa [Llo] using hD
      have l0 : 0 ≤ Lneg j k := by unfold Lneg; split <;> norm_num
      have t1 : -Lneg j k * ((if PY j k then 2.37 else 2.16) * (a * ((b+c)/2))) ≤
          D * DA (NN false i j k) a b c := by
        nlinarith [mul_le_mul_of_nonneg_right d1 h2, mul_le_mul_of_nonneg_left h3 l0]
      have t2 : kap18 false j k ≤ (if PY j k then 2.14 else 1.89) - eloss false j k
          - Lneg j k * (if PY j k then 2.37 else 2.16) :=
        row_elim (P := fun _ j k => kap18 false j k ≤ (if PY j k then 2.14 else 1.89)
          - eloss false j k - Lneg j k * (if PY j k then 2.37 else 2.16))
          (by norm_num [kap18, Llo, Lneg, PY, eloss]) (by norm_num [kap18, Llo, Lneg, PY, eloss])
          (by norm_num [kap18, Llo, Lneg, PY, eloss]) (by norm_num [kap18, Llo, Lneg, PY, eloss])
          (by norm_num [kap18, Llo, Lneg, PY, eloss]) (by norm_num [kap18, Llo, Lneg, PY, eloss])
          (by norm_num [kap18, Llo, Lneg, PY, eloss]) (by norm_num [kap18, Llo, Lneg, PY, eloss]) hr
      nlinarith [mul_le_mul_of_nonneg_right t2 hay]
    · -- `L ≥ 0`
      have d0 : 0 ≤ D := by simpa [Llo] using hD
      have t1 := mul_nonneg d0 h2
      have t2 : kap18 true j k ≤ (if PY j k then 2.14 else 1.89) - eloss true j k :=
        row_elim (P := fun _ j k => kap18 true j k ≤ (if PY j k then 2.14 else 1.89)
          - eloss true j k)
          (by norm_num [kap18, Llo, PY, eloss]) (by norm_num [kap18, Llo, PY, eloss])
          (by norm_num [kap18, Llo, PY, eloss]) (by norm_num [kap18, Llo, PY, eloss])
          (by norm_num [kap18, Llo, PY, eloss]) (by norm_num [kap18, Llo, PY, eloss])
          (by norm_num [kap18, Llo, PY, eloss]) (by norm_num [kap18, Llo, PY, eloss]) hr
      nlinarith [mul_le_mul_of_nonneg_right t2 hay]
  linarith

end KeplerHand.Ch2C
