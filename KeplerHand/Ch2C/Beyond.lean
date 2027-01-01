module

public import KeplerHand.Contracts.Ch2B
public import KeplerHand.Trig.Angles

/-! Chapter 2, section 5, "Beyond the switch".
`root_neg` is the displayed estimate at a root, `sign_once` the sign change of the derivative,
`gram_contact_pos` and `gram_between` the positivity of `D` between `v` and the contact dot,
`beyondSwitch` the conclusion that the minimum of (10) there is at an endpoint. -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

/-- no edge term beyond the switch and with one contact missing: see `beyondSwitch` -/
def BeyondSwitch : Prop := ∀ (i j k : Lab) (a b c T t : ℝ), Row i j k → Lifts a b c →
  ct c a + ct a b - 1 ≤ T → T ≤ t → t ≤ ct b c →
  (∀ s, T ≤ s → s ≤ ct b c → Cedge j k b c s = 0) →
  R i j k a b c (ct b c) (ct c a) (ct a b) ≤ R i j k a b c t (ct c a) (ct a b) ∨
  R i j k a b c T (ct c a) (ct a b) ≤ R i j k a b c t (ct c a) (ct a b)

/-- the sign polynomial of the derivative of (10) -/
def gs (Wi Wj Wk X Y s : ℝ) : ℝ := -Wi*(1 - s^2) + Wj*(Y - s*X) + Wk*(X - s*Y)

/-- strictly negative derivative at each root, for `W_j ≥ W_k` -/
lemma root_neg {Wi Wj Wk X Y s : ℝ} (hi : 0 < Wi) (hk : 0 < Wk) (hjk : Wk ≤ Wj)
    (h1 : s*Wj < Wk) (h2 : Y*Wj < Wi) (hr : gs Wi Wj Wk X Y s = 0) :
    2*Wi*s - Wj*X - Wk*Y < 0 := by
  have hj : 0 < Wj := hk.trans_le hjk
  obtain ⟨r, rfl⟩ : ∃ r, Wk = r*Wj := ⟨Wk/Wj, by field_simp⟩
  obtain ⟨o, rfl⟩ : ∃ o, Wi = o*Wj := ⟨Wi/Wj, by field_simp⟩
  have hsr : s < r := lt_of_mul_lt_mul_right h1 hj.le
  have hYo : Y < o := lt_of_mul_lt_mul_right h2 hj.le
  have hr1 : r ≤ 1 := le_of_mul_le_mul_right (by linarith) hj
  have hr0 : 0 < r := pos_of_mul_pos_left hk hj.le
  have ho : 0 < o := pos_of_mul_pos_left hi hj.le
  have hroot : (r - s)*(X + r*Y) = (1 - s^2)*o - (1 - r^2)*Y := by
    have : Wj*((r - s)*(X + r*Y) - ((1 - s^2)*o - (1 - r^2)*Y)) = 0 := by
      unfold gs at hr; linear_combination hr
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hj.ne'
    · linarith
  have key : (r + s)*o ≤ X + r*Y := by
    have : (r - s)*((r + s)*o) ≤ (r - s)*(X + r*Y) := by
      rw [hroot]; nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1 - r^2) (sub_nonneg.2 hYo.le)]
    exact le_of_mul_le_mul_left this (sub_pos.2 hsr)
  have : 2*o*s - X - r*Y < 0 := by nlinarith [mul_pos ho (sub_pos.2 hsr)]
  nlinarith [mul_pos hj (neg_pos.2 this)]

lemma gs_swap (Wi Wj Wk X Y s : ℝ) : gs Wi Wk Wj Y X s = gs Wi Wj Wk X Y s := by
  unfold gs; ring

/-- the sign polynomial can only change from positive to negative -/
lemma sign_once {Wi Wj Wk X Y T Z : ℝ} (hi : 0 < Wi) (hj : 0 < Wj) (hk : 0 < Wk)
    (h1 : ∀ s, T ≤ s → s ≤ Z → s*Wj < Wk ∧ s*Wk < Wj) (h2 : Y*Wj < Wi) (h3 : X*Wk < Wi)
    {s₁ s₂ : ℝ} (a1 : T ≤ s₁) (a2 : s₁ ≤ s₂) (a3 : s₂ ≤ Z) (hn : gs Wi Wj Wk X Y s₁ < 0) :
    gs Wi Wj Wk X Y s₂ < 0 := by
  by_contra hc
  push Not at hc
  have hcont : ContinuousOn (gs Wi Wj Wk X Y) (Set.Icc s₁ s₂) := by
    unfold gs; fun_prop
  obtain ⟨s, ⟨b1, b2⟩, hs⟩ := intermediate_value_Icc a2 hcont ⟨hn.le, hc⟩
  obtain ⟨h1a, h1b⟩ := h1 s (a1.trans b1) (b2.trans a3)
  have hd : 2*Wi*s - Wj*X - Wk*Y < 0 := by
    rcases le_total Wk Wj with h | h
    · exact root_neg hi hk h h1a h2 hs
    · have := root_neg (X := Y) (Y := X) hi hj h h1b h3 ((gs_swap ..).trans hs)
      linarith
  have e : gs Wi Wj Wk X Y s₁ = gs Wi Wj Wk X Y s + (2*Wi*s - Wj*X - Wk*Y)*(s₁ - s)
      + Wi*(s₁ - s)^2 := by unfold gs; ring
  nlinarith [mul_nonneg (neg_nonneg.2 hd.le) (sub_nonneg.2 b1), mul_nonneg hi.le (sq_nonneg (s₁ - s))]

/-- at three contacts `D = B/(4 ∏ xᵢ²)` with `B ≥ 2`, as in section 4 -/
lemma gram_contact_pos {a b c : ℝ} (h : Lifts a b c) :
    0 < gramD (ct b c) (ct c a) (ct a b) := by
  obtain ⟨ha, ha1, hb, hb1, hc, hc1, hs⟩ := h
  have e : gramD (ct b c) (ct c a) (ct a b) =
      (2 + ((1+a)^2-1) + ((1+b)^2-1) + ((1+c)^2-1)
        - ((1+a)^2-1)^2 - ((1+b)^2-1)^2 - ((1+c)^2-1)^2
        + ((1+a)^2-1)*((1+b)^2-1) + ((1+b)^2-1)*((1+c)^2-1) + ((1+c)^2-1)*((1+a)^2-1)) /
      (4*((1+a)^2*(1+b)^2*(1+c)^2)) := by
    unfold gramD ct contact; field_simp; ring
  rw [e]
  have d : ∀ u : ℝ, 0 ≤ u → u ≤ 0.26 → 0 ≤ (1+u)^2 - 1 ∧ (1+u)^2 - 1 ≤ 1 := by
    intro u h0 h1; constructor <;> nlinarith
  obtain ⟨p1, q1⟩ := d a ha ha1
  obtain ⟨p2, q2⟩ := d b hb hb1
  obtain ⟨p3, q3⟩ := d c hc hc1
  apply div_pos _ (by positivity)
  nlinarith [mul_nonneg p1 (sub_nonneg.2 q1), mul_nonneg p2 (sub_nonneg.2 q2),
    mul_nonneg p3 (sub_nonneg.2 q3), mul_nonneg p1 p2, mul_nonneg p2 p3, mul_nonneg p3 p1]

/-- `D` is concave in the free dot, hence positive between two dots where it is positive -/
lemma gram_between {X Y v z s : ℝ} (h0 : 0 < gramD v X Y) (h1 : 0 < gramD z X Y)
    (a1 : v ≤ s) (a2 : s ≤ z) : 0 < gramD s X Y := by
  rcases a1.eq_or_lt with rfl | b1
  · exact h0
  have hvz : 0 < z - v := by linarith
  have e : gramD s X Y * (z - v) = (z - s)*gramD v X Y + (s - v)*gramD z X Y
      + (s - v)*(z - s)*(z - v) := by unfold gramD; ring
  have : 0 < gramD s X Y * (z - v) := by
    rw [e]
    have := mul_pos (sub_pos.2 b1) h1
    have := mul_nonneg (sub_nonneg.2 a2) h0.le
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 b1.le) (sub_nonneg.2 a2)) hvz.le
    linarith
  exact pos_of_mul_pos_left this hvz.le

lemma ct_le {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 0.26) (hb : 0 ≤ b) (hb1 : b ≤ 0.26) :
    ct a b ≤ 0.63 + 0.216 * a := by
  unfold ct contact
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha hb, mul_nonneg ha (sub_nonneg.2 hb1), mul_nonneg ha (sub_nonneg.2 ha1),
    mul_nonneg (sub_nonneg.2 hb1) hb, mul_nonneg (mul_nonneg ha (sub_nonneg.2 ha1)) hb]
lemma ct_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 0.26) (hb1 : b ≤ 0.26) :
    1/2 ≤ ct a b := by
  unfold ct contact
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha hb, mul_nonneg ha (sub_nonneg.2 hb1)]
lemma ct_symm (a b : ℝ) : ct a b = ct b a := by unfold ct contact; congr 1 <;> ring

lemma W_pos (l : Lab) {u : ℝ} (hu : 0 ≤ u) : 0 < W l u := by
  cases l <;> simp only [W, wt, sl] <;> positivity

/-- `t W_l < W_m` at an edge: `.686 W < 1` except at `F`, where the other lift is used -/
lemma dot_W {l m : Lab} (h : (l ≠ F ∧ m ≠ F) ∨ l = L ∨ m = L) {u v t : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 0.26)
    (hv : 0 ≤ v) (hv1 : v ≤ 0.26) (t0 : 0 ≤ t) (ht : t ≤ ct u v) : t * W l u < W m v := by
  have h1 := ht.trans (ct_le hu hu1 hv hv1)
  have h2 := ht.trans ((ct_symm u v).le.trans (ct_le hv hv1 hu hu1))
  have hW := W_pos l hu
  cases l <;> cases m <;> simp at h <;> simp only [W, wt, sl] at hW ⊢ <;>
    nlinarith [mul_le_mul_of_nonneg_right h1 hW.le, mul_le_mul_of_nonneg_right h2 hW.le,
      mul_nonneg hu hv]

/-- the three contact edges carry no edge term, by (6) -/
lemma Cedge_contact (hS : SwitchBounds) {l m : Lab} (h : (l ≠ F ∧ m ≠ F) ∨ (l = L ∧ m = F) ∨
    (l = F ∧ m = L)) {b c : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26) :
    Cedge l m b c (ct b c) = 0 := by
  have main : ∀ l m b c, ((l = L ∧ m = L) ∨ (l = H ∧ m = L) ∨ (l = H ∧ m = H) ∨ (l = F ∧ m = L)) →
      0 ≤ b → b ≤ 0.26 → 0 ≤ c → c ≤ 0.26 → Cedge l m b c (ct b c) = 0 := by
    intro l m b c h hb hb1 hc hc1
    obtain ⟨_, h2, _, _, h5, _⟩ := hS l m b c h hb hb1 hc hc1
    have hl : 0 < lam l m b c := by linarith
    have hct := ct_ge hb hc hb1 hc1
    unfold Cedge
    apply max_eq_right
    have h6 : ((W l b + W m c) / lam l m b c)^3 ≤ ((1 + ct b c)^(1/3:ℝ))^3 := by
      rw [← Real.rpow_natCast ((1 + ct b c)^(1/3:ℝ)), ← Real.rpow_mul (by linarith)]
      unfold TE at h5; norm_num; linarith
    have h7 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h6
    rw [div_le_iff₀ hl] at h7
    linarith
  have sw : ∀ l m b c t, Cedge l m b c t = Cedge m l c b t := by
    intro l m b c t
    have : lam l m b c = lam m l c b := by cases l <;> cases m <;> simp only [lam] <;> ring_nf
    unfold Cedge; rw [this, add_comm (W l b)]
  cases l <;> cases m <;> simp at h
  · exact main _ _ _ _ (by simp) hb hb1 hc hc1
  · rw [sw, ct_symm]; exact main _ _ _ _ (by simp) hc hc1 hb hb1
  · rw [sw, ct_symm]; exact main _ _ _ _ (by simp) hc hc1 hb hb1
  · exact main _ _ _ _ (by simp) hb hb1 hc hc1
  · exact main _ _ _ _ (by simp) hb hb1 hc hc1
  · exact main _ _ _ _ (by simp) hb hb1 hc hc1

/-- the angle part of `R` as a function of the free dot -/
noncomputable def phi (Wi Wj Wk X Y s : ℝ) : ℝ :=
  Wi * ang s X Y + Wj * ang X Y s + Wk * ang Y s X

lemma phi_deriv {Wi Wj Wk X Y s : ℝ} (h : TriDots s X Y) :
    HasDerivAt (phi Wi Wj Wk X Y) (gs Wi Wj Wk X Y s / ((1 - s^2) * √(gramD s X Y))) s := by
  have h1 := (angDeriv₁ s X Y h).const_mul Wi
  have h2 := (angDeriv₃ X Y s h.rot).const_mul Wj
  have h3 := (angDeriv₂ Y s X h.rot.rot).const_mul Wk
  rw [gramD_rot s X Y] at h2
  rw [gramD_rot X Y s, gramD_rot s X Y] at h3
  have hs : 1 - s^2 ≠ 0 := by have := h.lo₁; have := h.hi₁; nlinarith
  have hD : √(gramD s X Y) ≠ 0 := (Real.sqrt_pos.2 h.pos).ne'
  refine ((h1.add h2).add h3).congr_deriv ?_
  unfold gs; field_simp

lemma row_labels {i j k : Lab} (h : Row i j k) :
    ((j ≠ F ∧ k ≠ F) ∨ j = L ∨ k = L) ∧ ((k ≠ F ∧ j ≠ F) ∨ k = L ∨ j = L) ∧
    ((j ≠ F ∧ i ≠ F) ∨ j = L ∨ i = L) ∧ ((k ≠ F ∧ i ≠ F) ∨ k = L ∨ i = L) ∧
    ((k ≠ F ∧ i ≠ F) ∨ (k = L ∧ i = F) ∨ (k = F ∧ i = L)) ∧
    ((i ≠ F ∧ j ≠ F) ∨ (i = L ∧ j = F) ∨ (i = F ∧ j = L)) := by
  cases i <;> cases j <;> cases k <;> revert h <;> decide

/-- **Beyond the switch**: the minimum of (10) is at an endpoint. -/
theorem beyondSwitch (hS : SwitchBounds) : BeyondSwitch := by
  intro i j k a b c T t hrow hL hvT hTt htc hC
  have hLL := hL
  obtain ⟨ha, ha1, hb, hb1, hc, hc1, _⟩ := hL
  have X0 := ct_ge hc ha hc1 ha1
  have Y0 := ct_ge ha hb ha1 hb1
  have X1 : ct c a < 1 := by have := ct_le hc hc1 ha ha1; linarith
  have Y1 : ct a b < 1 := by have := ct_le ha ha1 hb hb1; linarith
  have Z1 : ct b c < 1 := by have := ct_le hb hb1 hc hc1; linarith
  have hD3 := gram_contact_pos hLL
  obtain ⟨E1, E1', E2, E3, G2, G3⟩ := row_labels hrow
  have C2 := Cedge_contact hS G2 hc hc1 ha ha1
  have C3 := Cedge_contact hS G3 ha ha1 hb hb1
  have cj : ct a b * W j b < W i a := by
    refine dot_W E2 hb hb1 ha ha1 (by linarith) (ct_symm a b).le
  have ck : ct c a * W k c < W i a := dot_W E3 hc hc1 ha ha1 (by linarith) le_rfl
  have pi := W_pos i ha
  have pj := W_pos j hb
  have pk := W_pos k hc
  generalize hX : ct c a = X at *
  generalize hY : ct a b = Y at *
  generalize hZ : ct b c = Z at *
  have hv : 0 < gramD (X + Y - 1) X Y := by
    have e : gramD (X + Y - 1) X Y = 2*(X + Y)*(1 - X)*(1 - Y) := by unfold gramD; ring
    rw [e]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have tri : ∀ s, T ≤ s → s ≤ Z → TriDots s X Y := fun s h1 h2 =>
    ⟨by linarith, by linarith, by linarith, X1, by linarith, Y1,
      gram_between hv hD3 (hvT.trans h1) h2⟩
  have h1 : ∀ s, T ≤ s → s ≤ Z → s * W j b < W k c ∧ s * W k c < W j b := fun s h1 h2 =>
    ⟨dot_W E1 hb hb1 hc hc1 (by linarith) (h2.trans hZ.ge),
      dot_W E1' hc hc1 hb hb1 (by linarith) (h2.trans (hZ.ge.trans (ct_symm b c).le))⟩
  have hR : ∀ s, T ≤ s → s ≤ Z → R i j k a b c s X Y =
      phi (W i a) (W j b) (W k c) X Y s + (price i j k * a + price j k i * b + price k i j * c
        - (W i a + W j b + W k c) * Astar) := by
    intro s h1 h2
    unfold R term phi
    rw [hC s h1 h2, C2, C3]; ring
  rw [hR Z (hTt.trans htc) le_rfl, hR t hTt htc, hR T le_rfl (hTt.trans htc)]
  have hder : ∀ s, T ≤ s → s ≤ Z → 0 < (1 - s^2) * √(gramD s X Y) := fun s h1 h2 => by
    have h := tri s h1 h2
    exact mul_pos (by nlinarith [h.lo₁, h.hi₁]) (Real.sqrt_pos.2 h.pos)
  rcases lt_or_ge (gs (W i a) (W j b) (W k c) X Y t) 0 with hneg | hpos
  · left
    have : AntitoneOn (phi (W i a) (W j b) (W k c) X Y) (Set.Icc t Z) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t Z)
        (f' := fun s => gs (W i a) (W j b) (W k c) X Y s / ((1 - s^2) * √(gramD s X Y)))
      · exact fun s hs => (phi_deriv (tri s (hTt.trans hs.1) hs.2)).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (phi_deriv (tri s (hTt.trans hs.1.le) hs.2.le)).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact div_nonpos_of_nonpos_of_nonneg
          (sign_once pi pj pk h1 cj ck hTt hs.1.le hs.2.le hneg).le
          (hder s (hTt.trans hs.1.le) hs.2.le).le
    have := this ⟨le_rfl, htc⟩ ⟨htc, le_rfl⟩ htc
    linarith
  · right
    have : MonotoneOn (phi (W i a) (W j b) (W k c) X Y) (Set.Icc T t) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T t)
        (f' := fun s => gs (W i a) (W j b) (W k c) X Y s / ((1 - s^2) * √(gramD s X Y)))
      · exact fun s hs => (phi_deriv (tri s hs.1 (hs.2.trans htc))).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (phi_deriv (tri s hs.1.le (hs.2.le.trans htc))).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        refine div_nonneg ?_ (hder s hs.1.le (hs.2.le.trans htc)).le
        by_contra hc
        push Not at hc
        exact absurd (sign_once pi pj pk h1 cj ck hs.1.le hs.2.le htc hc) (not_lt.2 hpos)
    have := this ⟨le_rfl, hTt⟩ ⟨hTt, le_rfl⟩ hTt
    linarith

end KeplerHand.Ch2C
