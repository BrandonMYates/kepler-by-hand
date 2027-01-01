module

public import KeplerHand.Ch3A.PairHHH
public import KeplerHand.Ch3A.PairLHH
public import KeplerHand.Trig
public import KeplerHand.Contracts.SupportedDefs

/-! `Supported.TwoContactsSuffice`: assembly from the pair curvatures. -/

@[expose] public section

open Real
namespace KeplerHand.Supported

lemma score_rot (τ : ℝ) (p : Lab → ℝ) (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) :
    score τ p l₂ l₃ l₁ u₂ u₃ u₁ t₂ t₃ t₁ = score τ p l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ := by
  unfold score; ring

lemma heightGe_rot {h a b c : ℝ} (H : HeightGe h a b c) : HeightGe h b c a := by
  obtain ⟨h1, h2⟩ := H
  refine ⟨by rw [gramD_rot]; exact h1, ?_⟩
  rw [gramD_rot]; linarith

/-- with positive Gram determinant and one dot in `(-1,1)` the others are in `(-1,1)` -/
lemma gt_of_gramD {a b c : ℝ} (H : 0 < gramD a b c) (a0 : -1 < a) (a1 : a < 1) :
    -1 < b ∧ -1 < c := by
  have k : 0 < 1 - a ^ 2 := by nlinarith
  have e1 : 0 < (1 - a ^ 2) * (1 - b ^ 2) := by unfold gramD at H; nlinarith [sq_nonneg (c - a * b)]
  have e2 : 0 < (1 - a ^ 2) * (1 - c ^ 2) := by unfold gramD at H; nlinarith [sq_nonneg (b - a * c)]
  have f1 := (pos_iff_pos_of_mul_pos e1).1 k
  have f2 := (pos_iff_pos_of_mul_pos e2).1 k
  constructor <;> nlinarith

lemma con {b c : ℝ} (b0 : 0 ≤ b) (c0 : 0 ≤ c) (h : b + c ≤ 0.26) :
    0.5 ≤ contact (1 + b) (1 + c) ∧ contact (1 + b) (1 + c) ≤ 0.63 :=
  ⟨(contactBounds b c b0 (by linarith) c0 (by linarith)).2.2.2.2.1, (contactSmall b c b0 c0 h).2⟩

/-- the two-contact hypothesis from the three rotations of one free side -/
lemma from_free {τ : ℝ} {p : Lab → ℝ} {l₁ l₂ l₃ : Lab} (f1 : FreeSideOK τ p l₁ l₂ l₃)
    (f2 : FreeSideOK τ p l₂ l₃ l₁) (f3 : FreeSideOK τ p l₃ l₁ l₂) {u₁ u₂ u₃ : ℝ}
    (L : Lifts u₁ u₂ u₃) (t₁ t₂ t₃ : ℝ) (h1 : t₁ ≤ contact (1 + u₂) (1 + u₃))
    (h2 : t₂ ≤ contact (1 + u₃) (1 + u₁)) (h3 : t₃ ≤ contact (1 + u₁) (1 + u₂))
    (H : HeightGe 0.63 t₁ t₂ t₃)
    (tc : t₁ = contact (1 + u₂) (1 + u₃) ∧ t₂ = contact (1 + u₃) (1 + u₁) ∨
      t₂ = contact (1 + u₃) (1 + u₁) ∧ t₃ = contact (1 + u₁) (1 + u₂) ∨
      t₃ = contact (1 + u₁) (1 + u₂) ∧ t₁ = contact (1 + u₂) (1 + u₃)) :
    0 ≤ score τ p l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ := by
  obtain ⟨a1, a2, a3, a4⟩ := L
  have c1 := con a2 a3 (by linarith)
  have c2 := con a3 a1 (by linarith)
  have c3 := con a1 a2 (by linarith)
  have H' := heightGe_rot H
  have H'' := heightGe_rot H'
  rcases tc with ⟨e1, e2⟩ | ⟨e2, e3⟩ | ⟨e3, e1⟩
  · have g := gt_of_gramD H.1 (by linarith) (by linarith)
    subst e1 e2
    rw [← score_rot, ← score_rot]
    exact f3 u₃ u₁ u₂ t₃ ⟨⟨a3, a1, a2, by linarith⟩, g.2, by linarith, g.1, h3, le_rfl, le_rfl, H''⟩
  · have g := gt_of_gramD H'.1 (by linarith) (by linarith)
    subst e2 e3
    exact f1 u₁ u₂ u₃ t₁ ⟨⟨a1, a2, a3, by linarith⟩, g.2, by linarith, g.1, h1, le_rfl, le_rfl, H⟩
  · have g := gt_of_gramD H''.1 (by linarith) (by linarith)
    subst e3 e1
    rw [← score_rot]
    exact f2 u₂ u₃ u₁ t₂ ⟨⟨a2, a3, a1, by linarith⟩, g.2, by linarith, g.1, h2, le_rfl, le_rfl, H'⟩

/-- numbers on an `HL` edge: `b` the lift of `H`, `c` that of `L` -/
lemma lam_facts {b c : ℝ} (b0 : 0 ≤ b) (c0 : 0 ≤ c) (h : b + c ≤ 0.26) :
    2.12 ≤ lamHL b c ∧ lamHL b c ≤ 2.312 ∧
      lamHL b c * (1.26 : ℝ) ^ (1 / 3 : ℝ) < 2.46 + 0.46 * c := by
  have r1 : 1 ≤ (1 + (b + c) / 2) ^ (1 / 3 : ℝ) := one_le_rpow (by linarith) (by norm_num)
  have r2 : (1 + (b + c) / 2) ^ (1 / 3 : ℝ) ≤ (1.13 : ℝ) ^ (1 / 3 : ℝ) :=
    rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have r3 : (1.13 : ℝ) ^ (1 / 3 : ℝ) < 1.0417 := by num_bound
  have r4 : (1.26 : ℝ) ^ (1 / 3 : ℝ) < 1.0802 := by num_bound
  have r5 : (0 : ℝ) < (1.26 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have l1 : lamHL b c ≤ 2.218 + 0.14 * b + 0.36 * c := by
    unfold lamHL; exact div_le_self (by linarith) r1
  refine ⟨?_, by linarith, ?_⟩
  · unfold lamHL; rw [le_div_iff₀ (by linarith)]; linarith
  · calc lamHL b c * (1.26 : ℝ) ^ (1 / 3 : ℝ)
        ≤ (2.218 + 0.14 * b + 0.36 * c) * 1.0802 := by gcongr
      _ < _ := by linarith

theorem twoContactsSuffice : TwoContactsSuffice := by
  constructor
  · intro p f1 f2 f3 u₁ u₂ u₃ t₁ t₂ t₃ A
    obtain ⟨⟨a1, a2, a3, a4⟩, -, -, -, h1, h2, h3, H⟩ := A
    have c1 := con a2 a3 (by linarith)
    have c2 := con a3 a1 (by linarith)
    have c3 := con a1 a2 (by linarith)
    obtain ⟨m1, m2, m3⟩ := lam_facts a3 a1 (by linarith)
    obtain ⟨n1, n2, n3⟩ := lam_facts a2 a1 (by linarith)
    have q1 := qual_HH (K := Wt .H u₂ + Wt .H u₃) (c := contact (1 + u₂) (1 + u₃))
      (by unfold Wt; linarith)
    have q2 := qual_HL (K := Wt .H u₃ + Wt .L u₁) (K₀ := 2.46 + 0.46 * u₁) (lam := lamHL u₃ u₁)
      (c := 0) (by linarith) (by unfold Wt; linarith) (by unfold Wt; linarith) m1 m2 m3
    have q3 := qual_HL (K := Wt .L u₁ + Wt .H u₂) (K₀ := 2.46 + 0.46 * u₁) (lam := lamHL u₂ u₁)
      (c := 0) (by linarith) (by unfold Wt; linarith) (by unfold Wt; linarith) n1 n2 n3
    have key := KeplerHand.twoContactsSuffice 0.63
      (-(Wt .L u₁ + Wt .H u₂ + Wt .H u₃) * Astar + p .L * u₁ + p .H * u₂ + p .H * u₃)
      _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)
      (continuous_Fb (by norm_num)) (continuous_Fb (by norm_num)) (continuous_Fb (by norm_num))
      (by fun_prop) (by fun_prop) (by fun_prop)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (pair_of_qual q1 q2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        c1.2 c2.2 c3.2) (pair_of_qual q2 q3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        c2.2 c3.2 c1.2)
      (pair_of_qual q3 q1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        c3.2 c1.2 c2.2)
    have e : ∀ t₁ t₂ t₃, score 0.295 p .L .H .H u₁ u₂ u₃ t₁ t₂ t₃ =
        (-(Wt .L u₁ + Wt .H u₂ + Wt .H u₃) * Astar + p .L * u₁ + p .H * u₂ + p .H * u₃)
        + (Fb (Wt .H u₂ + Wt .H u₃) (Wt .H u₂ + Wt .H u₃) 2.66 (1/4) t₁ * sgnAng t₁ t₂ t₃
            + 0.295 * (contact (1 + u₂) (1 + u₃) - t₁))
        + (Fb (Wt .H u₃ + Wt .L u₁) (2.46 + 0.46 * u₁) (lamHL u₃ u₁) (1/3) t₂ * sgnAng t₂ t₃ t₁
            + 0 * (0 - t₂))
        + (Fb (Wt .L u₁ + Wt .H u₂) (2.46 + 0.46 * u₁) (lamHL u₂ u₁) (1/3) t₃ * sgnAng t₃ t₁ t₂
            + 0 * (0 - t₃)) := by
      intro t₁ t₂ t₃
      have w := sum_weights (Wt .L u₁) (Wt .H u₂) (Wt .H u₃) t₁ t₂ t₃
      have k : Wt .H u₂ + Wt .H u₃ = 2.92 + 0.26 * (u₂ + u₃) := by unfold Wt; ring
      have c : ∀ t, Cf .H .H u₂ u₃ t = max (Wt .H u₂ + Wt .H u₃ - 2.66 * (1 + t) ^ (1/4 : ℝ)) 0 := by
        intro t; rw [k]; rfl
      simp only [score, Tf, Fb, c]
      simp only [Cf, CHL]
      linarith
    rw [e]
    refine key (fun t₁ t₂ t₃ h1 h2 h3 H tc => ?_) t₁ t₂ t₃ h1 h2 h3 H
    have := from_free f1 f2 f3 ⟨a1, a2, a3, a4⟩ t₁ t₂ t₃ h1 h2 h3 H tc
    rwa [e] at this
  · intro τ p τ0 τ1 f u₁ u₂ u₃ t₁ t₂ t₃ A
    obtain ⟨⟨a1, a2, a3, a4⟩, -, -, -, h1, h2, h3, H⟩ := A
    have c1 := con a2 a3 (by linarith)
    have c2 := con a3 a1 (by linarith)
    have c3 := con a1 a2 (by linarith)
    have τ2 : 0 ≤ τ := by linarith
    have k1 : 2.92 ≤ Wt .H u₂ + Wt .H u₃ := by unfold Wt; linarith
    have k2 : 2.92 ≤ Wt .H u₃ + Wt .H u₁ := by unfold Wt; linarith
    have k3 : 2.92 ≤ Wt .H u₁ + Wt .H u₂ := by unfold Wt; linarith
    have key := KeplerHand.twoContactsSuffice 0.63
      (-(Wt .H u₁ + Wt .H u₂ + Wt .H u₃) * Astar + p .H * u₁ + p .H * u₂ + p .H * u₃)
      _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)
      (continuous_Fb (by norm_num)) (continuous_Fb (by norm_num)) (continuous_Fb (by norm_num))
      (by fun_prop) (by fun_prop) (by fun_prop)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (pairHHH k1 k2 τ2 τ1 c1.2 c2.2 c3.2) (pairHHH k2 k3 τ2 τ1 c2.2 c3.2 c1.2)
      (pairHHH k3 k1 τ2 τ1 c3.2 c1.2 c2.2)
    have e : ∀ t₁ t₂ t₃, score τ p .H .H .H u₁ u₂ u₃ t₁ t₂ t₃ =
        (-(Wt .H u₁ + Wt .H u₂ + Wt .H u₃) * Astar + p .H * u₁ + p .H * u₂ + p .H * u₃)
        + (Fb (Wt .H u₂ + Wt .H u₃) (Wt .H u₂ + Wt .H u₃) 2.66 (1/4) t₁ * sgnAng t₁ t₂ t₃
            + -τ * (contact (1 + u₂) (1 + u₃) - t₁))
        + (Fb (Wt .H u₃ + Wt .H u₁) (Wt .H u₃ + Wt .H u₁) 2.66 (1/4) t₂ * sgnAng t₂ t₃ t₁
            + -τ * (contact (1 + u₃) (1 + u₁) - t₂))
        + (Fb (Wt .H u₁ + Wt .H u₂) (Wt .H u₁ + Wt .H u₂) 2.66 (1/4) t₃ * sgnAng t₃ t₁ t₂
            + -τ * (contact (1 + u₁) (1 + u₂) - t₃)) := by
      intro t₁ t₂ t₃
      have w := sum_weights (Wt .H u₁) (Wt .H u₂) (Wt .H u₃) t₁ t₂ t₃
      have c : ∀ b c t, Cf .H .H b c t = max (Wt .H b + Wt .H c - 2.66 * (1 + t) ^ (1/4 : ℝ)) 0 := by
        intro b c t
        have k : Wt .H b + Wt .H c = 2.92 + 0.26 * (b + c) := by unfold Wt; ring
        rw [k]; rfl
      simp only [score, Tf, Fb, c]
      linarith
    rw [e]
    refine key (fun t₁ t₂ t₃ h1 h2 h3 H tc => ?_) t₁ t₂ t₃ h1 h2 h3 H
    have := from_free f f f ⟨a1, a2, a3, a4⟩ t₁ t₂ t₃ h1 h2 h3 H tc
    rwa [e] at this

end KeplerHand.Supported
