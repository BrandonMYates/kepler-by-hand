module

public import KeplerHand.Contracts.Hexagon
public import KeplerHand.Ch8A.CircleFacts
public import KeplerHand.Trig

/-! Chapter 8, the minima used in Sections 3 to 6 ("Work on the closed set `h ≥ .63`, fixing the
lifts"): `hhmMin`, the minimum of the `HHM` score over the admissible dots exists, by compactness.
`score_min` is the same statement for any labels. -/

@[expose] public section

open Real Set
namespace KeplerHand.Hex
open Lab Supported

theorem ex_pos (j k : Lab) : 0 < ex j k := by cases j <;> cases k <;> norm_num [ex]

theorem continuous_C (j k : Lab) (b c : ℝ) : Continuous (C j k b c) :=
  (continuous_const.sub (continuous_const.mul
    ((continuous_const.add continuous_id).rpow_const fun _ => .inr (ex_pos j k).le))).max
    continuous_const

theorem continuousAt_ang {f g h : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hf : ContinuousAt f p)
    (hg : ContinuousAt g p) (hh : ContinuousAt h p) (h1 : |g p| < 1) (h2 : |h p| < 1) :
    ContinuousAt (fun p => ang (f p) (g p) (h p)) p :=
  ContinuousAt.comp (f := fun p => (f p, g p, h p))
    (g := fun q : ℝ × ℝ × ℝ => ang q.1 q.2.1 q.2.2) (angContinuous _ _ _ h1 h2)
    (hf.prodMk (hg.prodMk hh))

theorem continuousAt_term (i j k : Lab) (a b c : ℝ) {f g h : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) (hh : ContinuousAt h p)
    (h0 : |f p| < 1) (h1 : |g p| < 1) (h2 : |h p| < 1) :
    ContinuousAt (fun p => term i j k a b c (f p) (g p) (h p)) p := by
  have A := continuousAt_ang hf hg hh h1 h2
  have B := continuousAt_ang hg hh hf h2 h0
  have D := continuousAt_ang hh hf hg h0 h1
  have E : ContinuousAt (fun p => C j k b c (f p)) p :=
    ContinuousAt.comp (g := C j k b c) (continuous_C j k b c).continuousAt hf
  unfold term sgnAng
  exact (((continuousAt_const.mul (A.sub continuousAt_const)).add continuousAt_const).sub
    (E.mul (((B.add D).sub A).div_const 2))).add
    (continuousAt_const.mul (continuousAt_const.sub hf))

theorem continuousAt_score (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ : ℝ) {p : ℝ × ℝ × ℝ}
    (b1 : |p.1| < 1) (b2 : |p.2.1| < 1) (b3 : |p.2.2| < 1) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => score l₁ l₂ l₃ u₁ u₂ u₃ p.1 p.2.1 p.2.2) p := by
  have f1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.1) p := continuousAt_fst
  have f2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1) p := by fun_prop
  have f3 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2) p := by fun_prop
  have t1 := continuousAt_term l₁ l₂ l₃ u₁ u₂ u₃ f1 f2 f3 b1 b2 b3
  have t2 := continuousAt_term l₂ l₃ l₁ u₂ u₃ u₁ f2 f3 f1 b2 b3 b1
  have t3 := continuousAt_term l₃ l₁ l₂ u₃ u₁ u₂ f3 f1 f2 b3 b1 b2
  unfold score
  exact (t1.add t2).add t3

/-- For any labels the score attains its minimum over the admissible dots with given lifts. -/
theorem score_min (l₁ l₂ l₃ : Lab) {u₁ u₂ u₃ t₁ t₂ t₃ : ℝ} (A : Adm u₁ u₂ u₃ t₁ t₂ t₃) :
    ∃ s₁ s₂ s₃, Adm u₁ u₂ u₃ s₁ s₂ s₃ ∧ ∀ r₁ r₂ r₃, Adm u₁ u₂ u₃ r₁ r₂ r₃ →
      score l₁ l₂ l₃ u₁ u₂ u₃ s₁ s₂ s₃ ≤ score l₁ l₂ l₃ u₁ u₂ u₃ r₁ r₂ r₃ := by
  obtain ⟨a1, a2, a3, as⟩ := A.toLifts
  have k1 := (contactSmall u₂ u₃ a2 a3 (by linarith)).2
  have k2 := (contactSmall u₃ u₁ a3 a1 (by linarith)).2
  have k3 := (contactSmall u₁ u₂ a1 a2 (by linarith)).2
  set c₁ := contact (1 + u₂) (1 + u₃) with hc1
  set c₂ := contact (1 + u₃) (1 + u₁) with hc2
  set c₃ := contact (1 + u₁) (1 + u₂) with hc3
  let S : Set (ℝ × ℝ × ℝ) := (Icc (-1) c₁ ×ˢ Icc (-1) c₂ ×ˢ Icc (-1) c₃) ∩
    {p | 2 * 0.63 ^ 2 * ((1 - p.1) * (1 - p.2.1) * (1 - p.2.2)) ≤
      (1 - 0.63 ^ 2) * gramD p.1 p.2.1 p.2.2}
  have hS : IsCompact S := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_le (by fun_prop) ?_)
    unfold gramD; fun_prop
  -- on the closed set the determinant is positive
  have adm : ∀ p ∈ S, Adm u₁ u₂ u₃ p.1 p.2.1 p.2.2 := by
    rintro ⟨x, y, z⟩ ⟨⟨hx, hy, hz⟩, H⟩
    simp only [mem_Icc, mem_ofPred_eq] at hx hy hz H
    have pos : 0 < (1 - x) * (1 - y) * (1 - z) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have HG : HeightGe 0.63 x y z := ⟨by nlinarith, H⟩
    obtain ⟨m1, m2, m3⟩ := neg_one_lt_of_height (by linarith) (by linarith) (by linarith) HG
    exact ⟨A.toLifts, m1, m2, m3, hx.2, hy.2, hz.2, HG⟩
  have mem : ∀ r₁ r₂ r₃, Adm u₁ u₂ u₃ r₁ r₂ r₃ → (r₁, r₂, r₃) ∈ S := fun r₁ r₂ r₃ B =>
    ⟨⟨⟨B.lo₁.le, B.le₁⟩, ⟨B.lo₂.le, B.le₂⟩, ⟨B.lo₃.le, B.le₃⟩⟩, B.height.2⟩
  have cont : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => score l₁ l₂ l₃ u₁ u₂ u₃ p.1 p.2.1 p.2.2) S := by
    intro p hp
    have B := adm p hp
    have b1 : |p.1| < 1 := abs_lt.2 ⟨B.lo₁, by linarith [B.le₁]⟩
    have b2 : |p.2.1| < 1 := abs_lt.2 ⟨B.lo₂, by linarith [B.le₂]⟩
    have b3 : |p.2.2| < 1 := abs_lt.2 ⟨B.lo₃, by linarith [B.le₃]⟩
    exact (continuousAt_score l₁ l₂ l₃ u₁ u₂ u₃ b1 b2 b3).continuousWithinAt
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn ⟨_, mem _ _ _ A⟩ cont
  refine ⟨p.1, p.2.1, p.2.2, adm p hp, fun r₁ r₂ r₃ B => ?_⟩
  exact isMinOn_iff.1 hmin (r₁, r₂, r₃) (mem r₁ r₂ r₃ B)

theorem hhmMin : HHMMin := fun _ _ _ _ _ _ A =>
  let ⟨s₁, s₂, s₃, h1, h2⟩ := score_min M H H A
  ⟨s₁, s₂, s₃, h1, h2⟩

end KeplerHand.Hex
