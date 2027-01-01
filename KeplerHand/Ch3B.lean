module

public import KeplerHand.Ch3B.FreeHH
public import KeplerHand.Ch3B.FreeHL
public import KeplerHand.Ch3A
public import KeplerHand.Ch2Angles

/-! Chapter 3 from "An HL side free" to the end, and the assembly of (S1). -/

@[expose] public section

open Real
namespace KeplerHand.Ch3B
open Supported

theorem trigLib : TrigLib where
  cosAng := KeplerHand.cosAng
  sinAng := KeplerHand.sinAng
  angRange := KeplerHand.angRange
  angDeriv₁ := KeplerHand.angDeriv₁
  sgnDeriv := KeplerHand.sgnDeriv
  sgnArctan := KeplerHand.sgnArctan
  sgnRange := KeplerHand.sgnRange
  sinSgn := KeplerHand.sinSgn
  height63 := KeplerHand.height63
  contactBounds := KeplerHand.contactBounds
  contactSlope := KeplerHand.contactSlope

/-! ### the exported bounds -/
theorem motionAbove : MotionAbove := by
  intro a b c t hl hv hsw
  have h := two_of_lifts trigLib hl
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [hl.h₂, hl.h₃]
  have h0 := h.v0
  have h2 := switch_hi (t := t) hy0 (by linarith [hl.h₁, hl.sum]) (by unfold vv at hv; linarith) (by linarith)
  have := above_core trigLib h hv h2
  unfold JJ LL FF vv
  rwa [show 1 + (Xc a c + Yc a b - 1) = Xc a c + Yc a b by ring]
theorem motionBelow : MotionBelow := by
  intro a b c t hA hv
  have := below_core trigLib (two_of_lifts trigLib hA.toLifts) hv hA.lo₁ hA.height
  unfold JJ LL FF vv
  rw [show 1 + (Xc a c + Yc a b - 1) = Xc a c + Yc a b by ring]
  exact ⟨this.1.trans (by norm_num), this.2⟩
theorem rightPosition : RightPosition := by
  intro a b c hl
  have h := two_of_lifts trigLib hl
  exact ⟨(F0_bounds h).1, (F0_bounds h).2, Z0_ge h⟩

/-! ### scores with one side free -/
theorem score_LHH (p : Lab → ℝ) (τ a b c t : ℝ) (hl : Lifts a b c) :
    score τ p .L .H .H a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))
      = VHH (1 + 0.72 * a) (p .L * a + p .H * (b + c)) τ b c
        (max (2.92 + 0.26 * (b + c) - 2.66 * (1 + t) ^ (1 / 4 : ℝ)) 0)
        (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) t := by
  have e1 := Cf_HL_zero trigLib hl.h₃ hl.h₁ (by linarith [hl.h₂, hl.sum])
  have e2 := Cf_LH_zero trigLib hl.h₁ hl.h₂ (by linarith [hl.h₃, hl.sum])
  unfold score VHH
  rw [e1, e2]
  have v := value_eq (1 + 0.72 * a) (1.46 + 0.26 * b) (1.46 + 0.26 * c) Astar
    (p .L * a + p .H * (b + c)) (Cf .H .H b c t) (τ * (contact (1 + b) (1 + c) - t)) t
    (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))
  simp only [Wt, Tf]
  simp only [Cf] at v ⊢
  linear_combination v

theorem score_HHH (p : Lab → ℝ) (τ a b c t : ℝ) (hl : Lifts a b c) :
    score τ p .H .H .H a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))
      = VHH (1.46 + 0.26 * a) (p .H * a + p .H * (b + c)) (-τ) b c
        (max (2.92 + 0.26 * (b + c) - 2.66 * (1 + t) ^ (1 / 4 : ℝ)) 0)
        (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) t := by
  have e1 := Cf_HH_zero trigLib hl.h₃ hl.h₁ (by linarith [hl.h₂, hl.sum])
  have e2 := Cf_HH_zero trigLib hl.h₁ hl.h₂ (by linarith [hl.h₃, hl.sum])
  unfold score VHH
  rw [e1, e2]
  have v := value_eq (1.46 + 0.26 * a) (1.46 + 0.26 * b) (1.46 + 0.26 * c) Astar
    (p .H * a + p .H * (b + c)) (Cf .H .H b c t) (-τ * (contact (1 + b) (1 + c) - t)) t
    (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))
  simp only [Wt, Tf]
  simp only [Cf] at v ⊢
  linear_combination v

theorem score_HHL (p : Lab → ℝ) (τ a b c t : ℝ) (hl : Lifts a b c) :
    score τ p .H .H .L a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))
      = VHL a b c (CHL b c t) (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) t
        - (3.92 + 0.26 * a + 0.26 * b + 0.72 * c) * Astar + p .H * (a + b) + p .L * c := by
  have e1 := Cf_LH_zero trigLib hl.h₃ hl.h₁ (by linarith [hl.h₂, hl.sum])
  have e2 := Cf_HH_zero trigLib hl.h₁ hl.h₂ (by linarith [hl.h₃, hl.sum])
  unfold score VHL
  rw [e1, e2]
  have v := value_eq (1.46 + 0.26 * a) (1.46 + 0.26 * b) (1 + 0.72 * c) Astar
    (p .H * (a + b) + p .L * c) (CHL b c t) 0 t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))
  simp only [Wt, Tf]
  simp only [Cf] at v ⊢
  linear_combination v

theorem score_rot (τ : ℝ) (p : Lab → ℝ) (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) :
    score τ p l₂ l₃ l₁ u₂ u₃ u₁ t₂ t₃ t₁ = score τ p l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ := by
  unfold score; ring
theorem Cf_symm (l m : Lab) (b c t : ℝ) : Cf l m b c t = Cf m l c b t := by
  cases l <;> cases m <;> simp only [Cf, lamLL, add_comm b c]
theorem Tf_symm (τ : ℝ) (o l m : Lab) (b c t : ℝ) : Tf τ o l m b c t = Tf τ o m l c b t := by
  cases o <;> cases l <;> cases m <;> simp only [Tf, contact_comm (1 + b) (1 + c)]
/-- the mirror image -/
theorem score_swap (τ : ℝ) (p : Lab → ℝ) (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) :
    score τ p l₁ l₃ l₂ u₁ u₃ u₂ t₁ t₃ t₂ = score τ p l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ := by
  unfold score
  rw [ang_swap t₁ t₂ t₃, ang_swap t₃ t₁ t₂, ang_swap t₂ t₃ t₁, sgnAng_swap t₁ t₂ t₃,
    sgnAng_swap t₃ t₁ t₂, sgnAng_swap t₂ t₃ t₁, Cf_symm l₃ l₂, Cf_symm l₂ l₁, Cf_symm l₁ l₃,
    Tf_symm τ l₁ l₃ l₂, Tf_symm τ l₃ l₂ l₁, Tf_symm τ l₂ l₁ l₃]
  ring

theorem admRot {u₁ u₂ u₃ t₁ t₂ t₃ : ℝ} (h : Adm u₁ u₂ u₃ t₁ t₂ t₃) :
    Adm u₂ u₃ u₁ t₂ t₃ t₁ :=
  { h₁ := h.h₂, h₂ := h.h₃, h₃ := h.h₁, sum := by linarith [h.sum]
    lo₁ := h.lo₂, lo₂ := h.lo₃, lo₃ := h.lo₁, le₁ := h.le₂, le₂ := h.le₃, le₃ := h.le₁
    height := by
      obtain ⟨h1, h2⟩ := h.height
      refine ⟨by rw [gramD_rot]; exact h1, ?_⟩
      rw [gramD_rot]; linarith }
theorem admSwap {u₁ u₂ u₃ t₁ t₂ t₃ : ℝ} (h : Adm u₁ u₂ u₃ t₁ t₂ t₃) :
    Adm u₁ u₃ u₂ t₁ t₃ t₂ :=
  { h₁ := h.h₁, h₂ := h.h₃, h₃ := h.h₂, sum := by linarith [h.sum]
    lo₁ := h.lo₁, lo₂ := h.lo₃, lo₃ := h.lo₂
    le₁ := by rw [contact_comm]; exact h.le₁
    le₂ := by rw [contact_comm]; exact h.le₃
    le₃ := by rw [contact_comm]; exact h.le₂
    height := by
      obtain ⟨h1, h2⟩ := h.height
      refine ⟨by rw [gramD_swap]; exact h1, ?_⟩
      rw [gramD_swap]; linarith }

theorem max_contact {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    max (2.92 + 0.26 * (b + c) - 2.66 * (1 + contact (1 + b) (1 + c)) ^ (1 / 4 : ℝ)) 0 = 0 :=
  Cf_HH_zero trigLib hb hc h

theorem freeLHH (h3 : ThreeContacts) : FreeSideOK 0.295 pr3 .L .H .H := by
  intro a b c t hA
  have hl := hA.toLifts
  have h := (h3 a b c hl).1
  rw [score_LHH _ _ _ _ _ _ hl] at h ⊢
  rw [max_contact hl.h₂ hl.h₃ (by linarith [hl.h₁, hl.sum])] at h
  exact VHH_L trigLib (two_of_lifts trigLib hl) hA.lo₁ hA.height hA.le₁ h

theorem freeHHH (h3 : ThreeContacts) :
    FreeSideOK 0.295 pr3 .H .H .H ∧ FreeSideHHH6 := by
  have key : ∀ a b c t, Adm a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) → _ :=
    fun a b c t hA => by
      have hl := hA.toLifts
      have h := (h3 a b c hl).2
      rw [score_HHH _ _ _ _ _ _ hl, max_contact hl.h₂ hl.h₃ (by linarith [hl.h₁, hl.sum])] at h
      exact VHH_H trigLib (two_of_lifts trigLib hl) hA.lo₁ hA.height hA.le₁ h
  constructor
  · intro a b c t hA
    rw [score_HHH _ _ _ _ _ _ hA.toLifts]; exact (key a b c t hA).1
  · intro a b c t hA
    rw [score_HHH _ _ _ _ _ _ hA.toLifts]; exact (key a b c t hA).2

theorem freeHHL (h3 : ThreeContacts) : FreeSideOK 0.295 pr3 .H .H .L := by
  intro a b c t hA
  have hl := hA.toLifts
  have h := (h3 c a b ⟨hl.h₃, hl.h₁, hl.h₂, by linarith [hl.sum]⟩).1
  rw [← score_rot, score_HHL _ _ _ _ _ _ hl,
    CHL_zero trigLib hl.h₂ hl.h₃ (by linarith [hl.h₁, hl.sum])] at h
  rw [score_HHL _ _ _ _ _ _ hl]
  have := VHL_ge trigLib (two_of_lifts trigLib hl) hA.lo₁ hA.height hA.le₁
  unfold Xc Yc at this
  linarith

theorem freeHLH (h3 : ThreeContacts) : FreeSideOK 0.295 pr3 .H .L .H := by
  intro a b c t hA
  have h := freeHHL h3 a c b t (by
    have := admSwap hA
    rwa [contact_comm (1 + b), contact_comm (1 + a) (1 + c)])
  rw [← score_swap, contact_comm (1 + c), contact_comm (1 + a) (1 + b)]
  exact h

theorem freeSides (h3 : ThreeContacts) : FreeSides :=
  ⟨freeLHH h3, (freeHHH h3).1, freeHHL h3, freeHLH h3⟩

/-! ### (S1) -/
theorem s1_of (h1 : EasyCases) (h3 : ThreeContacts) (h2 : Supported.TwoContactsSuffice) : S1 := by
  obtain ⟨f1, f2, f3, f4⟩ := freeSides h3
  have hL := h2.1 pr3 f1 f3 f4
  have hH := h2.2 0.295 pr3 le_rfl (by norm_num) f2
  intro l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ hA
  cases l₁ <;> cases l₂ <;> cases l₃
  · exact (h1 _ _ _ _ _ _ hA).1
  · rw [← score_rot, ← score_rot]; exact (h1 _ _ _ _ _ _ (admRot (admRot hA))).2
  · rw [← score_rot]; exact (h1 _ _ _ _ _ _ (admRot hA)).2
  · exact hL _ _ _ _ _ _ hA
  · exact (h1 _ _ _ _ _ _ hA).2
  · rw [← score_rot]; exact hL _ _ _ _ _ _ (admRot hA)
  · rw [← score_rot, ← score_rot]; exact hL _ _ _ _ _ _ (admRot (admRot hA))
  · exact hH _ _ _ _ _ _ hA

/-- (S1), from the triangle inequality of Chapter 2. -/
theorem s1 (hT : Ch2.TriangleIneq) : S1 :=
  s1_of (Ch3A.easyCases hT) (Ch3A.threeContacts Ch2.angleSum7) Ch3A.twoContactsSuffice
/-- the `HHH` row of (B1) with one side free, for Chapter 6 -/
theorem freeSideHHH6 : FreeSideHHH6 :=
  (freeHHH (Ch3A.threeContacts Ch2.angleSum7)).2

end KeplerHand.Ch3B

#print axioms KeplerHand.Ch3B.s1
#print axioms KeplerHand.Ch3B.freeSideHHH6
#print axioms KeplerHand.Ch3B.motionAbove
#print axioms KeplerHand.Ch3B.motionBelow
#print axioms KeplerHand.Ch3B.rightPosition
