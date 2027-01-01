module

public import KeplerHand.Ch8A.Above
public import KeplerHand.Ch8A.Assembly
public import KeplerHand.Ch8A.Min
public import KeplerHand.Ch8A.Sum
public import KeplerHand.Ch3A.Two
public import KeplerHand.HexHHM.S5c
public import KeplerHand.HexHHM.S6
public import KeplerHand.Ch8C.Main

/-! Chapter 8, last assembly.

* `score_HexHHM`: the `HHM` score of `Contracts/HexHHM.lean` (Sections 3, 5, 6) is that of (R2)
* `isMin_iff`: the two notions of minimum agree
* `hhmMoveHH_of`, `faceHHM_of`: the row `HHM` from Sections 2 to 6
* `r2_final`: (R2); `ringsImpossible_of`: none of the three rings occurs -/

@[expose] public section

namespace KeplerHand.Hex
open Supported (Lifts Adm)
open Lab

theorem K_sub_max (K p : ℝ) : max (K - p) 0 = K - min K p := by
  rcases le_total K p with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]

/-- `HexHHM.score` lists the `HM` dots as `X = t₃`, `Y = t₂`. -/
theorem score_HexHHM (a b c t X Y : ℝ) :
    HexHHM.score a b c t X Y = score M H H a b c t Y X := by
  have k1 : W H b + W H c = HexHHM.KHH b c := by simp only [W, wt, sl, HexHHM.KHH]; ring
  have k2 : W H c + W M a = HexHHM.KHM c a := by simp only [W, wt, sl, HexHHM.KHM]; ring
  have k3 : W M a + W H b = HexHHM.KHM b a := by simp only [W, wt, sl, HexHHM.KHM]; ring
  have l2 : lam H M c a = HexHHM.lamHM c a := rfl
  have l3 : lam M H a b = HexHHM.lamHM b a := rfl
  unfold score term C
  rw [k1, k2, k3, l2, l3, K_sub_max, K_sub_max, K_sub_max, ang_eq_sgn t Y X, ang_eq_sgn Y X t,
    ang_eq_sgn X t Y, sgnAng_swap' t X Y, sgnAng_swap' Y t X, sgnAng_swap' X Y t,
    contact_comm (1 + a) (1 + b)]
  unfold HexHHM.score HexHHM.base HexHHM.FHH HexHHM.FHM
  simp only [lam, ex, eps, pr, W, wt, sl]
  simp only [HexHHM.KHH, HexHHM.KHM]
  ring

theorem lifts_iff (a b c : ℝ) : HexHHM.Lifts a b c ↔ Lifts a b c :=
  ⟨fun h => ⟨h.ha, h.hb, h.hc, h.sum⟩, fun h => ⟨h.h₁, h.h₂, h.h₃, h.sum⟩⟩

theorem contact_lt_one {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    contact (1 + b) (1 + c) < 1 := by
  have := (Supported.contact_free_le trigLib (a := 0) (b := b) (c := c)
    ⟨le_rfl, hb, hc, by linarith⟩).2.2
  linarith

theorem adm_iff {a b c : ℝ} (hL : Lifts a b c) (t X Y : ℝ) :
    Adm a b c t Y X ↔ HexHHM.Feas a b c t X Y := by
  have ha := hL.h₁; have hb := hL.h₂; have hc := hL.h₃; have hs := hL.sum
  constructor
  · intro h
    exact ⟨h.le₁, by rw [contact_comm]; exact h.le₃, h.le₂, HexHHM.HeightGe_swap h.height⟩
  · intro h
    have H := HexHHM.HeightGe_swap h.height
    obtain ⟨p1, p2, p3⟩ := neg_one_lt_of_height
      (h.ht.trans_lt (contact_lt_one hb hc (by linarith)))
      (h.hY.trans_lt (contact_lt_one hc ha (by linarith)))
      (h.hX.trans_lt (contact_lt_one hb ha (by linarith))) H
    exact ⟨hL, p1, p2, p3, h.ht, h.hY, by rw [contact_comm]; exact h.hX, H⟩

theorem isMin_iff {a b c : ℝ} (hL : Lifts a b c) (t X Y : ℝ) :
    IsMinHHM a b c t Y X ↔ HexHHM.IsMin a b c t X Y := by
  constructor
  · intro h
    refine ⟨(adm_iff hL _ _ _).1 h.adm, fun t' X' Y' h' => ?_⟩
    rw [score_HexHHM, score_HexHHM]
    exact h.le _ _ _ ((adm_iff hL _ _ _).2 h')
  · intro h
    refine ⟨(adm_iff hL _ _ _).2 h.1, fun s₁ s₂ s₃ h' => ?_⟩
    rw [← score_HexHHM, ← score_HexHHM]
    exact h.2 _ _ _ ((adm_iff hL _ _ _).1 h')

theorem hhmMoveHH_of (h : HexHHM.Section3) : HHMMoveHH := by
  intro a b c t Y X hm
  have hL := hm.adm.toLifts
  rcases h a b c t X Y ((lifts_iff _ _ _).2 hL) ((isMin_iff hL _ _ _).1 hm) with e | ⟨e1, e2⟩
  · exact .inl e
  · exact .inr ⟨e2, by rw [e1, contact_comm]⟩

/-- Section 4 in the form of `Contracts/Hexagon.lean` gives the one of `Contracts/HexHHM.lean`,
where the active branch includes the switch. -/
theorem section4_of (h : HHMBothActive) : HexHHM.Section4 := by
  intro a b c t X Y hl hm ht hX hY
  have hL := (lifts_iff _ _ _).1 hl
  obtain ⟨h1, h2⟩ := h a b c t Y X ((isMin_iff hL _ _ _).2 hm) ht hY
    (by rw [contact_comm]; exact hX)
  unfold Active at h1 h2
  simp only [W, wt, sl] at h1 h2
  unfold HexHHM.Active HexHHM.lamHM HexHHM.KHM
  constructor <;> linarith

/-- The row `HHM`: a minimum exists; Section 3 and the case of two contacts leave `HH` in contact
and two free active `HM` edges, which Sections 5 and 6 treat. -/
theorem faceHHM_of (h2 : HHMTwoContacts) (s3 : HexHHM.Section3) (s4 : HexHHM.Section4) :
    Face M H H := by
  intro a b c t₁ t₂ t₃ hA
  obtain ⟨t, Y, X, hm⟩ := hhmMin _ _ _ _ _ _ hA
  refine le_trans ?_ (hm.le _ _ _ hA)
  have hL := hA.toLifts
  have hl := (lifts_iff _ _ _).2 hL
  have hm' := (isMin_iff hL _ _ _).1 hm
  rcases hhmMoveHH_of s3 _ _ _ _ _ _ hm with e | e
  · rcases hm.adm.le₂.eq_or_lt with e2 | l2
    · exact h2 _ _ _ _ _ _ hm.adm (.inr (.inr ⟨e, e2⟩))
    rcases hm.adm.le₃.eq_or_lt with e3 | l3
    · exact h2 _ _ _ _ _ _ hm.adm (.inr (.inl ⟨e, e3⟩))
    have l3' : X < contact (1 + b) (1 + a) := by rw [contact_comm]; exact l3
    obtain ⟨a1, a2⟩ := s4 a b c t X Y hl hm' e l3' l2
    rw [← score_HexHHM]
    exact HexHHM.section6 a b c t X Y hl hm'.1 e a1 a2
      (HexHHM.section5 a b c t X Y hl hm' e l3' l2 a1 a2)
  · exact h2 _ _ _ _ _ _ hm.adm (.inl e)

/-- **(R2)**. -/
theorem r2_final (hS : Supported.S1) (h6 : Supported.FreeSideHHH6) (h7 : Ch2.AngleSum7)
    (h8 : Ch2.AngleOne8) (hB : HexBelow) (s3 : HexHHM.Section3) : R2 := by
  have three := hmxThree h7 h8 contactBounds
  have m1 := freeMHH hS
  have m2 := freeHHM hB.2.1 m1
  exact ⟨faceHHH Supported.twoContactsSuffice h6, faceHHM_of (hhmTwoContacts m1 m2) s3 (section4_of hhmBothActive),
    faceHMX hmxPair (freeXHM hB.2.2 three) (freeHMX three) (freeMHX hB.1 three)⟩

/-- **Chapter 8.** None of the three rings occurs with `U ≤ .26`. -/
theorem ringsImpossible_of (hS : Supported.S1) (h6 : Supported.FreeSideHHH6)
    (h7 : Ch2.AngleSum7) (h8 : Ch2.AngleOne8) (hB : HexBelow) (s3 : HexHHM.Section3) :
    RingsImpossible :=
  ringsImpossible (r2_final hS h6 h7 h8 hB s3)

end KeplerHand.Hex
#print axioms KeplerHand.Hex.ringsImpossible_of
