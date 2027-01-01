module

public import KeplerHand.Contracts.Hexagon
public import KeplerHand.HexHHM.S3Main
public import KeplerHand.HexHHM.S3R7
public import KeplerHand.HexHHM.S3Short
public import KeplerHand.HexHHM.S5c
public import KeplerHand.HexHHM.S6

/-! Chapter 8 (Hexagon.tex), Sections 3, 5 and 6: parts Ch8B and Ch8D.
`HexHHM.section3`, `section5`, `section6` are the three sections in the form of
`Contracts/HexHHM.lean`; `Hex.hhmMoveHH` and `Hex.hhmBottom` restate them for the contracts of
`Contracts/Hexagon.lean`. -/

@[expose] public section

open Real
namespace KeplerHand

theorem HexHHM.section3 : HexHHM.Section3 :=
  HexHHM.section3_of HexHHM.smallZ HexHHM.r7 HexHHM.shortBare

namespace Hex
open Lab

theorem sub_max_eq (K l : ℝ) : K - max (K - l) 0 = min K l := by
  rcases le_total K l with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

/-- The `HHM` row of (R2) in the two notations. -/
theorem score_eq_hhm (a b c t X Y : ℝ) :
    score M H H a c b t X Y = HexHHM.score a b c t X Y := by
  have e1 : W H c + W H b = HexHHM.KHH b c := by unfold W wt sl HexHHM.KHH; ring
  have e2 : W H b + W M a = HexHHM.KHM b a := by unfold W wt sl HexHHM.KHM; ring
  have e3 : W M a + W H c = HexHHM.KHM c a := by unfold W wt sl HexHHM.KHM; ring
  have f1 : C H H c b t = HexHHM.KHH b c - HexHHM.FHH b c t := by
    unfold HexHHM.FHH; rw [← sub_max_eq, ← e1]; simp only [C, lam, ex]; ring
  have f2 : C H M b a X = HexHHM.KHM b a - HexHHM.FHM b a X := by
    unfold HexHHM.FHM HexHHM.lamHM; rw [← sub_max_eq, ← e2]; simp only [C, lam, ex]; ring
  have f3 : C M H a c Y = HexHHM.KHM c a - HexHHM.FHM c a Y := by
    unfold HexHHM.FHM HexHHM.lamHM; rw [← sub_max_eq, ← e3]; simp only [C, lam, ex]; ring
  have s := sum_weights (W M a) (W H c) (W H b) t X Y
  rw [e1, e2, e3] at s
  unfold score term HexHHM.score HexHHM.base
  rw [f1, f2, f3, contact_comm (1 + c) (1 + b), contact_comm (1 + a) (1 + c)]
  simp only [pr, eps]
  have w1 : W M a = 0.98 + 0.72 * a := rfl
  have w2 : W H b = 1.46 + 0.26 * b := rfl
  have w3 : W H c = 1.46 + 0.26 * c := rfl
  have s' : W M a * (ang t X Y - Astar) + W H c * (ang X Y t - Astar) + W H b * (ang Y t X - Astar)
      = HexHHM.KHH b c * sgnAng t X Y + HexHHM.KHM b a * sgnAng X Y t
        + HexHHM.KHM c a * sgnAng Y t X
        - ((0.98 + 0.72 * a) + (1.46 + 0.26 * b) + (1.46 + 0.26 * c)) * Astar := by
    rw [← s, ← w1, ← w2, ← w3]; ring
  linear_combination s'

private theorem lifts_iff {a b c : ℝ} (h : Supported.Lifts a c b) : HexHHM.Lifts a b c :=
  ⟨h.h₁, h.h₃, h.h₂, by linarith [h.sum]⟩

theorem feas_of_adm {a b c t X Y : ℝ} (h : Supported.Adm a c b t X Y) : HexHHM.Feas a b c t X Y :=
  ⟨by rw [contact_comm]; exact h.le₁, h.le₂, by rw [contact_comm]; exact h.le₃, h.height⟩

/-- A contact dot is below `1`. -/
private theorem contact_lt_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ 0.26) :
    contact (1 + a) (1 + b) < 1 := lt_of_le_of_lt (contactSmall a b ha hb h).2 (by norm_num)

/-- The lower bounds `-1 < t` in `Adm` follow from the rest. -/
theorem adm_of_feas {a b c t X Y : ℝ} (hl : Supported.Lifts a c b) (h : HexHHM.Feas a b c t X Y) :
    Supported.Adm a c b t X Y := by
  have h1 := hl.h₁; have h2 := hl.h₂; have h3 := hl.h₃; have h4 := hl.sum
  obtain ⟨r, x₁, x₂, x₃, r0, r1, -, rfl, rfl, rfl⟩ := circleExists 0.63 t X Y (by norm_num)
    (by norm_num) (h.ht.trans_lt (contact_lt_one h3 h2 (by linarith)))
    (h.hX.trans_lt (contact_lt_one h3 h1 (by linarith)))
    (h.hY.trans_lt (contact_lt_one h2 h1 (by linarith))) h.height
  have r0' : 0 < r := by linarith
  exact { toLifts := hl
          lo₁ := circT_gt r0' r1 _, lo₂ := circT_gt r0' r1 _, lo₃ := circT_gt r0' r1 _
          le₁ := by rw [contact_comm]; exact h.ht
          le₂ := h.hX
          le₃ := by rw [contact_comm]; exact h.hY
          height := h.height }

theorem isMin_of {a b c t X Y : ℝ} (h : IsMinHHM a c b t X Y) : HexHHM.IsMin a b c t X Y :=
  ⟨feas_of_adm h.adm, fun t' X' Y' h' => by
    rw [← score_eq_hhm, ← score_eq_hhm]
    exact h.le t' X' Y' (adm_of_feas h.adm.toLifts h')⟩

/-- **Section 3** -/
theorem hhmMoveHH : HHMMoveHH := by
  intro a c b t X Y h
  rcases HexHHM.section3 a b c t X Y (lifts_iff h.adm.toLifts) (isMin_of h) with h1 | ⟨h1, h2⟩
  · left; rw [contact_comm]; exact h1
  · right; exact ⟨h1, by rw [contact_comm]; exact h2⟩

/-- **Sections 5 and 6** -/
theorem hhmBottom : HHMBottom := by
  intro a c b t X Y h h1 h2 h3 a1 a2
  have hl := lifts_iff h.adm.toLifts
  have hm := isMin_of h
  rw [contact_comm] at h1 h3
  have b1 : HexHHM.Active b a X := by
    have := a1.le; unfold HexHHM.Active HexHHM.lamHM HexHHM.KHM; unfold W wt sl at this; linarith
  have b2 : HexHHM.Active c a Y := by
    have := a2.le; unfold HexHHM.Active HexHHM.lamHM HexHHM.KHM; unfold W wt sl at this; linarith
  rw [score_eq_hhm]
  exact HexHHM.section6 a b c t X Y hl hm.1 h1 b1 b2
    (HexHHM.section5 a b c t X Y hl hm h1 h2 h3 b1 b2)

end Hex
end KeplerHand
