module

public import KeplerHand.Contracts.Hexagon
public import KeplerHand.Contracts.Trig

/-! Chapter 8, assembly of (R2) from its parts. The three rows are `HHH` (Chapters 3 and 6),
`HMX` (Section 2) and `HHM` (Sections 2 to 6). -/

@[expose] public section

namespace KeplerHand.Hex
open Supported (Lifts Adm)
open Lab

theorem HeightGe.rot' {h a b c : ℝ} (H : HeightGe h a b c) : HeightGe h b c a := by
  obtain ⟨h1, h2⟩ := H
  refine ⟨by rw [gramD_rot]; exact h1, ?_⟩
  rw [gramD_rot]; linarith [h2]
theorem HeightGe.swap' {h a b c : ℝ} (H : HeightGe h a b c) : HeightGe h a c b := by
  obtain ⟨h1, h2⟩ := H
  refine ⟨by rw [gramD_swap]; exact h1, ?_⟩
  rw [gramD_swap]; linarith [h2]
theorem admRot {u₁ u₂ u₃ t₁ t₂ t₃ : ℝ} (H : Adm u₁ u₂ u₃ t₁ t₂ t₃) : Adm u₂ u₃ u₁ t₂ t₃ t₁ :=
  ⟨⟨H.h₂, H.h₃, H.h₁, by linarith [H.sum]⟩, H.lo₂, H.lo₃, H.lo₁, H.le₂, H.le₃, H.le₁,
    HeightGe.rot' H.height⟩
theorem admSwap {u₁ u₂ u₃ t₁ t₂ t₃ : ℝ} (H : Adm u₁ u₂ u₃ t₁ t₂ t₃) : Adm u₁ u₃ u₂ t₁ t₃ t₂ :=
  ⟨⟨H.h₁, H.h₃, H.h₂, by linarith [H.sum]⟩, H.lo₁, H.lo₃, H.lo₂,
    by rw [contact_comm]; exact H.le₁, by rw [contact_comm]; exact H.le₃,
    by rw [contact_comm]; exact H.le₂, HeightGe.swap' H.height⟩

/-- the two orders of the endpoints of the free side -/
theorem FreeSide.swap {i j k : Lab} (h : FreeSide i j k) : FreeSide i k j := by
  intro a b c t H
  have := h a c b t (by
    have := admSwap H
    rwa [contact_comm (1 + a) (1 + b), contact_comm (1 + c) (1 + a)] at this)
  rw [← score_swap]
  rwa [contact_comm (1 + c) (1 + a), contact_comm (1 + a) (1 + b)]

/-- Any two contacts: rotate the free side to the first place. -/
theorem two_contacts {l₁ l₂ l₃ : Lab} (h₁ : FreeSide l₁ l₂ l₃) (h₂ : FreeSide l₂ l₃ l₁)
    (h₃ : FreeSide l₃ l₁ l₂) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) (H : Adm u₁ u₂ u₃ t₁ t₂ t₃)
    (hc : t₂ = contact (1 + u₃) (1 + u₁) ∧ t₃ = contact (1 + u₁) (1 + u₂) ∨
      t₁ = contact (1 + u₂) (1 + u₃) ∧ t₃ = contact (1 + u₁) (1 + u₂) ∨
      t₁ = contact (1 + u₂) (1 + u₃) ∧ t₂ = contact (1 + u₃) (1 + u₁)) :
    0 ≤ score l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h₁ _ _ _ _ H
  · rw [← score_rot]; exact h₂ _ _ _ _ (admRot H)
  · rw [← score_rot, ← score_rot]; exact h₃ _ _ _ _ (admRot (admRot H))

theorem faceHMX (hp : HMXPair) (h₁ : FreeSide X H M) (h₂ : FreeSide H M X) (h₃ : FreeSide M H X) :
    FaceHMX :=
  hp (two_contacts h₁ h₂ h₃.swap)

theorem hhmTwoContacts (h₁ : FreeSide M H H) (h₂ : FreeSide H H M) : HHMTwoContacts :=
  two_contacts h₁ h₂ h₂.swap

/-- For `HHH` the score is the one of Chapter 3 with `τ = .325` and the price `.875`. -/
theorem score_HHH (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) : score H H H u₁ u₂ u₃ t₁ t₂ t₃ =
    Supported.score 0.325 (fun _ => 0.875) .H .H .H u₁ u₂ u₃ t₁ t₂ t₃ := by
  have e : ∀ b c : ℝ, W H b + W H c = 2.92 + 0.26 * (b + c) := by
    intro b c; simp only [W, wt, sl]; ring
  simp only [score, term, Supported.score, C, e, lam, ex, pr, eps, Supported.Cf, Supported.Tf]
  simp only [W, wt, sl, Supported.Wt]
  ring

theorem faceHHH (h : Supported.TwoContactsSuffice) (h6 : Supported.FreeSideHHH6) :
    Face H H H := by
  intro u₁ u₂ u₃ t₁ t₂ t₃ hA
  rw [score_HHH]
  exact h.2 _ _ (by norm_num) le_rfl h6 _ _ _ _ _ _ hA

theorem faceHHM (hmin : HHMMin) (h2 : HHMTwoContacts) (h3 : HHMMoveHH) (h4 : HHMBothActive)
    (h5 : HHMBottom) : Face M H H := by
  intro u₁ u₂ u₃ t₁ t₂ t₃ hA
  obtain ⟨s₁, s₂, s₃, hm⟩ := hmin _ _ _ _ _ _ hA
  refine le_trans ?_ (hm.le _ _ _ hA)
  rcases h3 _ _ _ _ _ _ hm with e | e
  · rcases hm.adm.le₂.eq_or_lt with e2 | l2
    · exact h2 _ _ _ _ _ _ hm.adm (.inr (.inr ⟨e, e2⟩))
    rcases hm.adm.le₃.eq_or_lt with e3 | l3
    · exact h2 _ _ _ _ _ _ hm.adm (.inr (.inl ⟨e, e3⟩))
    obtain ⟨a2, a3⟩ := h4 _ _ _ _ _ _ hm e l2 l3
    exact h5 _ _ _ _ _ _ hm e l2 l3 a2 a3
  · exact h2 _ _ _ _ _ _ hm.adm (.inl e)

/-- **(R2)** from the sections of the chapter. -/
theorem r2_of (hT : Supported.TwoContactsSuffice) (h6 : Supported.FreeSideHHH6)
    (hp : HMXPair) (x1 : FreeSide X H M) (x2 : FreeSide H M X) (x3 : FreeSide M H X)
    (m1 : FreeSide M H H) (m2 : FreeSide H H M)
    (hmin : HHMMin) (h3 : HHMMoveHH) (h4 : HHMBothActive) (h5 : HHMBottom) : R2 :=
  ⟨faceHHH hT h6, faceHHM hmin (hhmTwoContacts m1 m2) h3 h4 h5, faceHMX hp x1 x2 x3⟩

end KeplerHand.Hex
#print axioms KeplerHand.Hex.r2_of
