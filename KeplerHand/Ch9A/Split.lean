module

public import KeplerHand.Ch9A.Lifts

/-! Chapter 9: the final case split. (3) for every face follows from the results on the regions:
section 6 (`ShortFaces`), section 7 (`TwoGapsNonneg`), section 8 (`ShortScore`, `NearScore`) and
section 9 (`LongScore`, `LongRange`), with the lift reductions of section 5. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Ch9
open KeplerHand.Long

/-! ### The score does not depend on the numbering of the corners -/

/-- the part of the score belonging to a corner with label `x`, lift `a`, opposite dot `t₁` -/
noncomputable def corn (x y z : Lab) (a b c t₁ t₂ t₃ : ℝ) : ℝ :=
  (vert x 0 / 10000 + vert x 1 / 10000 * a) * (ang t₁ t₂ t₃ - Astar)
    - (vert x 2 / 10000 - vert x 3 / 10000 * a) * min Ggap (pos (ang t₁ t₂ t₃ - Astar))
    + price x y z / 10000 * a
    + edge y z x 0 / 10000 * -(pos (0.5 - t₁ - 5 / 54) ^ 2 * (1 + t₁ - t₂ - t₃) /
        Real.sqrt (2 * ((1 - t₁) * (1 - t₂) * (1 - t₃))))
    + (edge y z x 1 / 10000 * (0.5 - t₁) + edge y z x 2 / 10000 * pos (0.5 - t₁ - 5 / 54)
      + edge y z x 3 / 10000 * pos (0.5 - t₁ - 5 / 54) ^ 2
      + edge y z x 4 / 10000 * (b + c) * pos (0.5 - t₁)
      - (edge y z x 5 / 10000 * b + edge y z x 6 / 10000 * c) * pos (t₁ - 0.5))

theorem score_corn (x y z : Lab) (t u : Fin 3 → ℝ) : score (face x y z) t u = cT x y z / 10000
    + (corn x y z (u 0) (u 1) (u 2) (t 0) (t 1) (t 2)
      + corn y z x (u 1) (u 2) (u 0) (t 1) (t 2) (t 0)
      + corn z x y (u 2) (u 0) (u 1) (t 2) (t 0) (t 1)) := by
  have e2 : (1 - t 1) * (1 - t 2) * (1 - t 0) = (1 - t 0) * (1 - t 1) * (1 - t 2) := by ring
  have e3 : (1 - t 2) * (1 - t 0) * (1 - t 1) = (1 - t 0) * (1 - t 1) * (1 - t 2) := by ring
  unfold score scoreWith corn
  rw [Fin.sum_univ_three, e2, e3]
  rfl

theorem edgeZ_swap : ∀ x y o, edgeZ y x o 0 = edgeZ x y o 0 ∧ edgeZ y x o 1 = edgeZ x y o 1 ∧
    edgeZ y x o 2 = edgeZ x y o 2 ∧ edgeZ y x o 3 = edgeZ x y o 3 ∧
    edgeZ y x o 4 = edgeZ x y o 4 ∧ edgeZ y x o 5 = edgeZ x y o 6 ∧
    edgeZ y x o 6 = edgeZ x y o 5 := by decide +kernel

theorem corn_swap (x y z : Lab) (a b c t₁ t₂ t₃ : ℝ) :
    corn x z y a c b t₁ t₃ t₂ = corn x y z a b c t₁ t₂ t₃ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := edgeZ_swap y z x
  have hp : price x z y = price x y z := max_comm _ _
  have e : (1 - t₁) * (1 - t₃) * (1 - t₂) = (1 - t₁) * (1 - t₂) * (1 - t₃) := by ring
  have e' : 1 + t₁ - t₃ - t₂ = 1 + t₁ - t₂ - t₃ := by ring
  unfold corn
  rw [ang_swap t₁ t₂ t₃, hp, e, e']
  simp only [edge_cast, h0, h1, h2, h3, h4, h5, h6]
  ring

private theorem cT_rot (x y z : Lab) : cT y z x = cT x y z := by
  unfold cT; congr 1; apply propext; tauto
private theorem cT_swap (x y z : Lab) : cT y x z = cT x y z := by
  unfold cT; congr 1; apply propext; tauto

theorem scorePerm : ScorePerm := by
  intro x y z t u
  constructor
  · rw [score_corn, score_corn, cT_rot]
    show _ + (corn y z x (u 1) (u 2) (u 0) (t 1) (t 2) (t 0)
      + corn z x y (u 2) (u 0) (u 1) (t 2) (t 0) (t 1)
      + corn x y z (u 0) (u 1) (u 2) (t 0) (t 1) (t 2)) = _
    ring
  · rw [score_corn, score_corn, cT_swap]
    show _ + (corn y x z (u 1) (u 0) (u 2) (t 1) (t 0) (t 2)
      + corn x z y (u 0) (u 2) (u 1) (t 0) (t 2) (t 1)
      + corn z y x (u 2) (u 1) (u 0) (t 2) (t 1) (t 0)) = _
    rw [corn_swap y z x, corn_swap x y z, corn_swap z x y]
    ring

/-! ### The hypotheses do not depend on the numbering either -/

/-- the hypotheses of (3) -/
structure Good (x y z : Lab) (t u : Fin 3 → ℝ) : Prop where
  face : IsFace x y z
  abs : ∀ i, |t i| ≤ 1
  height : HeightGe 0.63 (t 0) (t 1) (t 2)
  lifts : Lifts t u

theorem heightGe_rot {h a b c : ℝ} (H : HeightGe h a b c) : HeightGe h b c a := by
  unfold HeightGe at *; rw [gramD_rot]
  exact ⟨H.1, by linarith [H.2]⟩
private theorem heightGe_swap {h a b c : ℝ} (H : HeightGe h a b c) : HeightGe h b a c := by
  unfold HeightGe at *
  rw [show gramD b a c = gramD a b c by unfold gramD; ring]
  exact ⟨H.1, by linarith [H.2]⟩
private theorem isFace_rot : ∀ x y z, IsFace x y z → IsFace y z x := by decide +kernel
private theorem isFace_swap : ∀ x y z, IsFace x y z → IsFace y x z := by decide +kernel

theorem Good.rot {x y z t u} (h : Good x y z t u) :
    Good y z x ![t 1, t 2, t 0] ![u 1, u 2, u 0] where
  face := isFace_rot _ _ _ h.face
  abs i := by fin_cases i <;> exact h.abs _
  height := heightGe_rot h.height
  lifts :=
    { nonneg := fun i => by fin_cases i <;> exact h.lifts.nonneg _
      sum := by
        have := h.lifts.sum
        show u 1 + u 2 + u 0 ≤ _; linarith
      contact := fun i => by
        fin_cases i
        · exact h.lifts.contact 1
        · exact h.lifts.contact 2
        · exact h.lifts.contact 0 }

theorem Good.swap {x y z t u} (h : Good x y z t u) :
    Good y x z ![t 1, t 0, t 2] ![u 1, u 0, u 2] where
  face := isFace_swap _ _ _ h.face
  abs i := by fin_cases i <;> exact h.abs _
  height := heightGe_swap h.height
  lifts :=
    { nonneg := fun i => by fin_cases i <;> exact h.lifts.nonneg _
      sum := by
        have := h.lifts.sum
        show u 1 + u 0 + u 2 ≤ _; linarith
      contact := fun i => by
        fin_cases i
        · show t 1 ≤ contact (1 + u 0) (1 + u 2)
          rw [contact_comm]; exact h.lifts.contact 1
        · show t 0 ≤ contact (1 + u 2) (1 + u 1)
          rw [contact_comm]; exact h.lifts.contact 0
        · show t 2 ≤ contact (1 + u 1) (1 + u 0)
          rw [contact_comm]; exact h.lifts.contact 2 }

theorem Good.le {x y z t u} (h : Good x y z t u) (i : Fin 3) : t i ≤ 0.63 := by
  refine (h.lifts.contact i).trans (contactSmall _ _ (h.lifts.nonneg _) (h.lifts.nonneg _) ?_).2
  have := h.lifts.sum
  have a0 := h.lifts.nonneg 0
  have a1 := h.lifts.nonneg 1
  have a2 := h.lifts.nonneg 2
  fin_cases i
  · show u 1 + u 2 ≤ _; linarith
  · show u 2 + u 0 ≤ _; linarith
  · show u 0 + u 1 ≤ _; linarith

theorem Good.priced {x y z t u} (h : Good x y z t u) : Priced t := by
  obtain ⟨a, b, _, c0, c1, c2, _⟩ := height63 _ _ _ (h.abs 0) (h.abs 1) (h.abs 2) h.height
  exact ⟨a, b.le, fun i => by fin_cases i <;> assumption, h.le⟩

theorem gam_nonneg (t : Fin 3 → ℝ) (i : Fin 3) : 0 ≤ min Ggap (pos (del t i)) :=
  le_min (by linarith [Ggap_gt]) (le_max_right _ _)

/-! ### The regions -/

/-- one short side, side 3 -/
theorem split_one (hG : TwoGapsNonneg) {x y z t u} (h : Good x y z t u) (h0 : t 0 ≤ 0.5)
    (h1 : t 1 ≤ 0.5) (h2 : 0.5 ≤ t 2) : 0 ≤ score (face x y z) t u := by
  have hp := h.priced
  have hhi := h.le 2
  refine le_trans (le_min ?_ ?_) (liftOne x y z _ t u h.face hp (gam_nonneg t) h.lifts h2)
  · have := hG x y z (0.5 - t 0) (0.5 - t 1) (2 * t 2 - 1) h.face (by linarith) (by linarith)
      (by linarith) (by linarith [hp.lo 0]) (by linarith) (by linarith [hp.lo 1])
    have e : sqDots (0.5 - t 0) (0.5 - t 1) (2 * t 2 - 1) = t := by
      funext i; fin_cases i
      · show 0.5 - (0.5 - t 0) = t 0; ring
      · show 0.5 - (0.5 - t 1) = t 1; ring
      · show (1 + (2 * t 2 - 1)) / 2 = t 2; ring
    rw [e, show 0.5 - (0.5 - t 0) = t 0 by ring, show 0.5 - (0.5 - t 1) = t 1 by ring,
      show (1 + (2 * t 2 - 1)) / 2 = t 2 by ring] at this
    exact this h.height
  · have := hG y x z (0.5 - t 1) (0.5 - t 0) (2 * t 2 - 1) (isFace_swap _ _ _ h.face)
      (by linarith) (by linarith)
      (by linarith) (by linarith [hp.lo 1]) (by linarith) (by linarith [hp.lo 0])
    have e : sqDots (0.5 - t 1) (0.5 - t 0) (2 * t 2 - 1) = ![t 1, t 0, t 2] := by
      funext i; fin_cases i
      · show 0.5 - (0.5 - t 1) = t 1; ring
      · show 0.5 - (0.5 - t 0) = t 0; ring
      · show (1 + (2 * t 2 - 1)) / 2 = t 2; ring
    rw [e, show 0.5 - (0.5 - t 0) = t 0 by ring, show 0.5 - (0.5 - t 1) = t 1 by ring,
      show (1 + (2 * t 2 - 1)) / 2 = t 2 by ring] at this
    have h' := this (heightGe_swap h.height)
    have p := (scorePerm x y z t (sqLift' (2 * t 2 - 1))).2
    have e' : ![sqLift' (2 * t 2 - 1) 1, sqLift' (2 * t 2 - 1) 0, sqLift' (2 * t 2 - 1) 2]
        = sqLift (2 * t 2 - 1) := by
      funext i; fin_cases i <;> rfl
    rw [e'] at p
    rw [p] at h'
    exact h'

theorem good_zero {x y z : Lab} {t : Fin 3 → ℝ} (hf : IsFace x y z) (ha : ∀ i, |t i| ≤ 1)
    (hh : HeightGe 0.63 (t 0) (t 1) (t 2)) (h5 : ∀ i, t i ≤ 1 / 2) : Good x y z t 0 where
  face := hf
  abs := ha
  height := hh
  lifts := ⟨fun _ => le_rfl, by simp; norm_num, fun i => by
    have : contact (1 + (0 : Fin 3 → ℝ) (i + 1)) (1 + (0 : Fin 3 → ℝ) (i + 2)) = 1 / 2 := by
      simp [contact]
    rw [this]; exact h5 i⟩

theorem zero_rot : ![(0 : Fin 3 → ℝ) 1, (0 : Fin 3 → ℝ) 2, (0 : Fin 3 → ℝ) 0] = 0 := by
  funext i; fin_cases i <;> rfl

/-- no short side -/
theorem split_none (hS : ShortFaces) (hG : TwoGapsNonneg) {x y z t u} (h : Good x y z t u)
    (h5 : ∀ i, t i ≤ 1 / 2) : 0 ≤ score (face x y z) t u := by
  refine le_trans ?_ (liftMono x y z _ t 0 u h.face h.priced (gam_nonneg t) h.lifts.nonneg)
  obtain ⟨t', ha, h5', ⟨i, hi⟩, _, hh, hle⟩ := hS x y z h.face t h.abs h5 h.height
  refine le_trans ?_ hle
  have g := good_zero h.face ha hh h5'
  have le5 : ∀ i, t' i ≤ 0.5 := fun i => (h5' i).trans (by norm_num)
  have g1 := g.rot
  have g2 := g1.rot
  have p1 := (scorePerm x y z t' 0).1
  have p2 := (scorePerm y z x ![t' 1, t' 2, t' 0] 0).1
  rw [zero_rot] at g1 p1 p2
  have g2 := g1.rot
  rw [zero_rot] at g2
  have ge5 : 0.5 ≤ t' i := by rw [hi]; norm_num
  fin_cases i
  · rw [← p1]
    exact split_one hG g1 (le5 1) (le5 2) ge5
  · rw [← p1, ← p2]
    exact split_one hG g2 (le5 2) (le5 0) ge5
  · exact split_one hG g (le5 0) (le5 1) ge5

/-- two short sides, ordered `t₁ ≤ .5 ≤ t₃ ≤ t₂` -/
theorem split_two (hN : NearScore) (hL : LongScore) (hR : LongRange) {x y z t u}
    (h : Good x y z t u) (h0 : t 0 ≤ 0.5) (h2 : 0.5 ≤ t 2) (h21 : t 2 ≤ t 1) :
    0 ≤ score (face x y z) t u := by
  have et : t = ![t 0, t 1, t 2] := by funext i; fin_cases i <;> rfl
  have hhi := h.le 1
  have hp := h.priced
  by_cases hK : 11 / 27 ≤ t 0
  · rw [et]
    exact hN x y z (t 0) (t 1) (t 2) u h.face hK h0 h2 h21 hhi h.lifts.nonneg h.lifts.sum
      (h.lifts.contact 1) (h.lifts.contact 2)
  · push Not at hK
    set b := (t 2 - 0.5) / 0.13 with hb
    set a := (t 1 - t 2) / 0.13 with ha
    have eX : lX a b = t 1 := by unfold lX; rw [ha, hb]; field_simp; ring
    have eY : lY b = t 2 := by unfold lY; rw [hb]; field_simp; ring
    have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
    have hb0 : 0 ≤ b := div_nonneg (by linarith) (by norm_num)
    have hab : a + b ≤ 1 := by unfold lX at eX; linarith
    have et' : t = ![t 0, lX a b, lY b] := by rw [eX, eY]; exact et
    have hg : 0 < 1 - 0.13 * (a + 2 * b) := by linarith
    have hr := hR (t 0) (t 1) (t 2) (by linarith) h21 hhi hK.le h.height
    set f := (11 / 27 - t 0) / (0.6 * (1 - 0.13 * (a + 2 * b))) with hf
    have hd : 0 < 0.6 * (1 - 0.13 * (a + 2 * b)) := by linarith
    have hf0 : 0 ≤ f := div_nonneg (by linarith) hd.le
    have hfm : f * (0.6 * (1 - 0.13 * (a + 2 * b))) = 11 / 27 - t 0 := div_mul_cancel₀ _ hd.ne'
    have hf1 : f ≤ 1 := by
      rw [hf, div_le_one hd]
      unfold lX at eX; unfold lY at eY; linarith
    have el : lt a b f = t 0 := by unfold lt; linarith
    have hp' := hp
    have hl' := h.lifts
    rw [et'] at hp' hl'
    obtain ⟨n, hn⟩ := liftTwo x y z (fun i => min Ggap (pos (del t i))) u (t 0) a b h.face
      ha0 hb0 hab h0 hp' (gam_nonneg t) hl'
    rw [← et'] at hn
    refine le_trans ?_ hn
    have := hL x y z n a b f h.face ha0 hb0 hab hf0 hf1
    unfold longDots at this
    rw [el, ← et'] at this
    exact this

/-- (3) for sorted dots `t₁ ≤ t₃ ≤ t₂` -/
theorem split_sorted (hS : ShortFaces) (hG : TwoGapsNonneg) (hSh : ShortScore) (hN : NearScore)
    (hL : LongScore) (hR : LongRange) {x y z t u} (h : Good x y z t u) (h02 : t 0 ≤ t 2)
    (h21 : t 2 ≤ t 1) : 0 ≤ score (face x y z) t u := by
  rcases le_total 0.5 (t 0) with h0 | h0
  · refine hSh x y z t u h.face ?_ h.le h.lifts.nonneg h.lifts.sum fun i =>
      (h.lifts.contact i).trans (contact_half (h.lifts.nonneg _) (h.lifts.nonneg _))
    intro i; fin_cases i
    · exact h0
    · exact h0.trans (h02.trans h21)
    · exact h0.trans h02
  rcases le_total 0.5 (t 2) with h2 | h2
  · exact split_two hN hL hR h h0 h2 h21
  rcases le_total 0.5 (t 1) with h1 | h1
  · have g := h.rot.rot
    have p := (scorePerm x y z t u).1
    have p' := (scorePerm y z x ![t 1, t 2, t 0] ![u 1, u 2, u 0]).1
    rw [← p, ← p']
    exact split_one hG g h2 h0 h1
  · refine split_none hS hG h fun i => ?_
    have : (0.5 : ℝ) = 1 / 2 := by norm_num
    rw [← this]
    fin_cases i <;> assumption

/-- **(3)** for all seven faces, from the results on the regions. -/
theorem score3 (hS : ShortFaces) (hG : TwoGapsNonneg) (hSh : ShortScore) (hN : NearScore)
    (hL : LongScore) (hR : LongRange) : Score3 := by
  intro x y z hf t u ha hh hu
  have h : Good x y z t u := ⟨hf, ha, hh, hu⟩
  have main := @split_sorted hS hG hSh hN hL hR
  -- each ordering of the dots is a renumbering of the sorted one
  have rot : ∀ {x y z t u}, Good x y z t u → t 1 ≤ t 0 → t 0 ≤ t 2 →
      0 ≤ score (face x y z) t u := by
    intro x y z t u h h1 h2
    rw [← (scorePerm x y z t u).1]
    exact main h.rot h1 h2
  have rot2 : ∀ {x y z t u}, Good x y z t u → t 2 ≤ t 1 → t 1 ≤ t 0 →
      0 ≤ score (face x y z) t u := by
    intro x y z t u h h1 h2
    rw [← (scorePerm x y z t u).1]
    exact rot h.rot h1 h2
  have sw : ∀ {x y z t u}, Good x y z t u → t 1 ≤ t 2 → t 2 ≤ t 0 →
      0 ≤ score (face x y z) t u := by
    intro x y z t u h h1 h2
    rw [← (scorePerm x y z t u).2]
    exact main h.swap h1 h2
  have sw1 : ∀ {x y z t u}, Good x y z t u → t 0 ≤ t 1 → t 1 ≤ t 2 →
      0 ≤ score (face x y z) t u := by
    intro x y z t u h h1 h2
    rw [← (scorePerm x y z t u).2]
    exact rot h.swap h1 h2
  have sw2 : ∀ {x y z t u}, Good x y z t u → t 2 ≤ t 0 → t 0 ≤ t 1 →
      0 ≤ score (face x y z) t u := by
    intro x y z t u h h1 h2
    rw [← (scorePerm x y z t u).2]
    exact rot2 h.swap h1 h2
  rcases le_total (t 0) (t 1) with a | a <;> rcases le_total (t 1) (t 2) with b | b <;>
    rcases le_total (t 0) (t 2) with c | c
  · exact sw1 h a b
  · exact sw1 h a b
  · exact main h c b
  · exact sw2 h c a
  · exact rot h a c
  · exact sw h b c
  · exact rot2 h b a
  · exact rot2 h b a

end KeplerHand.Ch9
