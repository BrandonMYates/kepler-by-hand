module

public import KeplerHand.Ch2C.Reduce
public import KeplerHand.Ch2C.Table
public import KeplerHand.Numerics

/-! Chapter 2, sections 7 and 8, and the assembly of Lemma "Triangle inequality" (4).
`eq17` (Reduce), `eq18` (SepB), `eq21`, `eq22` (Draws) and `table` (Table) are the numbered formulas
and the printed table of the paper; here they are joined with sections 3 to 6, taken as the
hypotheses `TwoContacts`, `ThreeContacts`, `FreeEdge`. -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

/-- one free edge before the switch: the lower bound of `FreeEdge` is nonnegative -/
theorem LB_nonneg (hN : AstarBounds) {i j k : Lab} (hr : Row i j k) {a b c D J : ℝ} (h : Lifts a b c)
    (J0 : 0.9428 ≤ J) (J1 : J ≤ 0.948 + 0.16 * (ct c a + ct a b - 1)) (hD0 : -Lneg j k ≤ D)
    (D1 : D ≤ 0.26 + 1.2 * (ct c a + ct a b - 1)) : 0 ≤ LB i j k a b c D J := by
  obtain ⟨v0, v1, v2⟩ := ref_pos h
  have h' := h
  obtain ⟨ha, ha1, hb, hb1, hc, hc1, hs⟩ := h'
  have hz : a + (b+c)/2 ≤ 0.39 := by linarith
  -- (14): `L ≤ .26 + 1.2v ≤ .64`
  have D2 : D ≤ 0.64 := by linarith
  rcases le_total 0 D with hD | hD
  · refine (F17_nonneg hr true ha ha1 hb hb1 hc hc1 hz ?_ ?_).trans
      (eq17 hN hr true h J0 J1 (by simpa using And.intro hD D2))
    · simpa [Llo] using hD
    · simpa [Lhi] using D2
  · refine (F17_nonneg hr false ha ha1 hb hb1 hc hc1 hz ?_ ?_).trans
      (eq17 hN hr false h J0 J1 (by simpa using And.intro (neg_le.1 (neg_le.2 hD0)) hD))
    · simpa [Llo] using hD0
    · simpa [Lhi] using hD

/-! ### Symmetries of `R` -/

lemma ang_comm (t X Y : ℝ) : ang t X Y = ang t Y X := by
  unfold ang; rw [mul_comm X Y, mul_comm (Real.sqrt (1 - X^2))]
lemma ct_comm (a b : ℝ) : ct a b = ct b a := by
  unfold ct contact; congr 1 <;> ring
lemma price_comm (i j k : Lab) : price i j k = price i k j := by
  cases i <;> cases j <;> cases k <;> rfl
lemma lam_comm (j k : Lab) (b c : ℝ) : lam j k b c = lam k j c b := by
  cases j <;> cases k <;> simp only [lam] <;> ring_nf
lemma term_comm (i j k : Lab) (a b c t X Y : ℝ) :
    term i j k a b c t X Y = term i k j a c b t Y X := by
  unfold term Cedge sgnAng
  rw [ang_comm t X Y, price_comm i j k, lam_comm j k, ang_comm X Y t, ang_comm Y t X,
    add_comm (W j b), add_comm (ang X t Y)]
lemma R_rot (i j k : Lab) (a b c t X Y : ℝ) : R i j k a b c t X Y = R j k i b c a X Y t := by
  unfold R; ring
lemma R_refl (i j k : Lab) (a b c t X Y : ℝ) : R i j k a b c t X Y = R i k j a c b t Y X := by
  unfold R
  rw [term_comm i j k, term_comm j k i, term_comm k i j]; ring
lemma heightGe_rot {h t X Y : ℝ} (H : HeightGe h t X Y) : HeightGe h X Y t := by
  unfold HeightGe gramD at *; constructor <;> nlinarith [H.1, H.2]
lemma heightGe_refl {h t X Y : ℝ} (H : HeightGe h t X Y) : HeightGe h t Y X := by
  unfold HeightGe gramD at *; constructor <;> nlinarith [H.1, H.2]

lemma row_or {i j k : Lab} (h : Allowed i j k) : Row i j k ∨ Row i k j := by
  revert h; revert i j k; decide

lemma allowed_rot {i j k : Lab} (h : Allowed i j k) : Allowed j k i := by
  revert h; revert i j k; decide
lemma allowed_refl {i j k : Lab} (h : Allowed i j k) : Allowed i k j := by
  revert h; revert i j k; decide
lemma lifts_rot {a b c : ℝ} (h : Lifts a b c) : Lifts b c a := by
  unfold Lifts at *; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h3, h4, h5, h6, h1, h2, by linarith⟩
lemma lifts_refl {a b c : ℝ} (h : Lifts a b c) : Lifts a c b := by
  unfold Lifts at *; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h5, h6, h3, h4, by linarith⟩

/-- (4) with one free edge, in an ordered row -/
lemma one_free_row (hN : AstarBounds) (h3 : ThreeContacts) (hf : FreeEdge) {i j k : Lab} (hr : Row i j k)
    (hA : Allowed i j k) {a b c t : ℝ} (h : Lifts a b c) (ht : -1 < t) (ht' : t ≤ ct b c)
    (hh : HeightGe 0.63 t (ct c a) (ct a b)) :
    0 ≤ R i j k a b c t (ct c a) (ct a b) := by
  rcases hf i j k a b c t hr h ht ht' hh with h1 | ⟨D, J, J0, J1, D0, D1, h1⟩
  · exact (h3 i j k a b c hA h).trans h1
  · exact (LB_nonneg hN hr h J0 J1 D0 D1).trans h1

lemma one_free (hN : AstarBounds) (h3 : ThreeContacts) (hf : FreeEdge) {i j k : Lab}
    (hA : Allowed i j k) {a b c t : ℝ} (h : Lifts a b c) (ht : -1 < t) (ht' : t ≤ ct b c)
    (hh : HeightGe 0.63 t (ct c a) (ct a b)) :
    0 ≤ R i j k a b c t (ct c a) (ct a b) := by
  rcases row_or hA with hr | hr
  · exact one_free_row hN h3 hf hr hA h ht ht' hh
  · rw [R_refl, ct_comm c a, ct_comm a b]
    refine one_free_row hN h3 hf hr (allowed_refl hA) (lifts_refl h) ht (ct_comm b c ▸ ht') ?_
    rw [ct_comm b a, ct_comm a c]; exact heightGe_refl hh

/-- **Lemma (Triangle inequality)** of Chapter 2. -/
theorem triangleIneq_of (h2 : TwoContacts) (h3 : ThreeContacts) (hf : FreeEdge) :
    TriangleIneq := by
  intro l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ hA hL a1 a2 a3 b1 b2 b3 hh
  obtain ⟨s₁, s₂, s₃, a1, a2, a3, b1, b2, b3, hh, hc, hR⟩ :=
    h2 l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ hA hL a1 a2 a3 b1 b2 b3 hh
  refine le_trans ?_ hR
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact one_free astarBounds h3 hf hA hL a1 b1 hh
  · rw [R_rot]; exact one_free astarBounds h3 hf (allowed_rot hA) (lifts_rot hL) a2 b2 (heightGe_rot hh)
  · rw [R_rot, R_rot]
    exact one_free astarBounds h3 hf (allowed_rot (allowed_rot hA)) (lifts_rot (lifts_rot hL)) a3 b3 (heightGe_rot (heightGe_rot hh))

end KeplerHand.Ch2C
