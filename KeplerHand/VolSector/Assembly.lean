module

public import KeplerHand.VolSector.GeomScore

/-! Chapter 23, sections 3 and 4: assembly of `VolSectorThm` from the scalar statements. -/

@[expose] public section

namespace KeplerHand.Vol

/-! ### No critical edge -/

private theorem sign_longest (hA : SpokesA) (hF : SignFlat) {x p q a b z : ℝ}
    (h : TetLen x p q a b z) (hc : ∀ i ∈ [x, p, q, a, b, z], ¬ Crit i)
    (hm : ∀ i ∈ [x, p, q, a, b, z], i ≤ x) : 0 ≤ tetG x p q a b z := by
  have h2 := h.two_le
  have k : ∀ i : ℝ, ¬ Crit i → i < 2.4635 ∨ 2.6508 < i := fun i hi => by
    by_contra hh; push Not at hh; exact hi hh
  refine le_trans ?_ (hA x p q a b z h fun i hi => ⟨hc i hi, hm i hi⟩)
  exact hF x z h2.1 (lt_sqrt8 h.sq_lt.1) h2.2.2.2.2.2 (hm z (by simp)) (k z (hc z (by simp)))
    (k x (hc x (by simp)))

theorem signA4 (hA : SpokesA) (hF : SignFlat) : SignA4 := by
  intro x p q a b z h hc
  have h2 := h.two_le
  have x0 : 0 < x := by linarith
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have z0 : 0 < z := by linarith
  obtain ⟨m, hm, hmax⟩ := ({x, p, q, a, b, z} : Finset ℝ).exists_max_image id ⟨x, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, id, forall_eq_or_imp, forall_eq] at hm hmax
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  have go : ∀ {x p q a b z : ℝ}, TetLen x p q a b z →
      (¬ Crit x ∧ ¬ Crit p ∧ ¬ Crit q ∧ ¬ Crit a ∧ ¬ Crit b ∧ ¬ Crit z) →
      (x ≤ x ∧ p ≤ x ∧ q ≤ x ∧ a ≤ x ∧ b ≤ x ∧ z ≤ x) → 0 ≤ tetG x p q a b z := by
    intro x p q a b z h h1 h2
    refine sign_longest hA hF h ?_ ?_ <;>
      simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact go h hc hmax
  · rw [← tetG_s1 x0.ne', ← tetG_s3 x0 q0.ne' p0]
    exact go h.s1.s3 (by tauto) (by tauto)
  · rw [← tetG_s3 x0 p0.ne' q0]
    exact go h.s3 (by tauto) (by tauto)
  · rw [← tetG_s1 x0.ne', ← tetG_s2 z0.ne', ← tetG_s3 x0 b0.ne' a0]
    exact go h.s1.s2.s3 (by tauto) (by tauto)
  · rw [← tetG_s2 z0.ne', ← tetG_s3 x0 a0.ne' b0]
    exact go h.s2.s3 (by tauto) (by tauto)
  · rw [← tetG_s3 x0 p0.ne' q0, ← tetG_s1 q0.ne', ← tetG_s2 a0.ne', ← tetG_s3 q0 b0.ne' z0]
    exact go h.s3.s1.s2.s3 (by tauto) (by tauto)

/-! ### The table -/

theorem qCost (hB : SpokesB) (hF : QFlat) : QCost := by
  intro x p q a b z ⟨h, hx, hs, hz⟩
  have := hB x p q a b z h hx hs
  obtain ⟨c1, c2, -⟩ := hF.cost x z hx.1 hx.2 h.two_le.2.2.2.2.2 (le_of_lt hz)
  rw [charge_short hx hs hz.not_crit]
  exact ⟨by linarith, c2, h.dih_le⟩

theorem qLine (hB : SpokesB) (hF : QFlat) : QLine := by
  refine ⟨?_, hF.G₁P, hF.t₁P.1, hF.t₁P.2⟩
  intro x p q a b z j ⟨h, hx, hs, hz⟩ j0 j1
  have := hB x p q a b z h hx hs
  have := hF.sector x z (dih x p q a b z) j hx.1 hx.2 h.two_le.2.2.2.2.2 (le_of_lt hz)
    h.dih_le j0 j1
  rw [charge_short hx hs hz.not_crit]
  linarith

theorem tableQ (hB : SpokesB) (hF : QFlat) : TableQ := by
  intro x p q a b z h
  obtain ⟨k, g, t1, -⟩ := qLine hB hF
  have k0 := k x p q a b z 0 h (by norm_num) (by norm_num)
  have k1 := k x p q a b z 0.025 h (by norm_num) (by norm_num)
  have k2 := k x p q a b z 0.05 h (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, by linarith⟩

theorem hCost (hB : SpokesB) (hF : HFlat) : HCost := by
  intro x p q a b z ⟨h, hx, hs, hz⟩
  have := hB x p q a b z h hx hs
  rw [charge_H hx hs hz]
  refine ⟨?_, h.dih_le, (hF x z hx.1 hx.2 hz.1 hz.2).2.2⟩
  unfold fH; linarith

theorem tableH (hB : SpokesB) (hF : HFlat) : TableH := by
  intro x p q a b z h
  obtain ⟨c1, c2, -⟩ := hCost hB hF x p q a b z h
  obtain ⟨-, hx, -, hz⟩ := h
  obtain ⟨f1, f2, -⟩ := hF x z hx.1 hx.2 hz.1 hz.2
  exact ⟨by linarith, by linarith⟩

theorem tableS (hB : SpokesB) (hF : SFlat) : TableS := by
  intro x p q a b z ⟨h, hx, hs, hz⟩
  have g := hB x p q a b z h hx hs
  have t := h.dih_le
  have f := hF x z hx.1 hx.2 hz (lt_sqrt8 h.sq_lt.2.2.2.2.2)
  have o := one_lt_of_far hx h.corner h.corner' hs hz.le
  rw [charge_short hx hs fun h => absurd h.2 (not_le.2 hz)]
  exact ⟨by linarith, by linarith⟩

private theorem dih_big {x p q a b z : ℝ} (h : TetLen x p q a b z) (hx : Crit x) :
    0.67 < dih x p q a b z := angleAny x p q a b z hx h.corner h.corner' h.two_le.2.2.2.2.2

theorem tableA2 (hL : LongA2) : TableA2 := by
  intro x p q a b z h
  obtain ⟨g1, g2⟩ := hL x p q a b z h
  obtain ⟨h, hx, hs, hn⟩ := h
  have c1 := one_le_critCount (p := p) (q := q) (a := a) (b := b) (z := z) hx
  have c2 := critCount_le_long x p q a b z
  rw [charge_A hs]
  rcases (show critCount x p q a b z = 1 ∨ critCount x p q a b z = 2 by omega) with e | e <;>
    rw [e]
  · refine ⟨?_, ?_, fun _ => ?_⟩ <;> push_cast <;> linarith
  · refine ⟨?_, ?_, fun h => absurd h (by norm_num)⟩ <;> push_cast <;> linarith

theorem tableA3 (hL : LongA3) : TableA3 := by
  intro x p q a b z h
  have g := hL x p q a b z h
  obtain ⟨h, hx, hs, hn⟩ := h
  have t := dih_big h hx
  have c1 := one_le_critCount (p := p) (q := q) (a := a) (b := b) (z := z) hx
  have c2 := critCount_le_long x p q a b z
  rw [charge_A hs]
  rcases (show critCount x p q a b z = 1 ∨ critCount x p q a b z = 2 ∨ critCount x p q a b z = 3
    by omega) with e | e | e <;> rw [e] <;> constructor <;> push_cast <;> linarith

/-- Everything except the scalar facts about `G₀` and `t(x,z)`. -/
theorem volSector_of_flat (h1 : SignFlat) (h2 : QFlat) (h3 : HFlat) (h4 : SFlat)
    (h5 : G₀Concave) (h6 : TtConvex) : VolSectorThm := fun hA hB hL2 hL3 =>
  { signA := signA4 hA h1
    triangle := triangleLong
    kinds := sectorKinds
    q := tableQ hB h2
    h := tableH hB h3
    s := tableS hB h4
    a2 := tableA2 hL2
    a3 := tableA3 hL3
    qcost := qCost hB h2
    qline := qLine hB h2
    hcost := hCost hB h3
    concave := h5
    convex := h6
    any := angleAny
    short := angleShort
    mixed := angleMixed }

end KeplerHand.Vol
