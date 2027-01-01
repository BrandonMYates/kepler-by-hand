module

public import KeplerHand.HexHHM.S3MainC

/-! Chapter 8, Section 3: the cap or two contacts, from the three statements in `S3Defs`. -/

@[expose] public section

open Real Filter Topology
namespace KeplerHand.HexHHM

/-- on the bare branch the coordinate is positive: a nonpositive one has dot at most `.26` -/
theorem Caps.pos_of_high {h z x y : ℝ} (H : Caps h z x y) (hT : 0.27 < circT h z) : 0 < z := by
  by_contra hh; push Not at hh
  linarith [H.dot_of_nonpos hh]

/-- No minimum has both the `HH` dot and one `HM` dot below contact. -/
theorem no_free_pair (hs : SmallZ) (h7 : R7) (hb : ShortBare) {a b c h z x y : ℝ}
    (L : Lifts a b c) (H : Caps h z x y)
    (hm : IsMin a b c (circT h z) (circT h x) (circT h y))
    (hz : circT h z < contact (1 + b) (1 + c)) (hx : circT h x < contact (1 + b) (1 + a)) :
    False := by
  have h0 := H.h0
  have h1 := H.h1
  have loc := pair_min H.h63 h1 H.comp hm hz hx
  have eσ : z + x - x = z := by ring
  have Kx : 2.44 ≤ KHM b a := by unfold KHM; linarith [L.ha, L.hb]
  have Kz : 2.92 ≤ KHH b c := by unfold KHH; linarith [L.hb, L.hc]
  have lx : 2.25 ≤ lamHM b a := by unfold lamHM; linarith [L.ha, L.hb]
  have ab : a + b ≤ 0.26 := by linarith [L.sum, L.hc]
  have bc : b + c ≤ 0.26 := by linarith [L.sum, L.ha]
  have tx := circT_gt h0 h1 x
  have tz := circT_gt h0 h1 z
  -- a branch for `V`
  have hV : (0 < x ∧ KHM b a ≤ lamHM b a * (1 + circT h x) ^ (1 / 3 : ℝ)) ∨
      (circT h x ≤ 0.37 ∧ Br (edgeF (KHM b a) (lamHM b a) (1 / 3) (-0.589) h) x
        (dmaj (lamHM b a) (1 / 3) (-0.589) h x) (cmaj (lamHM b a) (1 / 3) (-0.589) h x)) := by
    rcases le_or_gt (KHM b a) (lamHM b a * (1 + circT h x) ^ (1 / 3 : ℝ)) with c1 | c1
    · refine Or.inl ⟨H.rot.pos_of_high ?_, c1⟩
      by_contra hh; push Not at hh
      linarith [switch_low L.ha L.hb ab tx hh]
    · refine Or.inr ⟨?_, edge_active h0 h1 H.comp.2.1 (Or.inr c1)⟩
      by_contra hh; push Not at hh
      linarith [switch_high L.ha L.hb ab hh.le]
  rcases le_or_gt z 0 with z0 | z0
  · -- `z ≤ 0`: `U` is active
    have hU : Br (edgeF (KHH b c) 2.66 (1 / 4) 0.325 h) (z + x - x)
        (dmaj 2.66 (1 / 4) 0.325 h z) (cmaj 2.66 (1 / 4) 0.325 h z) := by
      rw [eσ]
      exact edge_active h0 h1 H.comp.1
        (Or.inr (switchHH_low L.hb L.hc tz (by linarith [H.dot_of_nonpos z0])))
    rcases hV with ⟨x0, c1⟩ | ⟨hT, hV⟩
    · have := (Br.pair (edge_bare h0 h1 x0 H.rot.lt_half c1) hU loc).2
      linarith [neg_bare H z0 Kx]
    · have := (Br.pair hV hU loc).2
      linarith [neg_active H z0 lx hT]
  · -- `z > 0`: a branch for `U`, bare whenever possible
    have hU : ∃ s κ, Br (edgeF (KHH b c) 2.66 (1 / 4) 0.325 h) (z + x - x) s κ ∧
        (1 - h ^ 2) * (kk h * sin (2 * z) + 1.30 * cos (2 * z)) ≤ κ ∧
        ((s = dmaj (KHH b c) 0 0.325 h z ∧ KHH b c ≤ 2.66 * (1 + circT h z) ^ (1 / 4 : ℝ)) ∨
          (s = AA h z ∧ 2.66 * (1 + circT h z) ^ (1 / 4 : ℝ) < KHH b c)) := by
      rw [eσ]
      rcases le_or_gt (KHH b c) (2.66 * (1 + circT h z) ^ (1 / 4 : ℝ)) with c1 | c1
      · exact ⟨_, _, edge_bare h0 h1 z0 H.lt_half c1, H.R5_bare z0.le Kz, Or.inl ⟨rfl, c1⟩⟩
      · exact ⟨_, _, edge_active h0 h1 H.comp.1 (Or.inr c1), H.R5_active z0.le, Or.inr ⟨rfl, c1⟩⟩
    obtain ⟨s, κ, hU, hκ, hs'⟩ := hU
    have hκ' := (U_pos_ge H z0.le).trans hκ
    rcases hV with ⟨x0, c1⟩ | ⟨hT, hV⟩
    · -- `V` bare
      rcases lt_or_ge x 0.20 with x1 | x1
      · exact hb a b c h z x y L H.h63 h1 H.comp hm hx x0 x1 c1
      · have := (Br.pair (edge_bare h0 h1 x0 H.rot.lt_half c1) hU loc).2
        linarith [pos_bare_high H Kx x1]
    · -- `V` active
      obtain ⟨e1, e2⟩ := Br.pair hV hU loc
      rcases le_or_gt 0.43 x with x1 | x1
      · linarith [pos_active_high H lx hT x1]
      rcases le_or_gt z 0.45 with z1 | z1
      · linarith [pos_active_small hs H lx hT z0.le z1]
      refine deriv_contra h7 H lx hT z1.le x1 Kz (s := s) ?_ ?_ e1
      · rcases hs' with g | g
        · exact Or.inr g
        · exact Or.inl g.1
      · intro hφ
        rcases hs' with g | g
        · exact g
        · have q := H.qq_le (H.rot.active_p hT)
          have := switchHH_high bc (high_dot H hφ.le (by linarith [pi_gt_d6]))
          linarith [g.2]

/-- Section 3, given the two numerical statements and the short bare interval. -/
theorem section3_of (hs : SmallZ) (h7 : R7) (hb : ShortBare) : Section3 := by
  intro a b c t X Y L hm
  have F := hm.1
  have ct := F.ht.trans (contactSmall b c L.hb L.hc (by linarith [L.sum, L.ha])).2
  have cX := F.hX.trans (contactSmall b a L.hb L.ha (by linarith [L.sum, L.hc])).2
  have cY := F.hY.trans (contactSmall c a L.hc L.ha (by linarith [L.sum, L.hb])).2
  obtain ⟨h, z, x, y, h63, h1, C, rfl, rfl, rfl⟩ := circleExists 0.63 t X Y (by norm_num)
    (by norm_num) (by linarith) (by linarith) (by linarith) F.height
  rcases F.ht.lt_or_eq with hz | hz
  · refine Or.inr ⟨?_, ?_⟩
    · by_contra hx
      exact no_free_pair hs h7 hb L ⟨h63, h1, C, ct, cX, cY⟩ hm hz (lt_of_le_of_ne F.hX hx)
    · by_contra hy
      have C' : IsComp z y x := ⟨C.1, C.2.2.1, C.2.1, by linarith [C.2.2.2]⟩
      exact no_free_pair hs h7 hb L.swap ⟨h63, h1, C', ct, cY, cX⟩ hm.swap
        (by rwa [contact_comm]) (lt_of_le_of_ne F.hY hy)
  · exact Or.inl hz

end KeplerHand.HexHHM
