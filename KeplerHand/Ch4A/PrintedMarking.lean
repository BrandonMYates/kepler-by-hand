module

public import KeplerHand.Ch4A.PrintedFlips

/-! Section 4 of the paper, "What a failed marking would force" with Figure "The two flips": the
steps that `Failure.lean` makes inside longer proofs, each as its own statement. -/

@[expose] public section

open Finset
namespace KeplerHand
open SphereTri Ch4B
namespace Ch4A
variable {T : SphereTri 13}

/-- "Choose [an ordinary marked opposite] `v`. It has degree five, with link `(P,Q,y,R,x)` ... Both
`x, y` were initial marks": for the set `S` left unmarked when the rule stops, every remaining defect
`PQ` has both ends high, and every ordinary opposite has that link with `x, y` low and `R` not low. -/
theorem marking_picture (T : SphereTri 13) : ∃ S : Finset (Fin 13),
    (∀ v, 6 ≤ T.deg v → v ∈ S) ∧ (∀ v ∈ S, 5 ≤ T.deg v) ∧
    ∀ P Q, Defect T S P Q → 6 ≤ T.deg P ∧ 6 ≤ T.deg Q ∧
      ∀ v, T.Tri P Q v → T.deg v ≤ 5 ∧ (T.deg v = 5 →
        ∃ y R x, T.Link5 v P Q y R x ∧ T.deg x ≤ 4 ∧ T.deg y ≤ 4 ∧ 5 ≤ T.deg R) := by
  obtain ⟨S, hS, hd⟩ := T.exists_marking
  refine ⟨S, hS.high, hS.low, fun P Q h => ?_⟩
  obtain ⟨hP, hQ⟩ := hd P h.1 Q h.2.1 h.2.2.1 h.2.2.2
  refine ⟨hP, hQ, fun v hv => ⟨?_, fun h5 => ?_⟩⟩
  · by_contra hc
    exact h.2.2.2 v hv (hS.high v (by omega))
  · obtain ⟨y, R, x, L, d1, d2, d3⟩ := hS.pic v (h.2.2.2 v hv) h5 P Q hP hQ hv.rot.rot
    exact ⟨y, R, x, L, by omega, by omega, d3⟩

/-- "The other opposite `w` cannot be `x` or `y`, or a link at `P` or `Q` closes on three vertices",
with that reason: at an end of degree six the link does not close. -/
theorem other_ne {P Q v w x y R : Fin 13} (hP : 4 ≤ T.deg P) (hQ : 4 ≤ T.deg Q)
    (hw : T.Tri P Q w) (L5 : T.Link5 v P Q y R x) : w ≠ x ∧ w ≠ y := by
  have three : ∀ {u a b c : Fin 13}, T.Tri u a b → T.Tri u b c → T.Tri u c a → T.deg u ≤ 3 := by
    intro u a b c h1 h2 h3
    have n1 := h1.ne; have n2 := h2.ne; have n3 := h3.ne
    refine deg_le_of [(a, b), (b, c), (c, a)] fun s t hst => ?_
    have k1 : ∀ e, T.Tri u a e → e = b ∨ e = c := fun e he => h1.two h3.swap n2.2.1 he
    have k2 : ∀ e, T.Tri u b e → e = a ∨ e = c := fun e he => h1.swap.two h2 n3.2.1.symm he
    have k3 : ∀ e, T.Tri u c e → e = b ∨ e = a := fun e he => h2.swap.two h3 n1.2.1.symm he
    rcases nbs3 h1 h2 h3 s hst.adj with rfl | rfl | rfl
    · rcases k1 _ hst with rfl | rfl <;> simp
    · rcases k2 _ hst with rfl | rfl <;> simp
    · rcases k3 _ hst with rfl | rfl <;> simp
  constructor
  · rintro rfl
    have := three (u := P) (a := Q) (b := v) (c := w) (by tri L5.pq) (by tri L5.tp) (by tri hw)
    omega
  · rintro rfl
    have := three (u := Q) (a := P) (b := v) (c := w) (by tri L5.pq) (by tri L5.qr) (by tri hw)
    omega

set_option maxHeartbeats 1600000 in
/-- "If `w` was also marked later, its own two initial marks are disjoint from `x, y`. In fact `v, w`
cannot be adjacent ... A shared mark at the same end closes that end's link on four vertices, and a
shared mark at opposite ends would be adjacent to all of `P, Q, v, w, R`." -/
theorem marks_disjoint
    {P Q v w x y R x' y' R' : Fin 13}
    (hv : T.deg v = 5) (hw : T.deg w = 5) (hP : 6 ≤ T.deg P) (hQ : 6 ≤ T.deg Q) (hwv : w ≠ v)
    (L5 : T.Link5 v P Q y R x) (dx : T.deg x ≤ 4) (dy : T.deg y ≤ 4) (dR : 5 ≤ T.deg R)
    (M5 : T.Link5 w P Q y' R' x') (dx' : T.deg x' ≤ 4) (dy' : T.deg y' ≤ 4)
    (dR' : 5 ≤ T.deg R') : (({x, y, x', y'} : Finset (Fin 13)).card = 4 ∧ ¬ T.Adj v w) := by
  have nd := L5.nd
  have nd' := M5.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at nd nd'
  obtain ⟨⟨hPQ, hPy, hPR, hPx⟩, ⟨hQy, hQR, hQx⟩, ⟨hyR, hyx⟩, hRx⟩ := nd
  obtain ⟨⟨-, hPy', hPR', hPx'⟩, ⟨hQy', hQR', hQx'⟩, ⟨hyR', hyx'⟩, hRx'⟩ := nd'
  obtain ⟨hvP, -, hvQ⟩ := L5.pq.ne
  obtain ⟨hvy, -, hvR⟩ := L5.rs.ne
  have hvx := L5.st.ne.2.2
  obtain ⟨hwP, -, hwQ⟩ := M5.pq.ne
  obtain ⟨hwy', -, hwR'⟩ := M5.rs.ne
  have hwx' := M5.st.ne.2.2
  have hvx' : v ≠ x' := by rintro rfl; omega
  have hvy' : v ≠ y' := by rintro rfl; omega
  have hwx : w ≠ x := by rintro rfl; omega
  have hwy : w ≠ y := by rintro rfl; omega
  have hRx1 : R ≠ x' := by rintro rfl; omega
  have hRy1 : R ≠ y' := by rintro rfl; omega
  have hRx2 : R' ≠ x := by rintro rfl; omega
  have hRy2 : R' ≠ y := by rintro rfl; omega
  have hPQv : T.Tri P Q v := L5.pq.rot
  have hPQw : T.Tri P Q w := M5.pq.rot
  have opp : ∀ z, T.Tri P Q z → z = v ∨ z = w := fun z hz => hPQv.two hPQw hwv.symm hz
  -- the four low vertices are different
  have xx : x ≠ x' := by
    rintro rfl
    have := closed4 (v := P) (a := Q) (b := v) (c := x) (d := w) hPQv (by tri L5.tp)
      (by tri M5.tp) (by tri M5.pq) hQx hwv.symm
    omega
  have yy : y ≠ y' := by
    rintro rfl
    have := closed4 (v := Q) (a := P) (b := v) (c := y) (d := w) (by tri hPQv) (by tri L5.qr)
      (by tri M5.qr) (by tri M5.pq) hPy hwv.symm
    omega
  have yx : y ≠ x' := by
    rintro rfl
    exact dist4 (z := y) (P := P) (Q := Q) (v := v) (R := R) (w := w) (by tri L5.qr)
      (by tri L5.rs) (by tri M5.tp) hQR hPQ hvP.symm hPR
      (fun h => by rcases opp y (by tri h) with h | h; exacts [hvy h.symm, hwy h.symm]) dy
  have xy : x ≠ y' := by
    rintro rfl
    exact dist4 (z := x) (P := Q) (Q := P) (v := v) (R := R) (w := w) (by tri L5.tp)
      (by tri L5.st) (by tri M5.qr) hPR (Ne.symm hPQ) hvQ.symm hQR
      (fun h => by rcases opp x (by tri h) with h | h; exacts [hvx h.symm, hwx h.symm]) dx
  refine ⟨?_, ?_⟩
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (Ne.symm hyx')]
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨yx, yy⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm hyx, xx, xy⟩
  · -- each would be the other's unmarked triggering partner
    intro h
    obtain ⟨c, hc⟩ := h.tri
    have e1 : w = R := by
      rcases L5.mem hc with e | e | e | e | e
      exacts [absurd e hwP, absurd e hwQ, absurd e hwy, e, absurd e hwx]
    subst e1
    -- then `x` is joined to `w`, and is one of its low neighbors
    rcases M5.mem (show T.Tri w x v by tri L5.st) with e | e | e | e | e
    · exact hPx e.symm
    · exact hQx e.symm
    · exact xy e
    · subst e; omega
    · exact xx e

/-- "Thus at least three lows are needed, and with exactly three, `w` is the third low." -/
theorem three_lows {P Q v w x y R : Fin 13} (hv : T.deg v = 5) (hP : 6 ≤ T.deg P)
    (hQ : 6 ≤ T.deg Q) (hw : T.Tri P Q w) (hwv : w ≠ v) (L5 : T.Link5 v P Q y R x)
    (dx : T.deg x ≤ 4) (dy : T.deg y ≤ 4) (dR : 5 ≤ T.deg R)
    (hw' : T.deg w ≤ 5 ∧ (T.deg w = 5 →
        ∃ y R x, T.Link5 w P Q y R x ∧ T.deg x ≤ 4 ∧ T.deg y ≤ 4 ∧ 5 ≤ T.deg R)) :
    3 ≤ (univ.filter fun u => T.deg u ≤ 4).card ∧
    ((univ.filter fun u => T.deg u ≤ 4).card = 3 → T.deg w ≤ 4 ∧
      (univ.filter fun u => T.deg u ≤ 4) = {x, y, w}) := by
  have hxy : x ≠ y := by
    have nd := L5.nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at nd
    exact Ne.symm nd.2.2.1.2
  obtain ⟨n1, n2⟩ := other_ne (by omega) (by omega) hw L5
  by_cases h5 : T.deg w = 5
  · obtain ⟨y', R', x', M5, dx', dy', dR'⟩ := hw'.2 h5
    have h4 := (marks_disjoint hv h5 hP hQ hwv L5 dx dy dR M5 dx' dy' dR').1
    have hs : ({x, y, x', y'} : Finset (Fin 13)) ⊆ univ.filter fun u => T.deg u ≤ 4 := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      simp only [mem_filter, mem_univ, true_and]
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have := card_le_card hs
    exact ⟨by omega, fun h => by omega⟩
  · have dw : T.deg w ≤ 4 := by have := hw'.1; omega
    have h3 : ({x, y, w} : Finset (Fin 13)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy, n1.symm]), card_pair n2.symm]
    have hs : ({x, y, w} : Finset (Fin 13)) ⊆ univ.filter fun u => T.deg u ≤ 4 := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      simp only [mem_filter, mem_univ, true_and]
      rcases hu with rfl | rfl | rfl <;> assumption
    have := card_le_card hs
    exact ⟨by omega, fun h => ⟨dw, (eq_of_subset_of_card_le hs (by omega)).symm⟩⟩

/-! ### Figure "The two flips" -/

/-- The first drawing: the hexagon `w P x R y Q` with `v` inside and the edge `PQ`; `vR` is dashed. -/
def fig1 (P Q v w x y R : Fin 13) : Finset (Finset (Fin 13)) :=
  {{P, Q, w}, {v, P, Q}, {v, Q, y}, {v, y, R}, {v, R, x}, {v, x, P}}
/-- The second: `vR` replaced by the new edge `xy`; now `PQ` is dashed. -/
def fig2 (P Q v w x y R : Fin 13) : Finset (Finset (Fin 13)) :=
  {{P, Q, w}, {v, P, Q}, {v, Q, y}, {x, y, v}, {x, y, R}, {v, x, P}}
/-- The third: `PQ` replaced by the new edge `vw`. -/
def fig3 (P Q v w x y R : Fin 13) : Finset (Finset (Fin 13)) :=
  {{v, w, P}, {v, w, Q}, {v, Q, y}, {x, y, v}, {x, y, R}, {v, x, P}}

/-- The drawings, on seven different vertices, are related by the two flips. -/
theorem figure_flips : flipL (fig1 0 1 2 3 4 5 6) 2 6 4 5 = fig2 0 1 2 3 4 5 6 ∧
    flipL (fig2 0 1 2 3 4 5 6) 0 1 2 3 = fig3 0 1 2 3 4 5 6 := by decide +kernel

set_option maxHeartbeats 1600000 in
/-- "For three initial marks, flip `vR` to `xy`, then `PQ` to `vw`. Both flips have low opposites at
the time of use, so are legal. The link at `v` becomes `(P,w,Q,y,x)`. Here `R` differs from `w`."
The three drawings are in the three graphs. Each flip lowers the excess as stated: in all by two, and
by one more if `R` was high; the independent-set restriction persists. -/
theorem figure_two_flips (hI : T.NoIndepThree)
    (h7 : ∀ v, T.deg v ≤ 7) (ht : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w)
    {P Q v w x y R : Fin 13}
    (hv : T.deg v = 5) (hP : 6 ≤ T.deg P) (hQ : 6 ≤ T.deg Q) (hw : T.Tri P Q w) (hwv : w ≠ v)
    (dw : T.deg w ≤ 4) (L5 : T.Link5 v P Q y R x) (dx : T.deg x ≤ 4) (dy : T.deg y ≤ 4)
    (dR : 5 ≤ T.deg R) : R ≠ w ∧ ∃ F1 : T.CanFlip v R x y, ∃ F2 : F1.flip.CanFlip P Q v w,
      F1.flip.deg v ≤ 4 ∧ F1.flip.deg w ≤ 4 ∧
      fig1 P Q v w x y R ⊆ T.faces ∧ fig2 P Q v w x y R ⊆ F1.flip.faces ∧
      fig3 P Q v w x y R ⊆ F2.flip.faces ∧ F2.flip.Link5 v P w Q y x ∧ F2.flip.deg v = 5 ∧
      F2.flip.deg R + 1 = T.deg R ∧
      F2.flip.excess + 2 + (if 6 ≤ T.deg R then 1 else 0) = T.excess ∧ F2.flip.NoIndepThree := by
  have nd := L5.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at nd
  obtain ⟨⟨hPQ, hPy, hPR, hPx⟩, ⟨hQy, hQR, hQx⟩, ⟨hyR, hyx⟩, hRx⟩ := nd
  obtain ⟨hvP, -, hvQ⟩ := L5.pq.ne
  obtain ⟨hvy, -, hvR⟩ := L5.rs.ne
  have hvx := L5.st.ne.2.2
  have hPQv : T.Tri P Q v := L5.pq.rot
  -- `w` is neither `x` nor `y`
  obtain ⟨-, hQw, hPw⟩ := hw.ne
  have hwx : w ≠ x := by
    rintro rfl
    exact low_opp4A hw hPQv hwv (by omega) (by omega) dw L5.tp.rot.swap.adj
  have hwy : w ≠ y := by
    rintro rfl
    exact low_opp4A hw hPQv hwv (by omega) (by omega) dw L5.qr.rot.rot.adj
  have hwR : w ≠ R := by rintro rfl; omega
  have F1 : T.CanFlip v R x y := canFlip_of_low (by tri L5.st) (by tri L5.rs) (by ne!)
    (by omega) (by omega) dx
  -- after the first flip
  have a1 : F1.flip.Tri P Q v := F1.tri_old hPQv (.inr (by nm!))
  have a2 : F1.flip.Tri P Q w := F1.tri_old hw (.inl (by nm!))
  have a3 : F1.flip.Tri v P x := F1.tri_old L5.tp.swap (.inr (by nm!))
  have a4 : F1.flip.Tri v Q y := F1.tri_old L5.qr (.inr (by nm!))
  have a5 : F1.flip.Tri x y v := F1.new1
  have a6 : F1.flip.Tri x y R := F1.new2
  have d1 := F1.deg_P
  have d2 := F1.deg_Q
  have d3 := F1.deg_X
  have d4 := F1.deg_Y
  have dP1 : F1.flip.deg P = T.deg P := F1.deg_other (by ne!) (by ne!) (by ne!) (by ne!)
  have dQ1 : F1.flip.deg Q = T.deg Q := F1.deg_other (by ne!) (by ne!) (by ne!) (by ne!)
  have dw1 : F1.flip.deg w = T.deg w := F1.deg_other hwv hwR hwx hwy
  have I1 := F1.noIndep hI dx dy (.inl (by omega))
  have E1 := F1.excess_low dx dy
  rw [ite_eq_right (by omega : ¬ 6 ≤ T.deg v)] at E1
  have F2 : F1.flip.CanFlip P Q v w := canFlip_of_low a1 a2 hwv.symm (by omega) (by omega)
    (by omega)
  have b1 : F2.flip.Tri v w P := F2.new1
  have b2 : F2.flip.Tri v w Q := F2.new2
  have b3 : F2.flip.Tri v P x := F2.tri_old a3 (.inr (by nm!))
  have b4 : F2.flip.Tri v Q y := F2.tri_old a4 (.inl (by nm!))
  have b5 : F2.flip.Tri x y v := F2.tri_old a5 (.inl (by nm!))
  have b6 : F2.flip.Tri x y R := F2.tri_old a6 (.inl (by nm!))
  have e1 := F2.deg_P
  have e2 := F2.deg_Q
  have e3 := F2.deg_X
  have e4 := F2.deg_Y
  have ex : F2.flip.deg x = F1.flip.deg x :=
    F2.deg_other (by ne!) (by ne!) (by ne!) (by ne!)
  have ey : F2.flip.deg y = F1.flip.deg y :=
    F2.deg_other (by ne!) (by ne!) (by ne!) (by ne!)
  have eR : F2.flip.deg R = F1.flip.deg R :=
    F2.deg_other (by ne!) (by ne!) (by ne!) (by ne!)
  have I2 := F2.noIndep I1 (by omega) (by omega) (by
    by_contra hc
    push Not at hc
    have := h7 P
    have := h7 Q
    exact hPQ (ht P Q (by omega) (by omega)))
  have E2 := F2.excess_low (by omega) (by omega)
  rw [ite_eq_left (by omega), ite_eq_left (by omega)] at E2
  have E3 : F2.flip.excess + 2 + (if 6 ≤ T.deg R then 1 else 0) = T.excess := by omega
  have ev : F2.flip.deg v = 5 := by omega
  have eRR : F2.flip.deg R + 1 = T.deg R := by omega
  -- the link of `v` is now `(P,w,Q,y,x)`
  have LL : F2.flip.Link5 v P w Q y x := ⟨b1.swap, by tri b2, b4, by tri b5, by tri b3,
    by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
       exact ⟨⟨hPw, hPQ, hPy, hPx⟩, ⟨by ne!, hwy, hwx⟩, ⟨hQy, hQx⟩, hyx⟩⟩
  have g1 : T.Tri v x P := by tri L5.tp
  have g2 : T.Tri v R x := by tri L5.st
  have g3 : T.Tri v y R := by tri L5.rs
  have g4 : F1.flip.Tri v x P := by tri a3
  have g5 : F2.flip.Tri v x P := by tri b3
  refine ⟨hwR.symm, F1, F2, by omega, by omega, ?_, ?_, ?_, LL, by omega, by omega, E3, I2⟩ <;>
  · intro f hf
    simp only [fig1, fig2, fig3, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hw | exact L5.pq | exact L5.qr | exact g3 | exact g2 | exact g1
                    | exact a2 | exact a1.rot.rot | exact a4 | exact a5 | exact a6 | exact g4
                    | exact b1 | exact b2 | exact b4 | exact b5 | exact b6 | exact g5

/-- "Thus for `i ≥ 1` the unmarked set is defect-free. Its sum is at least `5Y₆ + (4 + i)Y₅`": the
end of the argument at `H = 5`, with the set and its sum. -/
theorem marked_five (hR : ExcessThreeRings) (h2 : ExcessGeTwo) (hE : ExcessTwoIso)
    (h5 : T.excess = 5) (h3 : ∃ v, T.deg v = 3) (hI : T.NoIndepThree)
    (ht : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w)
    (ho : ∀ a b c d, T.Tri a b c → T.Tri a b d → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
      5 ≤ T.deg c ∨ 5 ≤ T.deg d) :
    ∃ S, (∀ a b, ¬ Defect T S a b) ∧ (∀ v, 6 ≤ T.deg v → v ∈ S) ∧ (∀ v ∈ S, 5 ≤ T.deg v) ∧
      5 * Y 6 + (4 + T.num 3) * Y 5 ≤ Zsum T S ∧ 4 * Y 6 + 5 * Y 5 < Zsum T S := by
  obtain ⟨S, h, hh, hl⟩ := markedSet h2 hE hR T h5.le (fun _ => h3) hI (deg_le_seven hI) ht ho
  exact ⟨S, supported_iff.1 h, hh, hl, sum_ge_five (deg_le_seven hI) h5 hh hl,
    five_enough (deg_le_seven hI) h5 hh hl⟩

/-- "For `H = 4`, `i = j = 0` ... marking all lows and continuing the rule works in this case." -/
theorem marked_four (hR : ExcessThreeRings) (h2 : ExcessGeTwo) (hE : ExcessTwoIso)
    (h4 : T.excess = 4) (hI : T.NoIndepThree) (ht : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w)
    (ho : ∀ a b c d, T.Tri a b c → T.Tri a b d → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
      5 ≤ T.deg c ∨ 5 ≤ T.deg d) :
    ∃ S, (∀ a b, ¬ Defect T S a b) ∧ (∀ v, 6 ≤ T.deg v → v ∈ S) ∧ ∀ v ∈ S, 5 ≤ T.deg v := by
  obtain ⟨S, h, hh, hl⟩ := markedSet h2 hE hR T (by omega) (fun h => by omega) hI
    (deg_le_seven hI) ht ho
  exact ⟨S, supported_iff.1 h, hh, hl⟩

end Ch4A
end KeplerHand
