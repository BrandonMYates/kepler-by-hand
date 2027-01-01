module

public import KeplerHand.Ch4A.Moves
public import KeplerHand.Ch4A.Marking
public import KeplerHand.Contracts.Graph
public import KeplerHand.Contracts.Ch5

/-! Chapter 4, "What a failed marking would force", in the paper's own steps. The drawings of
(F1), the insertion and the three rings enter only through the facts printed there. -/

@[expose] public section

namespace KeplerHand
open SphereTri Ch4B

/-! ### Read off the drawings -/

/-- In (F1) there are two high vertices. -/
theorem split_highs : 6 ≤ degF splitFaces 0 ∧ 6 ≤ degF splitFaces 1 := by decide +kernel
/-- In (F1): the ordinary vertices adjacent to the low vertex see both highs. -/
theorem split_sees : ∀ l, degF splitFaces l ≤ 4 → ∀ v, degF splitFaces v = 5 →
    adjF splitFaces v l → adjF splitFaces v 0 ∧ adjF splitFaces v 1 := by decide +kernel
/-- In (F1): the ordinary neighbors of the low vertex alternate with the highs in its link. -/
theorem split_alternate : ∀ l, degF splitFaces l ≤ 4 → ∀ a, degF splitFaces a = 5 →
    adjF splitFaces l a → ∀ b, degF splitFaces b = 5 → adjF splitFaces l b →
    ¬ adjF splitFaces a b := by decide +kernel
/-- The insertion has no degree four. -/
theorem insertion_no_four : ∀ v, degF insertionFaces v ≠ 4 := by decide +kernel

/-- The table for the rings: two low vertices are not adjacent, and an ordinary opposite of one
of them across an ordinary edge does not see the other. -/
def RingLows (L : Finset (Finset (Fin 13))) : Prop :=
  (∀ l, degF L l ≤ 4 → ∀ m, degF L m ≤ 4 → ¬ adjF L l m) ∧
  ∀ l, degF L l ≤ 4 → ∀ m, degF L m ≤ 4 → l ≠ m → ∀ a, degF L a = 5 → ∀ b, degF L b = 5 →
    {l, a, b} ∈ L → ∀ v, v ≠ l → degF L v = 5 → {v, a, b} ∈ L → ¬ adjF L v m
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
instance (L : Finset (Finset (Fin 13))) : Decidable (RingLows L) := by
  unfold RingLows; infer_instance
theorem fan_lows : RingLows ringFanFaces := by decide +kernel
theorem ears1_lows : RingLows ringEars1Faces := by decide +kernel
theorem ears2_lows : RingLows ringEars2Faces := by decide +kernel

/-! The same facts in any copy of the drawings. -/
section
variable {T : SphereTri 13}

theorem f1_sees (h : T.IsoTo splitFaces) : ∃ A B, A ≠ B ∧ 6 ≤ T.deg A ∧ 6 ≤ T.deg B ∧
    ∀ l v, T.deg l ≤ 4 → T.deg v = 5 → T.Adj v l → T.Adj v A ∧ T.Adj v B := by
  obtain ⟨σ, h⟩ := h
  refine ⟨σ 0, σ 1, fun e => absurd (σ.injective e) (by decide), ?_, ?_, ?_⟩
  · rw [deg_iso h]; exact split_highs.1
  · rw [deg_iso h]; exact split_highs.2
  · intro l v hl hv ha
    obtain ⟨l, rfl⟩ := σ.surjective l
    obtain ⟨v, rfl⟩ := σ.surjective v
    rw [deg_iso h] at hl hv
    rw [adj_iso h] at ha ⊢
    rw [adj_iso h]
    exact split_sees l hl v hv ha

theorem f1_alternate (h : T.IsoTo splitFaces) {l a b : Fin 13} (hl : T.deg l ≤ 4)
    (ha : T.deg a = 5) (hb : T.deg b = 5) (hla : T.Adj l a) (hlb : T.Adj l b) :
    ¬ T.Adj a b := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨l, rfl⟩ := σ.surjective l
  obtain ⟨a, rfl⟩ := σ.surjective a
  obtain ⟨b, rfl⟩ := σ.surjective b
  rw [deg_iso h] at hl ha hb
  rw [adj_iso h] at hla hlb ⊢
  exact split_alternate l hl a ha hla b hb hlb

theorem rings_or (hR : ExcessThreeRings) (h3 : T.excess = 3) (hI : T.NoIndepThree)
    {l : Fin 13} (hl : T.deg l = 4) : ∃ L, T.IsoTo L ∧ RingLows L := by
  rcases hR T h3 hI with ⟨σ, h⟩ | h | h | h
  · obtain ⟨l, rfl⟩ := σ.surjective l
    rw [deg_iso h] at hl
    exact absurd hl (insertion_no_four l)
  exacts [⟨_, h, fan_lows⟩, ⟨_, h, ears1_lows⟩, ⟨_, h, ears2_lows⟩]

theorem ring_nadj {L} (h : T.IsoTo L) (hL : RingLows L) {l m : Fin 13} (hl : T.deg l ≤ 4)
    (hm : T.deg m ≤ 4) : ¬ T.Adj l m := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨l, rfl⟩ := σ.surjective l
  obtain ⟨m, rfl⟩ := σ.surjective m
  rw [deg_iso h] at hl hm
  rw [adj_iso h]
  exact hL.1 l hl m hm

theorem ring_opposite {L} (h : T.IsoTo L) (hL : RingLows L) {l m a b v : Fin 13}
    (hl : T.deg l ≤ 4) (hm : T.deg m ≤ 4) (hlm : l ≠ m) (ha : T.deg a = 5) (hb : T.deg b = 5)
    (h1 : T.Tri l a b) (hvl : v ≠ l) (hv : T.deg v = 5) (h2 : T.Tri v a b) : ¬ T.Adj v m := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨l, rfl⟩ := σ.surjective l
  obtain ⟨m, rfl⟩ := σ.surjective m
  obtain ⟨a, rfl⟩ := σ.surjective a
  obtain ⟨b, rfl⟩ := σ.surjective b
  obtain ⟨v, rfl⟩ := σ.surjective v
  rw [deg_iso h] at hl hm ha hb hv
  rw [tri_iso h] at h1 h2
  rw [adj_iso h]
  exact hL.2 l hl m hm (fun e => hlm (by rw [e])) a ha b hb h1 v (fun e => hvl (by rw [e])) hv h2
end

section
variable {T : SphereTri 13}

set_option maxHeartbeats 1600000 in
/-- If both opposites of the defect are ordinary, their four initial marks are different, and
there are too many low vertices. -/
theorem four_marks (h5 : T.excess ≤ 5) (h3 : T.excess = 5 → ∃ v, T.deg v = 3)
    {P Q v w x y R x' y' R' : Fin 13}
    (hv : T.deg v = 5) (hw : T.deg w = 5) (hP : 6 ≤ T.deg P) (hQ : 6 ≤ T.deg Q) (hwv : w ≠ v)
    (L5 : T.Link5 v P Q y R x) (dx : T.deg x ≤ 4) (dy : T.deg y ≤ 4) (dR : 5 ≤ T.deg R)
    (M5 : T.Link5 w P Q y' R' x') (dx' : T.deg x' ≤ 4) (dy' : T.deg y' ≤ 4)
    (dR' : 5 ≤ T.deg R') : False := by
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
  have h1 := T.excess_add
  have h2 : ∑ u ∈ ({x, y, x', y'} : Finset (Fin 13)), (5 - T.deg u) ≤ ∑ u, (5 - T.deg u) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have e : ∑ u ∈ ({x, y, x', y'} : Finset (Fin 13)), (5 - T.deg u) =
      (5 - T.deg x) + ((5 - T.deg y) + ((5 - T.deg x') + (5 - T.deg y'))) := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [Finset.mem_singleton]; exact Ne.symm hyx'
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨yx, yy⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨Ne.symm hyx, xx, xy⟩
  obtain ⟨t, ht⟩ := h3 (by omega)
  by_cases hts : t ∈ ({x, y, x', y'} : Finset (Fin 13))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hts
    rcases hts with rfl | rfl | rfl | rfl <;> omega
  · have h4 : ∑ u ∈ insert t ({x, y, x', y'} : Finset (Fin 13)), (5 - T.deg u) ≤
        ∑ u, (5 - T.deg u) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_insert hts] at h4
    omega

set_option maxHeartbeats 1600000 in
/-- Three initial marks `x, y, w`. Flip `vR` to `xy`, then `PQ` to `vw`. -/
theorem two_flips (h2 : ExcessGeTwo) (hE : ExcessTwoIso) (hR : ExcessThreeRings)
    (h5 : T.excess ≤ 5) (h3 : T.excess = 5 → ∃ v, T.deg v = 3) (hI : T.NoIndepThree)
    (h7 : ∀ v, T.deg v ≤ 7) (ht : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w)
    {P Q v w x y R : Fin 13}
    (hv : T.deg v = 5) (hP : 6 ≤ T.deg P) (hQ : 6 ≤ T.deg Q) (hw : T.Tri P Q w) (hwv : w ≠ v)
    (dw : T.deg w ≤ 4) (L5 : T.Link5 v P Q y R x) (dx : T.deg x ≤ 4) (dy : T.deg y ≤ 4)
    (dR : 5 ≤ T.deg R) : False := by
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
  have near : ∀ u, F2.flip.Adj v u → u = P ∨ u = w ∨ u = Q ∨ u = y ∨ u = x := fun u hu => by
    obtain ⟨c, hc⟩ := hu.tri
    exact LL.mem hc
  -- the three lows
  have hdef := T.excess_add
  have h3s : ∑ u ∈ ({x, y, w} : Finset (Fin 13)), (5 - T.deg u) =
      (5 - T.deg x) + ((5 - T.deg y) + (5 - T.deg w)) := by
    rw [Finset.sum_insert (by simp [Ne.symm hyx, Ne.symm hwx]), Finset.sum_pair (Ne.symm hwy)]
  have h3le : ∑ u ∈ ({x, y, w} : Finset (Fin 13)), (5 - T.deg u) ≤ ∑ u, (5 - T.deg u) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hxy : F2.flip.Adj x y := b5.adj
  have hRx' : F2.flip.Adj R x := b6.rot.rot.adj
  have hRy' : F2.flip.Adj R y := b6.rot.rot.swap.adj
  have dy2 : F2.flip.deg y = T.deg y + 1 := by omega
  have dx2 : F2.flip.deg x = T.deg x + 1 := by omega
  have hvw' : F2.flip.Adj v w := b1.adj
  have hvx' : F2.flip.Adj v x := b3.swap.adj
  have hvy' : F2.flip.Adj v y := b4.swap.adj
  have hnPQ : ¬ (6 ≤ F2.flip.deg P ∧ 6 ≤ F2.flip.deg Q) := by
    rintro ⟨h, h'⟩
    have := h7 P
    have := h7 Q
    exact hPQ (ht P Q (by omega) (by omega))
  clear I1 E1 ev
  have ev : F2.flip.deg v = 5 := by omega
  rcases (by omega : T.excess = 5 ∨ T.excess = 4) with he | he
  · -- one of `x, y, w` has degree three, and keeps degree four
    obtain ⟨t, h3t⟩ := h3 he
    have htm : t = x ∨ t = y ∨ t = w := by
      by_contra hc
      have hts : t ∉ ({x, y, w} : Finset (Fin 13)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hc
      have h4 : ∑ u ∈ insert t ({x, y, w} : Finset (Fin 13)), (5 - T.deg u) ≤
          ∑ u, (5 - T.deg u) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_insert hts, Finset.sum_insert (by simp [Ne.symm hyx, Ne.symm hwx]),
        Finset.sum_pair (Ne.symm hwy)] at h4
      omega
    by_cases hR6 : 6 ≤ T.deg R
    · -- excess two: `v` sees the low vertex and at most one high
      rw [ite_eq_left hR6] at E3
      obtain ⟨A, B, hAB, hA, hB, hs⟩ := f1_sees (hE F2.flip (by omega))
      have hvt : F2.flip.Adj v t := by rcases htm with rfl | rfl | rfl <;> assumption
      have dt : F2.flip.deg t ≤ 4 := by rcases htm with rfl | rfl | rfl <;> omega
      obtain ⟨hvA, hvB⟩ := hs t v dt ev hvt
      have pq : ∀ u, 6 ≤ F2.flip.deg u → F2.flip.Adj v u → u = P ∨ u = Q := by
        intro u hu hvu
        rcases near u hvu with rfl | rfl | rfl | rfl | rfl
        · exact .inl rfl
        · omega
        · exact .inr rfl
        · omega
        · omega
      rcases pq A hA hvA with rfl | rfl <;> rcases pq B hB hvB with rfl | rfl
      · exact hAB rfl
      · exact hnPQ ⟨hA, hB⟩
      · exact hnPQ ⟨hB, hA⟩
      · exact hAB rfl
    · -- excess three: a ring, with lows `R` and `w`
      rw [ite_eq_right hR6] at E3
      obtain ⟨L, hL, hrl⟩ := rings_or hR (l := R) (by omega) I2 (by omega)
      have hna := fun m (hm : F2.flip.deg m ≤ 4) =>
        ring_nadj hL hrl (l := R) (m := m) (by omega) hm
      rcases htm with rfl | rfl | rfl
      · exact hna _ (by omega) hRx'
      · exact hna _ (by omega) hRy'
      · exact ring_opposite hL hrl (l := R) (m := t) (a := x) (b := y) (v := v) (by omega)
          (by omega) (Ne.symm hwR) (by omega) (by omega) b6.rot.rot hvR ev b5.rot.rot hvw'
  · -- three fours
    by_cases hR6 : 6 ≤ T.deg R
    · rw [ite_eq_left hR6] at E3
      have := h2 F2.flip
      omega
    · rw [ite_eq_right hR6] at E3
      exact f1_alternate (hE F2.flip (by omega)) (l := R) (a := x) (b := y) (by omega) (by omega)
        (by omega) hRx' hRy' hxy
end

/-- The marking rule succeeds. The first hypotheses are Appendix A of Chapter 2 and Chapter 5. -/
theorem markedSet (h2 : ExcessGeTwo) (hE : ExcessTwoIso) (hR : ExcessThreeRings) : MarkedSet := by
  intro T h5 h3 hI h7 ht ho
  obtain ⟨S, hS, hdef⟩ := T.exists_marking
  refine ⟨S, fun a ha b hb hab => ?_, hS.high, hS.low⟩
  by_contra hc
  have hc' : ∀ c, T.Tri a b c → c ∉ S := by
    intro c hf hcS
    refine hc ⟨_, hf, by simp, by simp, fun u hu => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  obtain ⟨hP, hQ⟩ := hdef a ha b hb hab hc'
  obtain ⟨v, hv⟩ := hab.tri
  obtain ⟨w, hwv, hw, -⟩ := hv.other
  have hvS := hc' v hv
  have hwS := hc' w hw
  have dv : T.deg v ≤ 5 := by by_contra h; exact hvS (hS.high v (by omega))
  have dw : T.deg w ≤ 5 := by by_contra h; exact hwS (hS.high w (by omega))
  have ho' := ho a b v w hv hw hwv.symm hP hQ
  have pic := fun u (hu : T.Tri a b u) (h1 : u ∉ S) (h2 : T.deg u = 5) =>
    hS.pic u h1 h2 a b hP hQ hu.rot.rot
  by_cases h1 : T.deg v = 5
  · obtain ⟨y, R, x, L5, dx, dy, dR⟩ := pic v hv hvS h1
    by_cases h2' : T.deg w = 5
    · obtain ⟨y', R', x', M5, dx', dy', dR'⟩ := pic w hw hwS h2'
      exact four_marks h5 h3 h1 h2' hP hQ hwv L5 (by omega) (by omega) dR M5 (by omega)
        (by omega) dR'
    · exact two_flips h2 hE hR h5 h3 hI h7 ht h1 hP hQ hw hwv (by omega) L5 (by omega) (by omega) dR
  · obtain ⟨y, R, x, L5, dx, dy, dR⟩ := pic w hw hwS (by omega)
    exact two_flips h2 hE hR h5 h3 hI h7 ht (by omega) hP hQ hv hwv.symm (by omega) L5 (by omega) (by omega)
      dR

end KeplerHand
