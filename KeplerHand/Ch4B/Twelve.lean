module

public import KeplerHand.Ch4B.Ring
public import KeplerHand.Tri.Small

/-! Twelve vertices, no separating triangle, no vertex of degree three: excess one is impossible
and excess two leaves two graphs (Chapter 4, "One degree-three vertex and one degree-four",
after deleting the degree-three vertex). -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
open Finset

/-- total excess and total deficit -/
theorem deficit12 (T : SphereTri 12) : ∑ v, (5 - T.deg v) = T.excess := by
  have := T.excess_add; omega

theorem sum3 {f : Fin 12 → ℕ} {a b c : Fin 12} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c ≤ ∑ v, f v := by
  calc _ = ∑ v ∈ {a, b, c}, f v := by
        rw [sum_insert (by simp [hab, hac]), sum_pair hbc]; ring
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
theorem sum2 {f : Fin 12 → ℕ} {a b : Fin 12} (hab : a ≠ b) : f a + f b ≤ ∑ v, f v := by
  calc _ = ∑ v ∈ {a, b}, f v := by rw [sum_pair hab]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
theorem sum1 {f : Fin 12 → ℕ} (a : Fin 12) : f a ≤ ∑ v, f v := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)

variable {T : SphereTri 12}

/-- the standing hypotheses -/
structure Twelve (T : SphereTri 12) : Prop where
  flag : T.Flag
  four : ∀ v, 4 ≤ T.deg v
  exc : T.excess ≤ 2

namespace Twelve
variable (h : Twelve T)
include h

theorem lows3 {a b c : Fin 12} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : T.deg a = 4)
    (hb : T.deg b = 4) : 5 ≤ T.deg c := by
  have := T.deficit12
  have := sum3 (f := fun v => 5 - T.deg v) hab hac hbc
  have := h.exc
  omega

/-- Two vertices of degree four are not joined. -/
theorem nlow {a b : Fin 12} (hab : T.Adj a b) (ha : T.deg a = 4) : T.deg b ≠ 4 := fun hb => by
  obtain ⟨_, _, _, _, L⟩ := h.flag.exists_low_pair hab ha hb
  exact no_adj_lows h.flag L fun v h1 h2 => h.lows3 hab.1 h1.symm h2.symm ha hb

theorem highs {a b c : Fin 12} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : 6 ≤ T.deg a)
    (hb : 6 ≤ T.deg b) : T.deg c ≤ 5 := by
  have := sum3 (f := fun v => T.deg v - 5) hab hac hbc
  have := h.exc
  unfold excess at this
  omega

theorem high_seven {a c : Fin 12} (hac : a ≠ c) (ha : 7 ≤ T.deg a) : T.deg c ≤ 5 := by
  have := sum2 (f := fun v => T.deg v - 5) hac
  have := h.exc
  unfold excess at this
  omega

theorem le_seven (a : Fin 12) : T.deg a ≤ 7 := by
  have := sum1 (f := fun v => T.deg v - 5) a
  have := h.exc
  unfold excess at this
  omega

theorem high_six {a c : Fin 12} (hac : a ≠ c) (ha : 6 ≤ T.deg a) (hc : 6 ≤ T.deg c) : T.deg a = 6 := by
  have := h.high_seven hac
  have := h.le_seven a
  omega

theorem hlow {U : Fin 12} {d : ℕ} {r : ZMod d → Fin 12} (hr : T.Cyc U r) (i : ZMod d)
    (h4 : T.deg (r i) = 4) : T.deg (r (i + 1)) ≠ 4 := h.nlow (hr.face i).rot.adj h4

/-- number of low vertices on the link -/
theorem low_card {U : Fin 12} {d : ℕ} [NeZero d] {r : ZMod d → Fin 12} (hr : T.Cyc U r) :
    (univ.filter fun i => T.deg (r i) = 4).card ≤ T.excess := by
  rw [← T.deficit12]
  calc _ = ((univ.filter fun i => T.deg (r i) = 4).image r).card := (card_image_of_injective _ hr.inj).symm
    _ = ∑ v ∈ (univ.filter fun i => T.deg (r i) = 4).image r, 1 := by simp
    _ ≤ ∑ v ∈ (univ.filter fun i => T.deg (r i) = 4).image r, (5 - T.deg v) := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
        rw [(mem_filter.1 hi).2]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

section six
variable {U : Fin 12} {r w : ZMod 6 → Fin 12} (hR : T.Ring U r w)
include hR

/-- no two thirds coincide at a distance of two -/
theorem coin2 (i j : ZMod 6) (hij : j = i + 1 + 1) : w i ≠ w j := fun e => by
  subst hij
  rcases hR.coin h.flag le_rfl h.four (h.hlow hR.cyc) e (by clear e; revert i; decide) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, -, e, -⟩
  · revert e; clear e; revert i; decide
  · revert e; clear e; revert i; decide
  · exact e rfl

/-- all thirds are different from the vertices of the ring -/
theorem wr (i j : ZMod 6) : w i ≠ r j := hR.w_ne_r h.flag (by norm_num) i j

/-- the thirds on opposite edges of the ring are different -/
theorem coin3 (hU : 6 ≤ T.deg U) (e : w 0 = w 3) : False := by
  have rn : ∀ i j : ZMod 6, i ≠ j → r i ≠ r j := fun i j h e => h (hR.cyc.inj e)
  have hV : 6 ≤ T.deg (w 0) := by
    rcases hR.coin h.flag le_rfl h.four (h.hlow hR.cyc) e (by decide) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨h, -⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact h
  have hUV : U ≠ w 0 := (hR.wU 0).symm
  have hV6 : T.deg (w 0) = 6 := h.high_six hUV.symm hV hU
  have h5 : ∀ v, v ≠ U → v ≠ w 0 → T.deg v ≤ 5 := fun v h1 h2 => h.highs hUV h1.symm h2.symm hU hV
  have hr5 : ∀ i, T.deg (r i) ≤ 5 := fun i => h5 _ (hR.cyc.adj i).1.symm (h.wr hR 0 i).symm
  have rr : ∀ i, T.deg (r i) ≠ 4 → T.deg (r i) = 5 := fun i h1 => by
    have := hr5 i; have := h.four (r i); omega
  have d1 : T.deg (r 1) = 5 := rr 1 fun e' => h.coin2 hR 1 3 rfl ((hR.deg_merge (by norm_num) 0 e').trans e)
  have d0 : T.deg (r 0) = 5 := rr 0 fun e' =>
    h.coin2 hR 3 5 rfl (e.symm.trans (hR.deg_merge (by norm_num) 5 e'))
  have d3 : T.deg (r 3) = 5 := rr 3 fun e' =>
    h.coin2 hR 0 2 rfl (e.trans (hR.deg_merge (by norm_num) 2 e'))
  have d4 : T.deg (r 4) = 5 := rr 4 fun e' =>
    h.coin2 hR 4 0 rfl ((hR.deg_merge (by norm_num) 3 e').trans e.symm)
  have w1 : T.Tri (r 1) (w 0) (w 1) := hR.wedge (by norm_num) 0 d1
  have w5 : T.Tri (r 0) (w 5) (w 0) := hR.wedge (by norm_num) 5 d0
  have w2 : T.Tri (r 3) (w 2) (w 3) := hR.wedge (by norm_num) 2 d3
  have w3 : T.Tri (r 4) (w 3) (w 4) := hR.wedge (by norm_num) 3 d4
  have r0 : T.Tri (r 0) (r 1) (w 0) := hR.rim 0
  have r1 : T.Tri (r 1) (r 2) (w 1) := hR.rim 1
  have r2 : T.Tri (r 2) (r 3) (w 2) := hR.rim 2
  have r3 : T.Tri (r 3) (r 4) (w 3) := hR.rim 3
  rw [← e] at w2 w3 r3
  obtain ⟨c, hc, c0, c1⟩ := exists_cyc (a := r 0) (b := r 1) hV6 (by perm r0)
  have cn : ∀ i j : ZMod 6, i ≠ j → c i ≠ c j := fun i j h e => h (hc.inj e)
  have f0 : T.Tri (w 0) (c 0) (c 1) := hc.face 0
  have f1 : T.Tri (w 0) (c 1) (c 2) := hc.face 1
  have f2 : T.Tri (w 0) (c 2) (c 3) := hc.face 2
  have f3 : T.Tri (w 0) (c 3) (c 4) := hc.face 3
  have f4 : T.Tri (w 0) (c 4) (c 5) := hc.face 4
  have f5 : T.Tri (w 0) (c 5) (c 0) := hc.face 5
  have c2 : c 2 = w 1 := by
    rw [c1] at f1 f0
    exact Tri.last (a := w 0) (b := r 1) (c := r 0) (d := w 1) (by perm r0) (by perm w1) (h.wr hR 1 0).symm f1
      (by rw [← c0]; exact cn _ _ (by decide))
  have c5 : c 5 = w 5 := by
    rw [c0] at f5
    exact Tri.last (a := w 0) (b := r 0) (c := r 1) (d := w 5) (by perm r0) (by perm w5) (h.wr hR 5 1).symm (by perm f5)
      (by rw [← c1]; exact cn _ _ (by decide))
  obtain ⟨k, hk⟩ := hc.all (r 3) (r 4) (by perm r3)
  have k3 : k = 3 := by
    have a3 : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5 → r 3 ≠ c i ∧ r 4 ≠ c i := by
      rintro i (rfl | rfl | rfl | rfl)
      · rw [c0]; exact ⟨rn _ _ (by decide), rn _ _ (by decide)⟩
      · rw [c1]; exact ⟨rn _ _ (by decide), rn _ _ (by decide)⟩
      · rw [c2]; exact ⟨(h.wr hR 1 3).symm, (h.wr hR 1 4).symm⟩
      · rw [c5]; exact ⟨(h.wr hR 5 3).symm, (h.wr hR 5 4).symm⟩
    by_contra hk3
    have : (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 5) ∨ (k + 1 = 0 ∨ k + 1 = 1 ∨ k + 1 = 2 ∨ k + 1 = 5) := by
      revert hk3; clear hk; revert k; decide
    rcases this with h | h <;> rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [(a3 _ h).1 h1, (a3 _ h).2 h2, (a3 _ h).2 h2, (a3 _ h).1 h1]
  subst k3
  have hk' : (r 3 = c 3 ∧ r 4 = c 4) ∨ (r 3 = c 4 ∧ r 4 = c 3) := hk
  rcases hk' with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [← e3, c2] at f2
    have e12 : w 1 = w 2 := Tri.last (a := w 0) (b := r 3) (c := r 4) (d := w 2) (by perm r3) (by perm w2)
      (h.wr hR 2 4).symm (by perm f2) (h.wr hR 1 4)
    rw [← e12] at r2
    have g4 : T.deg (w 1) ≤ 4 := deg_le_fourB (a := r 1) (b := r 2) (c := r 3) (d := w 0) (by perm r1) (by perm r2)
      (by perm f2) (by perm w1) (rn _ _ (by decide)) (h.wr hR 0 2).symm
    have g2 : T.deg (r 2) ≤ 4 := hR.merge_deg (by norm_num) 1 e12.symm
    exact h.nlow (a := w 1) (b := r 2) r1.rot.rot.swap.adj (le_antisymm g4 (h.four _)) (le_antisymm g2 (h.four _))
  · rw [← e4, c2] at f2
    have e14 : w 1 = w 4 := Tri.last (a := w 0) (b := r 4) (c := r 3) (d := w 4) (by perm r3) (by perm w3)
      (h.wr hR 4 3).symm (by perm f2) (h.wr hR 1 3)
    rcases hR.coin h.flag le_rfl h.four (h.hlow hR.cyc) e14 (by decide) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨h6, -⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · have := h5 (w 1) (hR.wU 1) (by rw [← c2]; exact (hc.adj 2).1.symm)
      omega

/-- Thirds coincide only at a low vertex of the ring. -/
theorem hw6 (hU : 6 ≤ T.deg U) (i j : ZMod 6) (e : w i = w j) (hij : i ≠ j) :
    T.deg (r i) = 4 ∨ T.deg (r j) = 4 := by
  rcases hR.coin h.flag le_rfl h.four (h.hlow hR.cyc) e hij with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, h1, h2, h3, h4⟩
  · exact .inr e
  · exact .inl e
  · exfalso
    have hj : j = i + 3 := by
      have key : ∀ i j : ZMod 6, j = i ∨ j = i + 1 ∨ i = j + 1 ∨ j = i + 1 + 1 ∨ i = j + 1 + 1 ∨ j = i + 3 := by
        decide
      rcases key i j with x | x | x | x | x | x
      exacts [absurd x.symm hij, absurd x h1, absurd x h2, absurd x h3, absurd x h4, x]
    subst hj
    refine h.coin3 (hR.rot i) hU ?_
    simpa [add_comm] using e

/-- Auxiliary to `outer`: a neighbor `y` of the high vertex `r 0`, between `w 0` and `w 5`. -/
theorem outer_aux (hU : 6 ≤ T.deg U) (h0 : 6 ≤ T.deg (r 0)) {y : Fin 12} (f3 : T.Tri (r 0) (w 0) y)
    (f4 : T.Tri (r 0) y (w 5)) (yU : y ≠ U) (yr : ∀ i, y ≠ r i) : y ≠ w 1 ∧ y ≠ w 2 := by
  have rn : ∀ i j : ZMod 6, i ≠ j → r i ≠ r j := fun i j h e => h (hR.cyc.inj e)
  have hUV : U ≠ r 0 := (hR.cyc.adj 0).1
  have hV6 : T.deg (r 0) = 6 := h.high_six hUV.symm h0 hU
  have h5 : ∀ v, v ≠ U → v ≠ r 0 → T.deg v ≤ 5 := fun v h1 h2 => h.highs hUV h1.symm h2.symm hU h0
  have rr : ∀ i, i ≠ 0 → T.deg (r i) ≠ 4 → T.deg (r i) = 5 := fun i hi h1 => by
    have := h5 (r i) (hR.cyc.adj i).1.symm (rn _ _ hi); have := h.four (r i); omega
  have u0 : T.Tri U (r 0) (r 1) := hR.cyc.face 0
  have u5 : T.Tri U (r 5) (r 0) := hR.cyc.face 5
  have r0 : T.Tri (r 0) (r 1) (w 0) := hR.rim 0
  have r1 : T.Tri (r 1) (r 2) (w 1) := hR.rim 1
  have r2 : T.Tri (r 2) (r 3) (w 2) := hR.rim 2
  have r3 : T.Tri (r 3) (r 4) (w 3) := hR.rim 3
  have r4 : T.Tri (r 4) (r 5) (w 4) := hR.rim 4
  have r5 : T.Tri (r 5) (r 0) (w 5) := hR.rim 5
  have h05 : w 0 ≠ w 5 := by
    intro e
    rcases h.hw6 hR hU 0 5 e (by decide) with x | x
    · omega
    · have := h.four (r 0)
      have x' : w (5 + 1) = w 5 := e
      have := hR.merge_deg (by norm_num) 5 x'
      have : T.deg (r 0) ≤ 4 := this
      omega
  have ya : T.Adj (r 0) y := f4.adj
  have yw0 : y ≠ w 0 := f3.ne.2.1.symm
  have yw5 : y ≠ w 5 := f4.ne.2.1
  -- `y` misses the two neighbors of `r 0` on the ring
  have y1 : ¬ T.Adj (y) (r 1) := fun a => by
    rcases hR.at_rim 0 (x := y) (by
      have t := h.flag _ _ _ ya a r0.adj
      have t' : T.Tri (r 0) (r 1) y := by perm t
      exact t') with e | e
    exacts [yU e, yw0 e]
  have y5 : ¬ T.Adj (y) (r 5) := fun a => by
    rcases hR.at_rim 5 (x := y) (by
      have t := h.flag _ _ _ ya a r5.adj.symm
      have t' : T.Tri (r 5) (r 0) y := by perm t
      exact t') with e | e
    exacts [yU e, yw5 e]
  have hy5 := h5 (y) yU (yr 0)
  refine ⟨fun e => y1 (by rw [e]; exact r1.rot.rot.adj), fun e => ?_⟩
  have g2 : T.Tri y (r 2) (r 3) := by rw [e]; perm r2
  obtain ⟨m, hm⟩ : ∃ m, T.deg y = m := ⟨_, rfl⟩
  obtain ⟨q, hq, q0, q1⟩ := exists_cyc hm g2
  have := h.four y
  have m45 : m = 4 ∨ m = 5 := by omega
  obtain ⟨k, hk⟩ := hq.of_adj ya.symm
  have na : ∀ i, T.Adj (r 0) (r i) → i = 1 ∨ i = 5 := fun i a => by
    rcases hR.cyc.chord h.flag a with h | h
    · left; simpa using h
    · right; revert h; clear * -; revert i; decide
  have k0 : ¬ T.Adj (r 0) (r 2) := fun a => by have := na 2 a; revert this; decide
  have k1 : ¬ T.Adj (r 0) (r 3) := fun a => by have := na 3 a; revert this; decide
  have k4 : ¬ T.Adj (r 0) (r 4) := fun a => by have := na 4 a; revert this; decide
  rcases m45 with rfl | rfl
  · have a1 : T.Adj (q 1) (q 2) := (hq.face 1).rot.adj
    have a3 : T.Adj (q 3) (q 0) := (hq.face 3).rot.adj
    fin_cases k
    · exact rn 0 2 (by decide) (hk.trans q0)
    · exact rn 0 3 (by decide) (hk.trans q1)
    · exact k1 (by rw [hk, ← q1]; exact a1.symm)
    · exact k0 (by rw [hk, ← q0]; exact a3)
  · have qn : ∀ i j : ZMod 5, i ≠ j → q i ≠ q j := fun i j h e => h (hq.inj e)
    have a1 : T.Tri y (q 1) (q 2) := hq.face 1
    have a2 : T.Tri y (q 2) (q 3) := hq.face 2
    have a3 : T.Tri y (q 3) (q 4) := hq.face 3
    have a4 : T.Tri y (q 4) (q 0) := hq.face 4
    have k3 : r 0 = q 3 := by
      fin_cases k
      · exact absurd (hk.trans q0) (rn 0 2 (by decide))
      · exact absurd (hk.trans q1) (rn 0 3 (by decide))
      · exact absurd (by rw [hk, ← q1]; exact a1.rot.adj.symm) k1
      · exact hk
      · exact absurd (by rw [hk, ← q0]; exact a4.rot.adj) k0
    rw [← k3] at a2 a3
    rw [q1] at a1
    rw [q0] at a4
    have t0 : T.Tri y (r 0) (w 0) := by perm f3
    have t5 : T.Tri y (r 0) (w 5) := by perm f4
    have e4 := t0.two t5 h05 a3
    have e2 := t0.two t5 h05 a2.swap
    have h24 : q 2 ≠ q 4 := qn _ _ (by decide)
    have d2 : T.deg (r 2) = 5 := rr 2 (by decide) fun e' => y1 (by
      have : w 2 = w 1 := hR.deg_merge (by norm_num) 1 e'
      rw [e, this]; exact r1.rot.rot.adj)
    have x2 : T.Tri (r 2) (w 1) (w 2) := hR.wedge (by norm_num) 1 d2
    rw [← e] at x2 r2
    have e41 : q 4 = w 1 := Tri.last (a := y) (b := r 2) (c := r 3) (d := w 1) (by perm r2) (by perm x2)
      (h.wr hR 1 3).symm (by perm a4) (by rw [← q1]; exact qn _ _ (by decide))
    have e42 : q 4 = w 0 := e4.resolve_right fun x => h.coin2 hR 5 1 rfl (x.symm.trans e41)
    have e25 : q 2 = w 5 := e2.resolve_left fun x => h24 (x.trans e42.symm)
    by_cases d3 : T.deg (r 3) = 4
    · have m3 : w 3 = w 2 := hR.deg_merge (by norm_num) 2 d3
      rw [m3, ← e] at r3
      have : q 2 = r 4 := Tri.last (a := y) (b := r 3) (c := r 2) (d := r 4) (by perm r2) (by perm r3)
        (rn _ _ (by decide)) a1 (by rw [← q0]; exact qn _ _ (by decide))
      exact h.wr hR 5 4 (e25.symm.trans this)
    · have x3 : T.Tri (r 3) (w 2) (w 3) := hR.wedge (by norm_num) 2 (rr 3 (by decide) d3)
      rw [← e] at x3
      have : q 2 = w 3 := Tri.last (a := y) (b := r 3) (c := r 2) (d := w 3) (by perm r2) (by perm x3)
        (h.wr hR 3 2).symm a1 (by rw [← q0]; exact qn _ _ (by decide))
      exact h.coin2 hR 3 5 rfl (this.symm.trans e25)

/-- A second high vertex on the ring has a neighbor outside the ring and the thirds. -/
theorem outer (hU : 6 ≤ T.deg U) (h0 : 6 ≤ T.deg (r 0)) :
    ∃ y, T.Tri (r 0) (w 0) y ∧ T.Tri (r 0) y (w 5) ∧ y ≠ U ∧ (∀ i, y ≠ r i) ∧ ∀ i, y ≠ w i := by
  have rn : ∀ i j : ZMod 6, i ≠ j → r i ≠ r j := fun i j h e => h (hR.cyc.inj e)
  have hUV : U ≠ r 0 := (hR.cyc.adj 0).1
  have hV6 : T.deg (r 0) = 6 := h.high_six hUV.symm h0 hU
  have h5 : ∀ v, v ≠ U → v ≠ r 0 → T.deg v ≤ 5 := fun v h1 h2 => h.highs hUV h1.symm h2.symm hU h0
  have rr : ∀ i, i ≠ 0 → T.deg (r i) ≠ 4 → T.deg (r i) = 5 := fun i hi h1 => by
    have := h5 (r i) (hR.cyc.adj i).1.symm (rn _ _ hi); have := h.four (r i); omega
  have u0 : T.Tri U (r 0) (r 1) := hR.cyc.face 0
  have u5 : T.Tri U (r 5) (r 0) := hR.cyc.face 5
  have r0 : T.Tri (r 0) (r 1) (w 0) := hR.rim 0
  have r1 : T.Tri (r 1) (r 2) (w 1) := hR.rim 1
  have r2 : T.Tri (r 2) (r 3) (w 2) := hR.rim 2
  have r3 : T.Tri (r 3) (r 4) (w 3) := hR.rim 3
  have r4 : T.Tri (r 4) (r 5) (w 4) := hR.rim 4
  have r5 : T.Tri (r 5) (r 0) (w 5) := hR.rim 5
  obtain ⟨c, hc, c0, c1⟩ := exists_cyc (a := r 5) (b := U) hV6 (by perm u5)
  have cn : ∀ i j : ZMod 6, i ≠ j → c i ≠ c j := fun i j h e => h (hc.inj e)
  have f0 : T.Tri (r 0) (c 0) (c 1) := hc.face 0
  have f1 : T.Tri (r 0) (c 1) (c 2) := hc.face 1
  have f2 : T.Tri (r 0) (c 2) (c 3) := hc.face 2
  have f3 : T.Tri (r 0) (c 3) (c 4) := hc.face 3
  have f4 : T.Tri (r 0) (c 4) (c 5) := hc.face 4
  have f5 : T.Tri (r 0) (c 5) (c 0) := hc.face 5
  have c2 : c 2 = r 1 := by
    rw [c1] at f1
    exact Tri.last (a := r 0) (b := U) (c := r 5) (d := r 1) (by perm u5) (by perm u0) (rn _ _ (by decide)) f1
      (by rw [← c0]; exact cn _ _ (by decide))
  have c3 : c 3 = w 0 := by
    rw [c2] at f2
    exact Tri.last (a := r 0) (b := r 1) (c := U) (d := w 0) (by perm u0) r0 (hR.wU 0).symm f2
      (by rw [← c1]; exact cn _ _ (by decide))
  have c5 : c 5 = w 5 := by
    rw [c0] at f5
    exact Tri.last (a := r 0) (b := r 5) (c := U) (d := w 5) (by perm u5) (by perm r5) (hR.wU 5).symm (by perm f5)
      (by rw [← c1]; exact cn _ _ (by decide))
  rw [c3] at f3
  rw [c5] at f4
  have yU : c 4 ≠ U := by rw [← c1]; exact cn _ _ (by decide)
  have yw0 : c 4 ≠ w 0 := by rw [← c3]; exact cn _ _ (by decide)
  have yw5 : c 4 ≠ w 5 := by rw [← c5]; exact cn _ _ (by decide)
  have ya : T.Adj (r 0) (c 4) := hc.adj 4
  have yr : ∀ i, c 4 ≠ r i := by
    intro i e
    rcases hR.cyc.chord h.flag (e ▸ ya) with h | h
    · have : i = 1 := by simpa using h
      rw [this, ← c2] at e; exact cn _ _ (by decide) e
    · have : i = 5 := by revert h; clear e; revert i; decide
      rw [this, ← c0] at e; exact cn _ _ (by decide) e
  have a1 := h.outer_aux hR hU h0 f3 f4 yU yr
  have a2 := h.outer_aux (r := fun i => r (-i)) (w := fun i => w (-i - 1)) hR.refl hU h0 (y := c 4)
    (by change T.Tri (r 0) (w 5) (c 4); perm f4) (by change T.Tri (r 0) (c 4) (w 0); perm f3) yU (fun i => yr _)
  refine ⟨c 4, f3, f4, yU, yr, fun i => ?_⟩
  fin_cases i
  exacts [yw0, a1.1, a1.2, a2.2, a2.1, yw5]

end six
end Twelve
end SphereTri
end KeplerHand
