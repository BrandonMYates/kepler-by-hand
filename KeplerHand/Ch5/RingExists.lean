module

public import KeplerHand.Ch5.AdjFour
public import KeplerHand.Graph.NoSep
public import KeplerHand.Graph.Ring

/-! Chapter 5 (`Ring13.tex`), two vertices of degree four: from "Now suppose there are two
degree-four vertices" to the end of the proof of the lemma.
* `Wheel`: a high vertex `A` of degree six, its link `R = r` and the third vertices `t` outside.
* `Wheel.chord`: "The link has no chord."
* `Wheel.merge`: "each exterior vertex meets at most two successive members, or three successive
  members with the middle one exceptional", for the third vertices.
* `Wheel.no_two`: `k = 1, x = 2` is impossible.
* `ringExists`: there is a high vertex with `k = x = 1`, and its two rings. -/

@[expose] public section

namespace KeplerHand
open SphereTri
namespace Ch5
variable {T : SphereTri 13}

open Classical in
theorem deg_eq (v : Fin 13) : T.deg v = (Finset.univ.filter (T.Adj v)).card := by
  have h1 := SphereTri.card_E (T := T) (a := v)
  have h2 : (T.star v).card + (T.out v).card = 13 := by
    have := Finset.card_add_card_compl (T.star v); rwa [Fintype.card_fin] at this
  have h3 : (T.star v).card = (T.lk v).card + 1 :=
    Finset.card_insert_of_notMem (by simp [lk]; exact fun h => h.1 rfl)
  show _ = (T.lk v).card
  omega

/-- the standing hypotheses, after Appendix A -/
structure Std (T : SphereTri 13) : Prop where
  few : T.FewLow
  flag : T.Flag
  four : ∀ a b c d, a ≠ c → b ≠ d → T.Adj a b → T.Adj b c → T.Adj c d → T.Adj d a →
    ¬ T.Adj a c → ¬ T.Adj b d → ∃ v, T.deg v = 4 ∧ T.Adj v a ∧ T.Adj v b ∧ T.Adj v c ∧ T.Adj v d
  nadj : ∀ u v, T.deg u = 4 → T.deg v = 4 → ¬ T.Adj u v

/-- `A` of degree six with link `r`; `t i` is the third vertex outside on `r i, r (i+1)`. -/
structure Wheel (T : SphereTri 13) (A : Fin 13) (r t : Fin 6 → Fin 13) : Prop where
  inj : Function.Injective r
  wh : ∀ i, T.F A (r i) (r (i + 1))
  out : ∀ i, T.F (r i) (r (i + 1)) (t i)
  tA : ∀ i, t i ≠ A
  nb : ∀ v, T.Adj A v → ∃ i, v = r i

theorem F.nb {v a b : Fin 13} (h : T.F v a b) : T.Adj v a ∧ T.Adj v b ∧ T.Adj a b :=
  ⟨h.adj, h.swap.adj, h.adj'⟩

theorem exists_wheel {A B c : Fin 13} (hd : T.deg A = 6) (h : T.F A B c) :
    ∃ r t, Wheel T A r t ∧ r 0 = B ∧ r 1 = c := by
  obtain ⟨s, h0, h1, hF, he, hi, ha⟩ := link_cycle h
  rw [hd] at he hi ha
  have wh : ∀ i : Fin 6, T.F A (s i.val) (s (i + 1 : Fin 6).val) := by
    intro i
    have := hF i.val
    fin_cases i <;> first | exact this | (simpa [he] using this)
  have ho : ∀ i : Fin 6, ∃ t, t ≠ A ∧ T.F (s i.val) (s (i + 1 : Fin 6).val) t :=
    fun i => (wh i).rot.other
  choose t h1' h2' using ho
  refine ⟨fun i => s i.val, t, ⟨?_, wh, h2', h1', ?_⟩, h0, h1⟩
  · intro i j e
    exact Fin.ext (hi i.isLt j.isLt e)
  · intro v hv
    obtain ⟨c, hc⟩ := hv.face
    obtain ⟨k, hk, e⟩ := ha _ hc.4 (by simp)
    have hm : v ∈ ({A, s k, s (k + 1)} : Finset (Fin 13)) := by rw [← e]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact absurd h hc.1
    · exact ⟨⟨k, hk⟩, h⟩
    · by_cases h5 : k = 5
      · subst h5; exact ⟨0, by rw [h, he]; rfl⟩
      · exact ⟨⟨k + 1, by omega⟩, h⟩

namespace Wheel
variable {A : Fin 13} {r t : Fin 6 → Fin 13} (W : Wheel T A r t) (S : Std T)
include W

theorem ar (i) : T.Adj A (r i) := (W.wh i).adj
theorem rne (i) : r i ≠ A := (W.wh i).1
theorem wh' (i) : T.F A (r i) (r (i - 1)) := by
  have := (W.wh (i - 1)).swap; rwa [sub_add_cancel] at this

/-- the two faces at `A r i` -/
theorem two {i : Fin 6} {x : Fin 13} (h : T.F A (r i) x) : x = r (i + 1) ∨ x = r (i - 1) := by
  refine (W.wh i).two (W.wh' i) (fun e => ?_) h
  have := W.inj e
  revert this; clear * -; revert i; decide

include S
/-- The link has no chord. -/
theorem chord {i j : Fin 6} (h : T.Adj (r i) (r j)) : j = i + 1 ∨ j = i - 1 := by
  rcases W.two (S.flag.F (W.ar i) h (W.ar j)) with e | e
  · exact .inl (W.inj e)
  · exact .inr (W.inj e)

/-- the third vertices are not on the link -/
theorem tr (i j) : t i ≠ r j := by
  intro e
  have h := F.nb (W.out i)
  rw [e] at h
  have h1 := W.chord S h.2.1
  have h2 := W.chord S h.2.2
  clear * - h1 h2
  revert i j; decide

theorem tnA (i) : ¬ T.Adj A (t i) := fun h => by
  obtain ⟨j, hj⟩ := W.nb _ h; exact W.tr S i j hj

/-- A vertex outside meeting two nonconsecutive members of `R`: they are two steps apart, and the
member between them has degree four and is joined to the vertex. -/
theorem skip {e : Fin 13} (he : e ≠ A) (hA : ¬ T.Adj A e) {i j : Fin 6} (h1 : T.Adj e (r i))
    (h2 : T.Adj e (r j)) (hij : i ≠ j) (h3 : j ≠ i + 1) (h4 : j ≠ i - 1) :
    ∃ k, T.deg (r k) = 4 ∧ T.Adj (r k) e ∧ (i = k - 1 ∧ j = k + 1 ∨ i = k + 1 ∧ j = k - 1) := by
  obtain ⟨v, hv, v1, v2, v3, v4⟩ := S.four A (r i) e (r j) he.symm (fun e => hij (W.inj e))
    (W.ar i) h1.symm' h2 (W.ar j).symm' hA (fun h => by
      rcases W.chord S h with h | h
      · exact h3 h
      · exact h4 h)
  obtain ⟨k, rfl⟩ := W.nb v v1.symm'
  refine ⟨k, hv, v3, ?_⟩
  have a1 := W.chord S v2
  have a2 := W.chord S v4
  clear * - a1 a2 hij
  revert i j k; decide

/-- Third vertices coincide only at a merger. -/
theorem merge {i j : Fin 6} (h : t i = t j) :
    i = j ∨ (j = i + 1 ∧ T.deg (r j) = 4) ∨ (i = j + 1 ∧ T.deg (r i) = 4) := by
  have n1 := F.nb (W.out i).rot.rot
  have n2 := F.nb (W.out j).rot.rot
  rw [← h] at n2
  have sk := fun {a b : Fin 6} => W.skip S (W.tA i) (W.tnA S i) (i := a) (j := b)
  have nf : ∀ k, T.deg (r k) = 4 → T.deg (r (k + 1)) = 4 → False := fun k h1 h2 =>
    S.nadj _ _ h1 h2 (W.wh k).adj'
  have pr : (j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5) := by
    clear * -; revert i j; decide
  have aux : ∀ {a k : Fin 6}, (a = k - 1 ∧ a + 2 = k + 1 ∨ a = k + 1 ∧ a + 2 = k - 1) →
      k = a + 1 := by decide
  have d2 : ∀ a : Fin 6, T.Adj (t i) (r a) → T.Adj (t i) (r (a + 2)) → T.deg (r (a + 1)) = 4 := by
    intro a h1 h2
    obtain ⟨k, hk, -, h⟩ := sk h1 h2 (by clear * -; revert a; decide)
      (by clear * -; revert a; decide) (by clear * -; revert a; decide)
    rw [← aux h]; exact hk
  have d3 : ∀ a : Fin 6, T.Adj (t i) (r a) → T.Adj (t i) (r (a + 3)) → False := by
    intro a h1 h2
    obtain ⟨k, -, -, h⟩ := sk h1 h2 (by clear * -; revert a; decide)
      (by clear * -; revert a; decide) (by clear * -; revert a; decide)
    clear * - h; revert a k; decide
  rcases pr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · refine .inr (.inl ⟨rfl, d2 i n1.1 ?_⟩)
    have := n2.2.1; rwa [show i + 1 + 1 = i + 2 by clear * -; revert i; decide] at this
  · refine (d3 i n1.1 ?_).elim
    have := n2.2.1; rwa [show i + 2 + 1 = i + 3 by clear * -; revert i; decide] at this
  · exact (d3 i n1.1 n2.1).elim
  · refine (d3 (i + 4) n2.1 ?_).elim
    rw [show i + 4 + 3 = i + 1 by clear * -; revert i; decide]; exact n1.2.1
  · refine .inr (.inr ⟨by clear * -; revert i; decide, ?_⟩)
    have := d2 (i + 5) n2.1 (by
      rw [show i + 5 + 2 = i + 1 by clear * -; revert i; decide]; exact n1.2.1)
    rwa [show i + 5 + 1 = i by clear * -; revert i; decide] at this

omit S in
/-- the face outside on the other side of `r i` -/
theorem out' (i) : T.F (r i) (r (i - 1)) (t (i - 1)) := by
  have := (W.out (i - 1)).flip; rwa [sub_add_cancel] at this

omit S in
/-- the link of `r i`, up to the closing face -/
theorem mergeX {i : Fin 6} (hd : T.deg (r i) = 4) : t (i - 1) = t i := by
  obtain ⟨c, d, h2, h3, h4, hn, -⟩ := link4 hd (W.wh i).flip
  nd hn
  have e1 : c = t i := (W.wh i).flip.swap.uniq h2 (W.out i) (by grind) (W.tA i)
  have e2 : d = r (i - 1) := (W.wh i).flip.uniq h4.swap (W.wh' i).flip (by grind) (fun e => by
    have := W.inj e; clear * - this; revert i; decide)
  subst e2
  rw [← e1]
  exact ((W.wh' i).flip.swap.uniq h3.swap (W.out' i) (by grind) (W.tA _)).symm

omit S in
/-- A member of degree five has no intervening vertex, and its neighbors are known. -/
theorem fan5 {i : Fin 6} (hd : T.deg (r i) = 5) : T.F (r i) (t (i - 1)) (t i) ∧
    ∀ v, T.Adj (r i) v → v = A ∨ (∃ j, v = r j) ∨ v = t (i - 1) ∨ v = t i := by
  obtain ⟨c, d, e, h2, h3, h4, h5, hn, ha⟩ := link5 hd (W.wh i).flip
  nd hn
  have e1 : c = t i := (W.wh i).flip.swap.uniq h2 (W.out i) (by grind) (W.tA i)
  have e2 : e = r (i - 1) := (W.wh i).flip.uniq h5.swap (W.wh' i).flip (by grind) (fun e => by
    have := W.inj e; clear * - this; revert i; decide)
  subst e2
  have e3 : d = t (i - 1) := (W.wh' i).flip.swap.uniq h4.swap (W.out' i) (by grind) (W.tA _)
  subst e1 e3
  refine ⟨h3.swap, fun v hv => ?_⟩
  obtain ⟨w, hw⟩ := hv.face
  have hm : v ∈ ({r i, v, w} : Finset (Fin 13)) := by simp
  have := hw.1
  rcases ha _ hw.4 (by simp) with h | h | h | h | h <;> rw [h] at hm <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm <;> grind

omit S in
/-- A member of degree six has one intervening vertex `I`. -/
theorem fan6 {i : Fin 6} (hd : T.deg (r i) = 6) : ∃ I, T.F (r i) (t (i - 1)) I ∧
    T.F (r i) I (t i) ∧ I ≠ A ∧ I ≠ t (i - 1) ∧ I ≠ t i ∧ I ≠ r (i - 1) ∧ I ≠ r (i + 1) ∧
    ∀ v, T.Adj (r i) v → v = A ∨ (∃ j, v = r j) ∨ v = t (i - 1) ∨ v = t i ∨ v = I := by
  obtain ⟨c, d, e, g, h2, h3, h4, h5, h6, hn, ha⟩ := link6 hd (W.wh i).flip
  nd hn
  have e1 : c = t i := (W.wh i).flip.swap.uniq h2 (W.out i) (by grind) (W.tA i)
  have e2 : g = r (i - 1) := (W.wh i).flip.uniq h6.swap (W.wh' i).flip (by grind) (fun e => by
    have := W.inj e; clear * - this; revert i; decide)
  subst e2
  have e3 : e = t (i - 1) := (W.wh' i).flip.swap.uniq h5.swap (W.out' i) (by grind) (W.tA _)
  subst e1 e3
  refine ⟨d, h4.swap, h3.swap, by grind, by grind, by grind, by grind, by grind, fun v hv => ?_⟩
  obtain ⟨w, hw⟩ := hv.face
  have hm : v ∈ ({r i, v, w} : Finset (Fin 13)) := by simp
  have := hw.1
  rcases ha _ hw.4 (by simp) with h | h | h | h | h | h <;> rw [h] at hm <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm <;> grind

/-- The intervening vertex at `r 0` is new. -/
theorem newI {I : Fin 13} (h1 : T.F (r 0) (t 5) I) (h2 : T.F (r 0) I (t 0)) (hA : I ≠ A)
    (n5 : I ≠ t 5) (n0 : I ≠ t 0) (m5 : I ≠ r 5) (m1 : I ≠ r 1) :
    (∀ j, I ≠ r j) ∧ (¬ T.Adj A I) ∧ ∀ j, I ≠ t j := by
  have a0 : T.Adj (r 0) I := h2.adj
  have hr : ∀ j, I ≠ r j := by
    rintro j rfl
    rcases W.chord S a0 with h | h <;> subst h
    · exact m1 rfl
    · exact m5 rfl
  have hn : ¬ T.Adj A I := fun h => by obtain ⟨j, hj⟩ := W.nb _ h; exact hr j hj
  have sk := fun {a b : Fin 6} => W.skip S hA hn (i := a) (j := b)
  have key : ∀ j : Fin 6, T.Adj I (r j) → j = 0 ∨ (j = 2 ∧ T.deg (r 1) = 4) ∨
      (j = 4 ∧ T.deg (r 5) = 4) ∨ j = 1 ∨ j = 5 := by
    intro j hj
    by_cases c0 : j = 0
    · exact .inl c0
    by_cases c1 : j = 1
    · exact .inr (.inr (.inr (.inl c1)))
    by_cases c5 : j = 5
    · exact .inr (.inr (.inr (.inr c5)))
    obtain ⟨k, hk, -, h⟩ := sk a0.symm' hj (Ne.symm c0) (by clear * - c1; revert j; decide)
      (by clear * - c5; revert j; decide)
    have : (j = 2 ∧ k = 1) ∨ (j = 4 ∧ k = 5) := by clear * - h; revert j k; decide
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, hk⟩)
    · exact .inr (.inr (.inl ⟨rfl, hk⟩))
  refine ⟨hr, hn, fun j hj => ?_⟩
  have b1 := key j (by rw [hj]; exact (W.out j).rot.rot.adj)
  have b2 := key (j + 1) (by rw [hj]; exact (W.out j).rot.rot.swap.adj)
  have m1' : T.deg (r 1) = 4 → t 0 = t 1 := fun h => W.mergeX (i := 1) h
  have m5' : T.deg (r 5) = 4 → t 4 = t 5 := fun h => W.mergeX (i := 5) h
  fin_cases j
  · exact n0 hj
  · simp at b1 b2
    exact n0 (hj.trans (m1' b2).symm)
  · simp at b2
  · simp at b1
  · simp at b1
    exact n5 (hj.trans (m5' b1))
  · exact n5 hj

omit S in
/-- A member of degree four has only one neighbor outside. -/
theorem fan4 {i : Fin 6} (hd : T.deg (r i) = 4) :
    ∀ v, T.Adj (r i) v → v = A ∨ (∃ j, v = r j) ∨ v = t i := by
  obtain ⟨c, d, h2, h3, h4, hn, ha⟩ := link4 hd (W.wh i).flip
  nd hn
  have e1 : c = t i := (W.wh i).flip.swap.uniq h2 (W.out i) (by grind) (W.tA i)
  have e2 : d = r (i - 1) := (W.wh i).flip.uniq h4.swap (W.wh' i).flip (by grind) (fun e => by
    have := W.inj e; clear * - this; revert i; decide)
  subst e1 e2
  intro v hv
  obtain ⟨w, hw⟩ := hv.face
  have hm : v ∈ ({r i, v, w} : Finset (Fin 13)) := by simp
  have := hw.1
  rcases ha _ hw.4 (by simp) with h | h | h | h <;> rw [h] at hm <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm <;> grind

end Wheel

/-! ### One high neighbor and both exceptions on the link -/

open Classical in
/-- `k = 1, x = 2` is impossible: the ring is a pentagon around one vertex, and both mergers have
degree six, besides `A` and `B`. -/
theorem Wheel.no_two {A : Fin 13} {r t : Fin 6 → Fin 13} (W : Wheel T A r t) (S : Std T)
    (hH : T.excess = 3) (dA : T.deg A = 6) (dB : T.deg (r 0) = 6) {a b : Fin 6} (hab : a ≠ b)
    (da : T.deg (r a) = 4) (db : T.deg (r b) = 4)
    (d5 : ∀ j, j ≠ 0 → j ≠ a → j ≠ b → T.deg (r j) = 5) : False := by
  have a0 : a ≠ 0 := by rintro rfl; omega
  have b0 : b ≠ 0 := by rintro rfl; omega
  have nab : ∀ i j : Fin 6, T.deg (r i) = 4 → T.deg (r j) = 4 → j ≠ i + 1 := by
    rintro i j h1 h2 rfl; exact S.nadj _ _ h1 h2 (W.wh i).adj'
  have hab1 := nab a b da db
  have hba1 := nab b a db da
  obtain ⟨I, I1, I2, IA, I3, I4, I5, I6, IN⟩ := W.fan6 dB
  rw [show (0 : Fin 6) - 1 = 5 from rfl] at I1 I3 I5 IN
  obtain ⟨Ir, IA', It⟩ := W.newI S I1 I2 IA I3 I4 I5 I6
  have only4 : ∀ v, T.deg v = 4 → v = r a ∨ v = r b := by
    intro v hv
    by_contra hcon
    push Not at hcon
    exact S.few.not_three hv da db hcon.1 hcon.2 (fun e => hab (W.inj e))
  -- the ring and the vertex inside it
  let O := T.out A
  have hO : O.card = 6 := by
    show (T.out A).card = 6
    have := SphereTri.card_E (T := T) (a := A); omega
  have memO : ∀ v, v ∈ O ↔ v ≠ A ∧ ∀ j, v ≠ r j := by
    intro v
    simp only [O, SphereTri.out, Finset.mem_compl, mem_N, not_or]
    refine and_congr_right fun _ => ⟨fun h j e => h (e ▸ W.ar j), fun h h' => ?_⟩
    obtain ⟨j, hj⟩ := W.nb _ h'; exact h j hj
  let R := insert I (((Finset.univ.erase (a - 1)).erase (b - 1)).image t)
  have hR : R.card ≤ 5 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := (Finset.univ.erase (a - 1)).erase (b - 1)) (f := t)
    have h2 : ((Finset.univ.erase (a - 1)).erase (b - 1)).card = 4 := by
      clear * - hab; revert a b; decide
    omega
  have tR : ∀ j, t j ∈ R := by
    intro j
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ?_)
    by_cases h1 : j = a - 1
    · refine ⟨a, ?_, by rw [h1, W.mergeX da]⟩
      clear * - hab hab1 hba1; revert a b; decide
    by_cases h2 : j = b - 1
    · refine ⟨b, ?_, by rw [h2, W.mergeX db]⟩
      clear * - hab hab1 hba1; revert a b; decide
    exact ⟨j, by simp [h1, h2], rfl⟩
  obtain ⟨z, hz, hzR⟩ : ∃ z ∈ O, z ∉ R := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (show O ⊆ R from hcon)
    omega
  have zt : ∀ j, z ≠ t j := fun j e => hzR (e ▸ tR j)
  have zI : z ≠ I := fun e => hzR (e ▸ Finset.mem_insert_self _ _)
  obtain ⟨zA, zr⟩ := (memO z).1 hz
  have znA : ¬ T.Adj z A := fun h => by
    obtain ⟨j, hj⟩ := W.nb _ h.symm'; exact zr j hj
  have znr : ∀ j, ¬ T.Adj z (r j) := by
    intro j h
    have h := h.symm'
    by_cases j0 : j = 0
    · subst j0
      rcases IN z h with h | ⟨i, h⟩ | h | h | h
      exacts [zA h, zr _ h, zt _ h, zt _ h, zI h]
    by_cases ja : T.deg (r j) = 4
    · rcases W.fan4 ja z h with h | ⟨i, h⟩ | h
      exacts [zA h, zr _ h, zt _ h]
    · have := d5 j j0 (fun e => ja (e ▸ da)) (fun e => ja (e ▸ db))
      rcases (W.fan5 this).2 z h with h | ⟨i, h⟩ | h | h
      exacts [zA h, zr _ h, zt _ h, zt _ h]
  have dz : 5 ≤ T.deg z := by
    have h4 := S.few.1 z
    by_contra hcon
    rcases only4 z (by omega) with h | h
    exacts [zr _ h, zr _ h]
  have zall : ∀ v ∈ O, v ≠ z → T.Adj z v := by
    have h1 : Finset.univ.filter (T.Adj z) ⊆ O.erase z := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      refine Finset.mem_erase.2 ⟨hv.1.symm, (memO v).2 ⟨?_, ?_⟩⟩
      · rintro rfl; exact znA hv
      · rintro j rfl; exact znr j hv
    have h2 : (O.erase z).card = 5 := by rw [Finset.card_erase_of_mem hz, hO]
    have h3 := Finset.eq_of_subset_of_card_le h1 (by rw [h2, ← deg_eq]; exact dz)
    intro v hv hvz
    have : v ∈ Finset.univ.filter (T.Adj z) := by rw [h3]; exact Finset.mem_erase.2 ⟨hvz, hv⟩
    exact (Finset.mem_filter.1 this).2
  have tO : ∀ j, t j ∈ O := fun j => (memO _).2 ⟨W.tA j, fun i => W.tr S j i⟩
  -- a merger has degree at least six
  have merger : ∀ c d : Fin 6, c ≠ 0 → T.deg (r c) = 4 → T.deg (r d) = 4 →
      (∀ j, j ≠ 0 → j ≠ c → j ≠ d → T.deg (r j) = 5) → 6 ≤ T.deg (t c) := by
    intro c d c0 dc dd' h5
    have n1 := nab c d dc dd'
    have n2 := nab d c dd' dc
    have mc := W.mergeX dc
    have N1 := F.nb (W.out c).rot.rot
    have N2 := F.nb (W.out' c).rot.rot
    rw [mc] at N2
    have Hp : ∃ p, T.Adj (t c) p ∧ (p = I ∧ c = 5 ∨ p = t (c + 1) ∧ c ≠ 5) := by
      by_cases e : c = 5
      · subst e; exact ⟨I, I1.adj', .inl ⟨rfl, rfl⟩⟩
      · have := (W.fan5 (h5 (c + 1) (by clear * - e; revert c; decide)
          (by clear * -; revert c; decide) (Ne.symm n1))).1.adj'
        rw [add_sub_cancel_right] at this
        exact ⟨_, this, .inr ⟨rfl, e⟩⟩
    have Hq : ∃ q, T.Adj (t c) q ∧ (q = I ∧ c = 1 ∨ q = t (c - 2) ∧ c ≠ 1) := by
      by_cases e : c = 1
      · subst e
        have := I2.swap.adj'
        rw [show t 0 = t 1 from mc] at this
        exact ⟨I, this, .inl ⟨rfl, rfl⟩⟩
      · have := (W.fan5 (h5 (c - 1) (by clear * - e; revert c; decide)
          (by clear * -; revert c; decide)
          (fun e => n2 (by rw [← e, sub_add_cancel])))).1.swap.adj'
        rw [mc, show c - 1 - 1 = c - 2 by clear * -; revert c; decide] at this
        exact ⟨_, this, .inr ⟨rfl, e⟩⟩
    obtain ⟨p, hp, hp'⟩ := Hp
    obtain ⟨q, hq, hq'⟩ := Hq
    have hpq : p ≠ q := by
      rintro rfl
      rcases hp' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hq' with ⟨e3, e4⟩ | ⟨e3, e4⟩
      · rw [e2] at e4; exact absurd e4 (by decide)
      · exact It _ (e1.symm.trans e3)
      · exact It _ (e3.symm.trans e1)
      · rcases W.merge S (e1.symm.trans e3) with h | ⟨h, -⟩ | ⟨h, -⟩ <;> clear * - h <;>
          revert c <;> decide
    have po : ∀ j, p ≠ r j := by
      rintro j; rcases hp' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [Ir j, W.tr S _ j]
    have qo : ∀ j, q ≠ r j := by
      rintro j; rcases hq' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [Ir j, W.tr S _ j]
    have zp : z ≠ p := by rcases hp' with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [zI, zt _]
    have zq : z ≠ q := by rcases hq' with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [zI, zt _]
    have hz' := (zall _ (tO c) (Ne.symm (zt c))).symm'
    have hsub : ({r c, r (c + 1), r (c - 1), z, p, q} : Finset (Fin 13)) ⊆
        Finset.univ.filter (T.Adj (t c)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [N1.1, N1.2.1, N2.2.1, hz', hp, hq]
    have c1 : r c ≠ r (c + 1) := fun e => by
      have := W.inj e; clear * - this; revert c; decide
    have c2 : r c ≠ r (c - 1) := fun e => by
      have := W.inj e; clear * - this; revert c; decide
    have c3 : r (c + 1) ≠ r (c - 1) := fun e => by
      have := W.inj e; clear * - this; revert c; decide
    have hc : ({r c, r (c + 1), r (c - 1), z, p, q} : Finset (Fin 13)).card = 6 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hpq]
      all_goals
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        grind
    rw [deg_eq, ← hc]
    exact Finset.card_le_card hsub
  have ma := merger a b a0 da db d5
  have mb := merger b a b0 db da (fun j h1 h2 h3 => d5 j h1 h3 h2)
  have mab : t a ≠ t b := by
    intro e
    rcases W.merge S e with h | ⟨h, -⟩ | ⟨h, -⟩
    exacts [hab h, hab1 h, hba1 h]
  have hc : ({A, r 0, t a, t b} : Finset (Fin 13)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair mab]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(W.tr S _ _).symm, (W.tr S _ _).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(W.rne 0).symm, (W.tA _).symm, (W.tA _).symm⟩
  have h1 : ∑ v ∈ ({A, r 0, t a, t b} : Finset (Fin 13)), (T.deg v - 5) ≤ T.excess :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 := Finset.card_nsmul_le_sum ({A, r 0, t a, t b} : Finset (Fin 13)) (fun v => T.deg v - 5) 1
    (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> omega)
  rw [hc, smul_eq_mul] at h2
  omega

/-! ### One high neighbor and one exception: the two rings -/

/-- the outside ring, numbered as in "Positions in the ring" -/
def sOf (I : Fin 13) (t : Fin 6 → Fin 13) (x j : Fin 6) : Fin 13 :=
  if j = 0 then I else t (if j < x then j - 1 else j)

theorem Wheel.isRing {A : Fin 13} {r t : Fin 6 → Fin 13} (W : Wheel T A r t) (S : Std T)
    (dA : T.deg A = 6) (dB : T.deg (r 0) = 6) {x : Fin 6} (hx : x = 1 ∨ x = 2 ∨ x = 3)
    (dx : T.deg (r x) = 4) (d5 : ∀ j, j ≠ 0 → j ≠ x → T.deg (r j) = 5) {Y : Fin 13}
    (dY : T.deg Y = 4) (hY : ∀ i, Y ≠ r i) (only : ∀ v, T.deg v = 4 → v = r x ∨ v = Y) :
    ∃ s, IsRing T x A r s := by
  obtain ⟨I, I1, I2, IA, I3, I4, I5, I6, IN⟩ := W.fan6 dB
  rw [show (0 : Fin 6) - 1 = 5 from rfl] at I1 I3 I5 IN
  obtain ⟨Ir, IA', It⟩ := W.newI S I1 I2 IA I3 I4 I5 I6
  have mx := W.mergeX dx
  have eqt : ∀ i, sOf I t x (i + if i < x then 1 else 0) = t i := by
    intro i
    rcases hx with rfl | rfl | rfl <;> fin_cases i <;> first | rfl | exact mx.symm
  have sr : ∀ i j, r i ≠ sOf I t x j := by
    intro i j; unfold sOf; split_ifs
    exacts [(Ir i).symm, (W.tr S _ i).symm, (W.tr S _ i).symm]
  have sA : ∀ j, sOf I t x j ≠ A := by
    intro j; unfold sOf; split_ifs
    exacts [IA, W.tA _, W.tA _]
  have sinj : Function.Injective (sOf I t x) := by
    intro i j h
    unfold sOf at h
    by_cases i0 : i = 0 <;> by_cases j0 : j = 0
    · rw [i0, j0]
    · rw [ite_eq_left i0, ite_eq_right j0] at h; exact absurd h (It _)
    · rw [ite_eq_right i0, ite_eq_left j0] at h; exact absurd h.symm (It _)
    · rw [ite_eq_right i0, ite_eq_right j0] at h
      have key : ∀ k, T.deg (r k) = 4 → k = x := by
        intro k hk
        rcases only _ hk with e | e
        · exact W.inj e
        · exact absurd e.symm (hY k)
      rcases W.merge S h with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · clear * - h i0 j0 hx; revert i j x; decide
      · have := key _ h'; clear * - h this i0 j0 hx; rcases hx with rfl | rfl | rfl <;> revert i j <;> decide
      · have := key _ h'; clear * - h this i0 j0 hx; rcases hx with rfl | rfl | rfl <;> revert i j <;> decide
  refine ⟨sOf I t x, W.inj, sinj, W.rne, sA, sr, W.wh, fun i => by rw [eqt]; exact W.out i, ?_, ?_,
    fun i h0 h1 => by rw [eqt, eqt]; exact (W.fan5 (d5 i h0 h1)).1, dA, dB, dx, d5, ?_⟩
  · have : sOf I t x 5 = t 5 := by rcases hx with rfl | rfl | rfl <;> rfl
    rw [this]; exact I1
  · have := eqt 0
    rw [ite_eq_left (by rcases hx with rfl | rfl | rfl <;> decide), zero_add] at this
    rw [this]; exact I2
  · -- the other exception
    have hO : (T.out A).card = 6 := by have := SphereTri.card_E (T := T) (a := A); omega
    have memO : ∀ v, (v ≠ A ∧ ∀ j, v ≠ r j) → v ∈ T.out A := by
      intro v h
      simp only [SphereTri.out, Finset.mem_compl, mem_N, not_or]
      refine ⟨h.1, fun h' => ?_⟩
      obtain ⟨j, hj⟩ := W.nb _ h'; exact h.2 j hj
    have him : Finset.univ.image (sOf I t x) = T.out A := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
        exact memO _ ⟨sA j, fun i => (sr i j).symm⟩
      · rw [hO, Finset.card_image_of_injective _ sinj]; simp
    have : Y ∈ Finset.univ.image (sOf I t x) := by
      rw [him]; exact memO _ ⟨by rintro rfl; omega, hY⟩
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 this
    refine ⟨y, by rw [hy]; exact dY, fun i hi => ?_⟩
    have h4 := S.few.1 (sOf I t x i)
    by_contra hcon
    rcases only _ (show T.deg (sOf I t x i) = 4 by omega) with e | e
    · exact sr x i e.symm
    · exact hi (sinj (e.trans hy.symm))

/-- `X` lies on a shorter arc from `B` in one of the two directions. -/
theorem exists_wheel_near (S : Std T) {A B X : Fin 13} (dA : T.deg A = 6) (hB : T.Adj A B)
    (hX : T.Adj A X) (hBX : X ≠ B) : ∃ r t x, Wheel T A r t ∧ r 0 = B ∧ r x = X ∧
      (x = 1 ∨ x = 2 ∨ x = 3) := by
  obtain ⟨c, hc⟩ := hB.face
  obtain ⟨r, t, W, r0, -⟩ := exists_wheel dA hc
  obtain ⟨a, rfl⟩ := W.nb X hX
  have ha : a ≠ 0 := by rintro rfl; exact hBX r0
  by_cases h3 : a = 1 ∨ a = 2 ∨ a = 3
  · exact ⟨r, t, a, W, r0, rfl, h3⟩
  have h45 : a = 4 ∨ a = 5 := by clear * - ha h3; revert a; decide
  have hw := W.wh' 0
  rw [show (0 : Fin 6) - 1 = 5 from rfl, r0] at hw
  obtain ⟨r', t', W', r0', r1'⟩ := exists_wheel dA hw
  rcases h45 with rfl | rfl
  · have h1 := (W'.wh 1).adj'
    rw [r1'] at h1
    obtain ⟨j, hj⟩ := W.nb _ (W'.ar (1 + 1))
    rw [hj] at h1
    rcases W.chord S h1 with h | h
    · exfalso
      rw [h, show (5 : Fin 6) + 1 = 0 from rfl, r0, ← r0'] at hj
      exact absurd (W'.inj hj) (by decide)
    · refine ⟨r', t', 2, W', r0', ?_, by simp⟩
      rw [h] at hj; exact hj
  · exact ⟨r', t', 1, W', r0', r1', by simp⟩

open Classical in
/-- The second item of the printed lemma, except for the last sentence on the ears: together with
`IsRing` this is "two vertices `X, Y` of degree four" with the two rings. From Appendix A. -/
theorem ringExists (hN : NoSepTriangle) (hC : FourCycleTwo 13) (hR : RingCount 13) :
    RingExists := by
  intro T hH hI h3
  have h4 : ∀ v, 4 ≤ T.deg v := fun v => by have := T.three_le_deg v; have := h3 v; omega
  -- exactly two exceptions
  have low : (Finset.univ.filter fun v => T.deg v = 4).card = 2 := by
    have h1 := T.excess_add
    rw [Finset.card_filter]
    have : ∀ v, (5 - T.deg v) = if T.deg v = 4 then 1 else 0 := by
      intro v; have := h4 v; split_ifs <;> omega
    simp only [this] at h1
    omega
  have few : T.FewLow := ⟨h4, low.le⟩
  have S : Std T := ⟨few, noSep_flag hN (by simp) few, hC T few,
    noAdjFour 13 (by simp) hN hC T few⟩
  obtain ⟨X, Y, hXY, hlow⟩ := Finset.card_eq_two.1 low
  have only : ∀ v, T.deg v = 4 → v = X ∨ v = Y := by
    intro v hv
    have : v ∈ Finset.univ.filter fun v => T.deg v = 4 := by simp [hv]
    rw [hlow] at this; simpa using this
  have dX : T.deg X = 4 := by
    have : X ∈ Finset.univ.filter fun v => T.deg v = 4 := by rw [hlow]; simp
    simpa using this
  have dY : T.deg Y = 4 := by
    have : Y ∈ Finset.univ.filter fun v => T.deg v = 4 := by rw [hlow]; simp
    simpa using this
  -- some high vertices are joined
  obtain ⟨A, B, hA, hB, hAB⟩ : ∃ A B, 6 ≤ T.deg A ∧ 6 ≤ T.deg B ∧ T.Adj A B := by
    by_contra hcon
    push Not at hcon
    have h1 := hI (Finset.univ.filter fun v => 6 ≤ T.deg v) (fun a ha b hb =>
      hcon a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
    have h2 : ∑ v ∈ Finset.univ.filter (fun v => 6 ≤ T.deg v), (T.deg v - 5) = T.excess := by
      unfold excess
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> omega
    omega
  have xle : ∀ A, (Finset.univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card ≤ 2 := fun A => by
    rw [← low]; exact Finset.card_le_card fun v hv => by simp at hv ⊢; exact hv.2
  have ge1 : ∀ A B, T.Adj A B → 6 ≤ T.deg B →
      1 ≤ ∑ v ∈ Finset.univ.filter (T.Adj A), (T.deg v - 5) := fun A B h hB => by
    have := Finset.single_le_sum (f := fun v => T.deg v - 5) (fun _ _ => Nat.zero_le _)
      (show B ∈ Finset.univ.filter (T.Adj A) by simp [h])
    omega
  have six' : ∀ A B, 6 ≤ T.deg A → 6 ≤ T.deg B → T.Adj A B → T.deg A = 6 := by
    intro A B hA hB h
    have h1 := hR T few A hA
    have h2 := xle A
    have h3 := ge1 A B h hB
    omega
  have dA := six' A B hA hB hAB
  have dB := six' B A hB hA hAB.symm'
  have six : ∀ v, 6 ≤ T.deg v → T.deg v = 6 := by
    intro v hv
    by_contra hcon
    have n1 : v ≠ A := fun e => hcon (e ▸ dA)
    have n2 : v ≠ B := fun e => hcon (e ▸ dB)
    have h1 : ∑ v ∈ ({v, A, B} : Finset (Fin 13)), (T.deg v - 5) ≤ T.excess :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_pair hAB.1] at h1
    omega
  -- `k` and `x` as numbers of neighbors
  let hi := fun A => Finset.univ.filter fun v => T.Adj A v ∧ T.deg v = 6
  have khi : ∀ A, ∑ v ∈ Finset.univ.filter (T.Adj A), (T.deg v - 5) = (hi A).card := by
    intro A
    simp only [hi]
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := six v
    by_cases h : T.Adj A v <;> by_cases h' : T.deg v = 6 <;> simp [h, h'] <;> omega
  have nhi : (Finset.univ.filter fun v => T.deg v = 6).card = 3 := by
    rw [← hH, excess, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := six v
    split_ifs <;> omega
  have kx : ∀ A, T.deg A = 6 → (hi A).card ≤
      (Finset.univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card := by
    intro A hA
    have := hR T few A hA.ge
    rw [khi, hA] at this
    omega
  -- a high vertex with one high neighbor sees one exception, and gives the rings
  have main : ∀ A, T.deg A = 6 → (hi A).card = 1 → ∃ x A r s, (x = 1 ∨ x = 2 ∨ x = 3) ∧
      IsRing T x A r s := by
    intro A dA h1
    obtain ⟨B, hB⟩ := Finset.card_eq_one.1 h1
    have hB' : ∀ v, T.Adj A v → T.deg v = 6 → v = B := by
      intro v h h'
      have : v ∈ hi A := by simp [hi, h, h']
      rw [hB] at this; simpa using this
    obtain ⟨hAB, dB⟩ : T.Adj A B ∧ T.deg B = 6 := by
      have : B ∈ hi A := by rw [hB]; simp
      simpa [hi] using this
    have five : ∀ v, T.Adj A v → v ≠ B → T.deg v ≠ 4 → T.deg v = 5 := by
      intro v h h1 h2
      have := h4 v
      have := six v
      by_contra hcon
      exact h1 (hB' v h (by omega))
    have key : ∀ X Y, X ≠ Y → T.deg X = 4 → T.deg Y = 4 → (∀ v, T.deg v = 4 → v = X ∨ v = Y) →
        T.Adj A X → ∃ x A r s, (x = 1 ∨ x = 2 ∨ x = 3) ∧ IsRing T x A r s := by
      intro X Y hXY dX dY only hX
      obtain ⟨r, t, x, W, r0, rx, hx⟩ := exists_wheel_near S dA hAB hX (by rintro rfl; omega)
      have x0 : x ≠ 0 := by rcases hx with rfl | rfl | rfl <;> decide
      by_cases hY : T.Adj A Y
      · exfalso
        obtain ⟨y, rfl⟩ := W.nb Y hY
        subst rx r0
        refine W.no_two S hH dA dB (a := x) (b := y) (fun e => hXY (by rw [e])) dX dY
          fun j j0 jx jy => five _ (W.ar j) (fun e => j0 (W.inj e)) fun h => ?_
        rcases only _ h with e | e
        exacts [jx (W.inj e), jy (W.inj e)]
      · subst rx r0
        have hY' : ∀ i, Y ≠ r i := fun i e => hY (e ▸ W.ar i)
        obtain ⟨s, hs⟩ := W.isRing S dA dB hx dX (fun j j0 jx =>
          five _ (W.ar j) (fun e => j0 (W.inj e)) fun h => by
            rcases only _ h with e | e
            exacts [jx (W.inj e), hY' j e.symm]) dY hY' only
        exact ⟨x, A, r, s, hx, hs⟩
    have := kx A dA
    rw [h1] at this
    obtain ⟨X', hX'⟩ := Finset.card_pos.1 (show 0 < _ from this)
    obtain ⟨hX', dX'⟩ : T.Adj A X' ∧ T.deg X' = 4 := by simpa using hX'
    rcases only X' dX' with rfl | rfl
    · exact key _ _ hXY dX dY only hX'
    · exact key _ _ hXY.symm dY dX (fun v h => (only v h).symm) hX'
  have mem1 : ∀ {A B}, T.Adj A B → T.deg B = 6 → B ∈ hi A := by
    intro A B h h'; simp [hi, h, h']
  have both : ∀ A, T.deg A = 6 → 2 ≤ (hi A).card → T.Adj A X ∧ T.Adj A Y := by
    intro A dA h2
    have h1 := kx A dA
    have hs : (Finset.univ.filter fun v => T.Adj A v ∧ T.deg v = 4) ⊆ {X, Y} := by
      intro v hv; simpa using only v (by simp at hv; exact hv.2)
    have := Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_pair hXY]; omega)
    constructor
    · have h : X ∈ ({X, Y} : Finset (Fin 13)) := by simp
      rw [← this] at h; exact (Finset.mem_filter.1 h).2.1
    · have h : Y ∈ ({X, Y} : Finset (Fin 13)) := by simp
      rw [← this] at h; exact (Finset.mem_filter.1 h).2.1
  by_cases kA : (hi A).card = 1
  · exact main A dA kA
  by_cases kB : (hi B).card = 1
  · exact main B dB kB
  exfalso
  have pA := Finset.card_pos.2 ⟨B, mem1 hAB dB⟩
  have pB := Finset.card_pos.2 ⟨A, mem1 hAB.symm' dA⟩
  obtain ⟨aX, aY⟩ := both A dA (by omega)
  obtain ⟨bX, bY⟩ := both B dB (by omega)
  -- the third high vertex is joined to `A` and to `B`
  obtain ⟨C, hC, hCB⟩ := Finset.exists_mem_ne (show 1 < (hi A).card by omega) B
  obtain ⟨D, hD, hDA⟩ := Finset.exists_mem_ne (show 1 < (hi B).card by omega) A
  simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and] at hC hD
  have hCD : C = D := by
    by_contra hne
    have : ({A, B, C, D} : Finset (Fin 13)) ⊆ Finset.univ.filter fun v => T.deg v = 6 := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [dA, dB, hC.2, hD.2]
    have h1 := Finset.card_le_card this
    rw [nhi, Finset.card_insert_of_notMem (by simp [hAB.1, hC.1.1, hDA.symm]),
      Finset.card_insert_of_notMem (by simp [hCB.symm, hD.1.1]), Finset.card_pair hne] at h1
    omega
  subst hCD
  have F1 := S.flag.F hAB bX aX
  have F2 := S.flag.F hAB bY aY
  have F3 := S.flag.F hAB hD.1 hC.1
  rcases F1.two F2 hXY.symm F3 with e | e
  · rw [e] at hC; omega
  · rw [e] at hC; omega

end Ch5
end KeplerHand
