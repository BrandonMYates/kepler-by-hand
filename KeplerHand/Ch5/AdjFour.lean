module

public import KeplerHand.Contracts.Ch5Steps
public import KeplerHand.Contracts.DiskCounts

/-! Chapter 5: "In particular two degree-four vertices cannot be adjacent." The two stars have the
outer four-cycle `P, C, Q, D`; it has no chord, and a vertex of degree four on its other side would
be a third exception. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n}

theorem Adj.symm' {a b : Fin n} (h : T.Adj a b) : T.Adj b a :=
  ⟨h.1.symm, h.2.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩⟩
theorem Adj.face {a b : Fin n} (h : T.Adj a b) : ∃ c, T.F a b c := by
  obtain ⟨hne, f, hf, ha, hb⟩ := h
  obtain ⟨c, h1, h2, rfl⟩ := T.face_eq_of_mem hf ha hb hne.symm
  exact ⟨c, hne.symm, h1, h2.symm, hf⟩
theorem Flag.F (h : T.Flag) {a b c : Fin n} (h1 : T.Adj a b) (h2 : T.Adj b c) (h3 : T.Adj a c) :
    T.F a b c := ⟨h1.1.symm, h3.1.symm, h2.1, h a b c h1 h2 h3⟩
/-- the third vertices at an edge are only two -/
theorem F.two {v a b c x : Fin n} (h : T.F v a b) (h' : T.F v a c) (hbc : c ≠ b) (hx : T.F v a x) :
    x = b ∨ x = c := by
  by_cases e : x = b
  · exact .inl e
  · exact .inr (h.uniq hx h' e hbc)

theorem noSep_flag (hN : NoSepTriangle) (hn : n = 12 ∨ n = 13 ∨ n = 14) (h : T.FewLow) :
    T.Flag := fun a b c h1 h2 h3 => hN n T hn h.1 h.2 a b c h1 h2 h3

/-- a third vertex of degree four is impossible -/
theorem FewLow.not_three (h : T.FewLow) {a b c : Fin n} (ha : T.deg a = 4) (hb : T.deg b = 4)
    (hc : T.deg c = 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have h1 : ({a, b, c} : Finset (Fin n)) ⊆ Finset.univ.filter fun v => T.deg v = 4 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [*]
  have h2 := Finset.card_le_card h1
  rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at h2
  have := h.2; omega

/-- four faces closing up around `p` are the whole star -/
theorem deg_le_four_of_link {p a b c d : Fin n} (h1 : T.F p a b) (h2 : T.F p b c) (h3 : T.F p c d)
    (h4 : T.F p d a) (hac : a ≠ c) (hbd : b ≠ d) : T.deg p ≤ 4 := by
  obtain ⟨s, h0, h1', hF, -, hi, -⟩ := link_cycle h1
  by_contra hcon
  have J : ∀ i < 5, ∀ j < 5, i ≠ j → s i ≠ s j := fun i hi' j hj hne e =>
    hne (hi (show i < T.deg p by omega) (show j < T.deg p by omega) e)
  have f1 := hF 1; have f2 := hF 2; have f3 := hF 3
  have e2 : s 2 = c := by
    rw [h1'] at f1
    exact h1.swap.uniq f1 h2 (h0 ▸ J 2 (by omega) 0 (by omega) (by omega)) hac.symm
  have e3 : s 3 = d := by
    rw [e2] at f2
    exact h2.swap.uniq f2 h3 (h1' ▸ J 3 (by omega) 1 (by omega) (by omega)) hbd.symm
  have e4 : s 4 = a := by
    rw [e3] at f3
    exact h3.swap.uniq f3 h4 (e2 ▸ J 4 (by omega) 2 (by omega) (by omega)) hac
  exact J 4 (by omega) 0 (by omega) (by omega) (e4.trans h0.symm)

end SphereTri
open SphereTri

theorem noAdjFour (n : ℕ) (hn : n = 12 ∨ n = 13) (hN : NoSepTriangle) (hC : FourCycleTwo n) :
    NoAdjFour n := by
  intro T hT u v du dv huv
  have hF : T.Flag := noSep_flag hN (by omega) hT
  obtain ⟨p, U1⟩ := huv.face
  obtain ⟨c, q, U2, U3, U4, nU, -⟩ := link4 du U1
  obtain ⟨d, q', V2, V3, V4, nV, -⟩ := link4 dv U1.flip
  nd nU
  nd nV
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6⟩ := nU
  obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5⟩, b6⟩ := nV
  obtain rfl : q' = q := U1.flip.uniq V4.swap U4.swap.flip (Ne.symm b5) (Ne.symm a5)
  have hpq : ¬ T.Adj p q' := fun h => by
    rcases U1.swap.two U2 (Ne.symm a2) (hF.F U2.adj h U3.swap.adj) with e | e
    exacts [a3 e.symm, a6 e.symm]
  have hud : ¬ T.Adj u d := fun h => by
    rcases U1.two U4.swap (Ne.symm a5) (hF.F huv V2.swap.adj h) with e | e
    exacts [b4 e.symm, b6 e]
  have hvc : ¬ T.Adj v c := fun h => by
    rcases U1.two U4.swap (Ne.symm a5) (hF.F huv h U2.swap.adj) with e | e
    exacts [a4 e.symm, a6 e]
  have hcd : c ≠ d := fun e => hud (e ▸ U2.swap.adj)
  have hcd' : ¬ T.Adj c d := fun h => by
    have P := hF.F U2.flip.swap.adj h V2.flip.swap.adj
    have := deg_le_four_of_link U1.rot.rot V2.flip P.swap U2.flip.swap b2 a2
    have h4 := hT.1 p
    exact hT.not_three du dv (by omega) U1.1.symm U1.2.symm U1.3
  obtain ⟨w, dw, w1, w2, w3, w4⟩ := hC T hT p c q' d a5 hcd U2.adj' U3.adj' V3.swap.adj' V2.swap.adj'
    hpq hcd'
  exact hT.not_three du dv dw U1.1.symm (fun e => hud (e ▸ w4)) (fun e => hvc (e ▸ w2))

end KeplerHand
