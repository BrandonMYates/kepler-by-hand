module

public import KeplerHand.Ch4A.Immediate
public import KeplerHand.Ch4A.OneDefect
public import KeplerHand.Ch4A.Printed
public import KeplerHand.Ch2Sum.Printed

/-! Section 4 of the paper, the printed numbers and statements up to "How to choose the supported
set" that the main proof does not contain in this form. The flips, (F1) and the rings are in
`PrintedFlips.lean`, the failed marking in `PrintedMarking.lean`, and the opening theorem in
`PrintedMain.lean`. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace KeplerHand
namespace Ch4A
open Ch2 Ch2.Lab

private theorem Aa : AstarBounds := astarBounds
private theorem Pp : PiBounds := piBounds

/-! ### The notation at thirteen points -/

/-- `B₁₃ = 22(3A - π) - 4π`. -/
theorem B13_eq : B 13 = 22 * (3 * Astar - Real.pi) - 4 * Real.pi := by unfold B; norm_num
/-- `Y_d = dA - 2π`. -/
theorem Y_eq (d : ℕ) : Y d = d * Astar - 2 * Real.pi := rfl
/-- `H = 1 + ∑ [5 - d_v]₊`. -/
theorem excess_eq (T : SphereTri 13) : T.excess = 1 + ∑ v, (5 - T.deg v) := by
  have := T.excess_add; omega

/-! ### First lemma: `H ≤ 5` -/

/-- The labels: all high vertices `H`, the rest `L`. -/
noncomputable def highLab (T : SphereTri 13) (v : Fin 13) : Ch2.Lab := if 6 ≤ T.deg v then H else L
theorem highLab_H {T : SphereTri 13} {v : Fin 13} : highLab T v = H ↔ 6 ≤ T.deg v := by
  unfold highLab; split_ifs <;> simp_all
theorem highLab_F {T : SphereTri 13} (v : Fin 13) : highLab T v ≠ F := by
  unfold highLab; split_ifs <;> simp
theorem highLab_good (T : SphereTri 13) : GoodLab T (highLab T) :=
  good_of T _ fun i _ _ h => absurd h (highLab_F i)

/-- "The coefficient of `u_i` is at most `3.66` at a low vertex." (Low: label `L`.) -/
theorem coef_low {T : SphereTri 13} {v : Fin 13} (hv : T.deg v < 6) :
    Mstar T (highLab T) v < 3.66 := by
  have hv' : highLab T v = L := by unfold highLab; rw [ite_eq_right (by omega)]
  have := price_low_le' (highLab_good T) highLab_F hv'
  unfold Mstar
  rw [hv']
  have h7 : (T.deg v : ℝ) ≤ 5 := by exact_mod_cast (by omega : T.deg v ≤ 5)
  unfold sl Y
  have := mul_nonneg (sub_nonneg.2 h7) (by linarith [Aa.2] : (0:ℝ) ≤ 0.7195 - 0.46 * Astar)
  linarith [Aa.1, Pp.2]

/-- "... and at most `.08π + (.38 - .04A)(H + 5)` at a high vertex." -/
theorem coef_high {T : SphereTri 13} {v : Fin 13} (hv : 6 ≤ T.deg v) :
    Mstar T (highLab T) v ≤ 0.08 * Real.pi + (0.38 - 0.04 * Astar) * (T.excess + 5) := by
  have hS : (highLab T · = H) = (6 ≤ T.deg ·) := by funext v; simp [highLab_H]
  rw [mstar_high (highLab_good T) (highLab_H.2 hv), hS]
  have h1 := high_nbrs T v
  have h2 : nbrs T (6 ≤ T.deg ·) v + T.deg v ≤ T.excess + 5 := by omega
  have h2' : (nbrs T (6 ≤ T.deg ·) v : ℝ) + T.deg v ≤ T.excess + 5 := by exact_mod_cast h2
  have h3 : (0:ℝ) ≤ pairs T (6 ≤ T.deg ·) v := Nat.cast_nonneg _
  have h4 : (0:ℝ) ≤ nbrs T (6 ≤ T.deg ·) v := Nat.cast_nonneg _
  generalize (nbrs T (6 ≤ T.deg ·) v : ℝ) = k at *
  generalize (pairs T (6 ≤ T.deg ·) v : ℝ) = q at *
  generalize (T.deg v : ℝ) = d at *
  generalize (T.excess : ℝ) = E at *
  have h7 := mul_nonneg (by linarith : (0:ℝ) ≤ E + 5 - d)
    (by linarith [Aa.2] : (0:ℝ) ≤ 0.05 - 0.04 * Astar)
  linarith

/-- `.08π + (.38 - .04A)(H + 5) < .252 + .331(H + 5)`. -/
theorem coef_high_num (H : ℕ) : 0.08 * Real.pi + (0.38 - 0.04 * Astar) * ((H : ℝ) + 5) <
    0.252 + 0.331 * ((H : ℝ) + 5) := by
  have : (0:ℝ) ≤ H := Nat.cast_nonneg _
  have := mul_nonneg (by linarith : (0:ℝ) ≤ (H : ℝ) + 5)
    (by linarith [Aa.1] : (0:ℝ) ≤ 0.331 - (0.38 - 0.04 * Astar))
  linarith [Pp.2]

/-- `-.43809 + .23 H (1.10257) > .26 (.252 + .331(H + 5))` at `H = 6`. -/
theorem close_six : 0.26 * (0.252 + 0.331 * (6 + 5)) < -0.43809 + 0.23 * 6 * (1.10257 : ℝ) := by
  norm_num
/-- "The left side increases faster": the slopes in `H`, and hence the display for `H ≥ 6`. -/
theorem close_slope : 0.26 * 0.331 < 0.23 * (1.10257 : ℝ) := by norm_num
theorem close_ge_six {H : ℝ} (h : 6 ≤ H) :
    0.26 * (0.252 + 0.331 * (H + 5)) < -0.43809 + 0.23 * H * 1.10257 := by linarith
/-- `3.66` is also covered: at `H ≥ 6` it is below the other coefficient. -/
theorem low_below_high {H : ℝ} (h : 6 ≤ H) : 3.66 < 0.252 + 0.331 * (H + 5) := by linarith

/-! ### Second claim: independent sets -/

/-- `.48d + .566 min(3, ⌊d/2⌋) - .46 Y_d < 4.071` for every `d ≥ 3`. -/
theorem coef_unselected_num {d : ℕ} (hd : 3 ≤ d) :
    0.48 * (d : ℝ) + 0.566 * (min 3 (d / 2) : ℕ) - 0.46 * Y d < 4.071 := by
  have A1 := Aa.1; have P2 := Pp.2
  rcases (by omega : d = 3 ∨ d = 4 ∨ d = 5 ∨ 6 ≤ d) with rfl | rfl | rfl | h
  · norm_num [Y]; linarith
  · norm_num [Y]; linarith
  · norm_num [Y]; linarith
  · rw [min_eq_left (by omega)]
    have h' : (6 : ℝ) ≤ d := by exact_mod_cast h
    have := mul_nonneg (sub_nonneg.2 h') (by linarith : (0:ℝ) ≤ 0.46 * Astar - 0.48)
    unfold Y; push_cast; linarith

/-- The labels: the selected vertices `F`, all others `L`. -/
noncomputable def selLab (I : Finset (Fin 13)) (v : Fin 13) : Ch2.Lab := if v ∈ I then F else L
theorem selLab_F {I : Finset (Fin 13)} {v : Fin 13} : selLab I v = F ↔ v ∈ I := by
  unfold selLab; split_ifs <;> simp_all
theorem selLab_H {I : Finset (Fin 13)} (v : Fin 13) : selLab I v ≠ H := by
  unfold selLab; split_ifs <;> simp

section
variable {T : SphereTri 13} {I : Finset (Fin 13)} (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ T.Adj a b)
include hI

/-- "There are only the rows `LLL` and `FLL` to consider": a face has at most one selected corner. -/
theorem selLab_rows {i j k : Fin 13} (h : ({i, j, k} : Finset (Fin 13)) ∈ T.faces) (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) : (selLab I i = L ∧ selLab I j = L ∧ selLab I k = L) ∨
      (selLab I i = F ∧ selLab I j = L ∧ selLab I k = L) ∨
      (selLab I i = L ∧ selLab I j = F ∧ selLab I k = L) ∨
      (selLab I i = L ∧ selLab I j = L ∧ selLab I k = F) := by
  have a1 : T.Adj i j := ⟨hij, _, h, by simp, by simp⟩
  have a2 : T.Adj j k := ⟨hjk, _, h, by simp, by simp⟩
  have a3 : T.Adj i k := ⟨hik, _, h, by simp, by simp⟩
  have b1 := fun x y => hI i x j y a1
  have b2 := fun x y => hI j x k y a2
  have b3 := fun x y => hI i x k y a3
  unfold selLab
  by_cases c1 : i ∈ I <;> by_cases c2 : j ∈ I <;> by_cases c3 : k ∈ I <;> simp_all

theorem selLab_good : GoodLab T (selLab I) :=
  good_of T _ fun i j h hi => by
    unfold selLab; rw [ite_eq_right fun hj => hI i (selLab_F.1 hi) j hj h]

/-- "At an unselected vertex of degree `d` ... its coefficient is therefore at most" the display. -/
theorem coef_unselected (hc : I.card ≤ 3) {v : Fin 13} (hv : v ∉ I) :
    Mstar T (selLab I) v ≤
      0.48 * (T.deg v : ℝ) + 0.566 * (min 3 (T.deg v / 2) : ℕ) - 0.46 * Y (T.deg v) := by
  rw [mstar_low (selLab_good hI) (by unfold selLab; rw [ite_eq_right hv])]
  have k0 : nbrs T (selLab I · = H) v ≤ 0 :=
    nbrs_le_card T (selLab I · = H) v ∅ fun x _ h => absurd h (selLab_H x)
  have q0 := pairs_le T (selLab I · = H) v
  have k3 : nbrs T (selLab I · = F) v ≤ 3 :=
    (nbrs_le_card T (selLab I · = F) v I fun x _ h => selLab_F.1 h).trans hc
  have hd' : 2 * nbrs T (selLab I · = F) v ≤ T.deg v :=
    nbrs_half T (selLab I · = F) v fun a b ha hb => hI a (selLab_F.1 ha) b (selLab_F.1 hb)
  rw [show nbrs T (selLab I · = H) v = 0 by omega, show pairs T (selLab I · = H) v = 0 by omega]
  have : (nbrs T (selLab I · = F) v : ℝ) ≤ (min 3 (T.deg v / 2) : ℕ) := by
    exact_mod_cast (by omega : nbrs T (selLab I · = F) v ≤ min 3 (T.deg v / 2))
  unfold Y; push_cast at this ⊢; linarith

/-- "The selected vertices have coefficient `.536 d`." -/
theorem coef_selected {v : Fin 13} (hv : v ∈ I) : Mstar T (selLab I) v = 0.536 * T.deg v :=
  mstar_F (selLab_good hI) (selLab_F.2 hv)
end

/-- `-.43809 + 1.38 (1.10257) > .26 (4.071)`, for degrees at most seven; `.536 · 7 < 4.071`. -/
theorem close_seven : 0.26 * 4.071 < -0.43809 + 1.38 * (1.10257 : ℝ) ∧ 0.536 * 7 < (4.071 : ℝ) := by
  norm_num
/-- `-.43809 + .46 Y_d > .26 (.536 d)` "at eight and by slopes"; `.536 · 8 > 4.071`. -/
theorem close_eight {d : ℕ} (hd : 8 ≤ d) : 0.26 * (0.536 * (d : ℝ)) < -0.43809 + 0.46 * Y d := by
  have h' : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have := mul_nonneg (sub_nonneg.2 h') (by linarith [Aa.1] : (0:ℝ) ≤ 0.46 * Astar - 0.26 * 0.536)
  unfold Y; linarith [Aa.1, Pp.2]
theorem close_eight_slope : 0.26 * 0.536 < 0.46 * Astar := by linarith [Aa.1]
theorem eight_above : (4.071 : ℝ) < 0.536 * 8 := by norm_num

/-! ### What remains -/

section
variable {T : SphereTri 13} (hI : T.NoIndepThree)
include hI

/-- "Every vertex of degree seven is adjacent to all other high vertices." -/
theorem seven_adj {v w : Fin 13} (hv : T.deg v = 7) (hw : 6 ≤ T.deg w) (h : v ≠ w) : T.Adj v w := by
  by_contra hc
  have := hI {v, w} (by
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [hab.1 rfl, hc hab, hc hab.symm4A, hab.1 rfl])
  rw [sum_pair h] at this; omega

/-- "There is no independent triple of high vertices." -/
theorem no_triple {a b c : Fin 13} (ha : 6 ≤ T.deg a) (hb : 6 ≤ T.deg b) (hc : 6 ≤ T.deg c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : T.Adj a b ∨ T.Adj a c ∨ T.Adj b c := by
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2, n3⟩ := hn
  have := hI {a, b, c} (by
    intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    exacts [hxy.1 rfl, n1 hxy, n2 hxy, n1 hxy.symm4A, hxy.1 rfl, n3 hxy, n2 hxy.symm4A,
      n3 hxy.symm4A, hxy.1 rfl])
  rw [sum_insert (by simp [hab, hac]), sum_pair hbc] at this; omega

/-- "Degrees at most seven." -/
theorem deg_le_seven (v : Fin 13) : T.deg v ≤ 7 := by
  have := hI {v} (by
    intro a ha b hb hab
    rw [mem_singleton] at ha hb
    exact hab.1 (by rw [ha, hb]))
  rw [sum_singleton] at this; omega
end

/-! ### Two sevens: the remaining numbers -/

/-- The table of corner prices, rows `LLL`, `HLL`, `HHL`, columns `H`, `L`. -/
theorem corner_table : pr7 .L .L .L = 0.48 ∧ (pr7 .H .L .L = 0.716 ∧ pr7 .L .H .L = 0.763 ∧
    pr7 .L .L .H = 0.763) ∧ (pr7 .H .H .L = 0.798 ∧ pr7 .H .L .H = 0.798 ∧ pr7 .L .H .H = 1.45) :=
  ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
/-- `HLL`: "the extra cost `.26(A - α_H)` is less than `.18` by `α_H > .55`", where
`.18 = .716 - .536`. -/
theorem extra_HLL {α : ℝ} (h : 0.55 < α) : 0.26 * (Astar - α) < 0.18 := by linarith [Aa.2]
theorem price_HLL : (0.716 : ℝ) - 0.536 = 0.18 := by norm_num
/-- `HHL`: "the change in slope at `L` costs at most `.26(π - A) < 1.45 - .943`". -/
theorem extra_HHL : 0.26 * (Real.pi - Astar) < 1.45 - 0.943 := by linarith [Aa.1, Pp.2]
theorem slope_HHL : (0.72 : ℝ) - 0.46 = 0.26 := by norm_num
/-- `.48 - .46A < 0`. -/
theorem slope_elsewhere : 0.48 - 0.46 * Astar < 0 := by linarith [Aa.1]
/-- The two transfers: `2(.295)(.63 + .2062) = .59(.8362)`. -/
theorem two_transfers : 2 * 0.295 * (0.63 + 0.2062) = 0.59 * (0.8362 : ℝ) := by norm_num

/-! ### Defects and the choice of `S` -/

/-- A defect of `S`: an edge with both ends in `S` and both opposite vertices marked, that is, not
in `S`. -/
def Defect (T : SphereTri 13) (S : Finset (Fin 13)) (a b : Fin 13) : Prop :=
  a ∈ S ∧ b ∈ S ∧ T.Adj a b ∧ ∀ c, T.Tri a b c → c ∉ S

theorem not_defect {T : SphereTri 13} {S : Finset (Fin 13)} {a b : Fin 13} (ha : a ∈ S) (hb : b ∈ S)
    (hab : T.Adj a b) : ¬ Defect T S a b ↔ ∃ f ∈ T.faces, a ∈ f ∧ b ∈ f ∧ f ⊆ S := by
  constructor
  · intro h
    have : ∃ c, T.Tri a b c ∧ c ∈ S := by
      by_contra hc
      push Not at hc
      exact h ⟨ha, hb, hab, hc⟩
    obtain ⟨c, hc, hcS⟩ := this
    refine ⟨_, hc, by simp, by simp, fun u hu => ?_⟩
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  · rintro ⟨f, hf, h1, h2, h3⟩ ⟨-, -, -, hd⟩
    obtain ⟨c, hc, h4, h5⟩ : ∃ c ∈ f, c ≠ a ∧ c ≠ b := by
      by_contra hn
      push Not at hn
      have : f ⊆ {a, b} := fun c hc => by
        by_cases h : c = a
        · simp [h]
        · simp [hn c hc h]
      have := (card_le_card this).trans card_le_two
      rw [T.card_face f hf] at this; omega
    refine hd c ?_ (h3 hc)
    have : ({a, b, c} : Finset (Fin 13)) = f := by
      refine eq_of_subset_of_card_le (fun u hu => ?_) ?_
      · simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · rw [T.card_face f hf, card_insert_of_notMem (by simp [hab.1, h4.symm]), card_pair h5.symm]
    unfold SphereTri.Tri; rwa [this]

/-- "`S` is supported exactly when it has no defect." -/
theorem supported_iff {T : SphereTri 13} {S : Finset (Fin 13)} :
    IsSupported T S ↔ ∀ a b, ¬ Defect T S a b := by
  constructor
  · intro h a b hd
    exact (not_defect hd.1 hd.2.1 hd.2.2.1).2 (h a hd.1 b hd.2.1 hd.2.2.1) hd
  · intro h a ha b hb hab
    exact (not_defect ha hb hab).1 (h a b)

/-- `SupportedBut T S P Q`: there is no defect other than `PQ`. -/
theorem supportedBut_iff {T : SphereTri 13} {S : Finset (Fin 13)} {P Q : Fin 13} :
    SupportedBut T S P Q ↔ ∀ a b, Defect T S a b → (a = P ∧ b = Q) ∨ (a = Q ∧ b = P) := by
  constructor
  · intro h a b hd
    rcases h a hd.1 b hd.2.1 hd.2.2.1 with h | h
    · exact h
    · exact absurd hd ((not_defect hd.1 hd.2.1 hd.2.2.1).2 h)
  · intro h a ha b hb hab
    by_cases hd : Defect T S a b
    · exact .inl (h a b hd)
    · exact .inr ((not_defect ha hb hab).1 hd)

/-- The table: any set of one of the three kinds rules out the graph. -/
theorem defect_table (hN : NewS) (hS : Supported.S1) {p : Fin 13 → V3} {T : SphereTri 13}
    (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) (h7 : ∀ v, T.deg v ≤ 7)
    (S : Finset (Fin 13)) :
    ((∀ a b, ¬ Defect T S a b) → ¬ 4 * Y 6 + 5 * Y 5 ≤ Zsum T S) ∧
    ((∀ a b, ¬ Defect T S a b) → (∀ v, T.deg v ≤ 6) → (∀ v, 5 ≤ T.deg v → v ∈ S) →
      ¬ 4 * Y 6 + 6 * Y 5 ≤ Zsum T S) ∧
    ((∃ P Q, ∀ a b, Defect T S a b → (a = P ∧ b = Q) ∨ (a = Q ∧ b = P)) →
      ¬ 5 * Y 6 + 5 * Y 5 ≤ Zsum T S) := by
  refine ⟨fun h => ?_, fun h h6 hn => ?_, fun ⟨P, Q, h⟩ => ?_⟩
  · exact not_le.2 ((hN p T hp hT hU S (supported_iff.2 h)).1 h7)
  · exact not_le.2 ((hN p T hp hT hU S (supported_iff.2 h)).2 h6 hn)
  · exact not_le.2 (oneDefect Aa Pp hS hp hT hU h7 (supportedBut_iff.2 h))

/-- `-.43809 + .46(5Y₆ + 5Y₅) - .59(.8362) > .26(4.98)`. -/
theorem one_defect_close :
    0.26 * 4.98 < -0.43809 + 0.46 * (5 * Y 6 + 5 * Y 5) - 0.59 * (0.8362 : ℝ) := by
  unfold Y; push_cast; linarith [Aa.1, Pp.2]

/-! ### The sum and the marks -/

/-- All lows marked. -/
def nonlow (T : SphereTri 13) : Finset (Fin 13) := univ.filter fun v => 5 ≤ T.deg v

/-- "[The sum] increases with each new mark" on an ordinary vertex: by `-Y₅ > 0`. -/
theorem mark_increases {T : SphereTri 13} {S : Finset (Fin 13)} {v : Fin 13} (hv : v ∈ S)
    (hd : T.deg v = 5) : Zsum T (S.erase v) = Zsum T S - Y 5 ∧ Zsum T S < Zsum T (S.erase v) := by
  have h : Zsum T (S.erase v) + Y (T.deg v) = Zsum T S := sum_erase_add S _ hv
  rw [hd] at h
  have := Y5_bounds.2
  constructor <;> linarith

/-- With the lows and a set `M` of ordinary vertices marked, the sum is
`H Y₆ + (14 - 2H + i - |M|) Y₅`. -/
theorem sum_marked {T : SphereTri 13} (h7 : ∀ v, T.deg v ≤ 7) {M : Finset (Fin 13)}
    (hM : ∀ v ∈ M, T.deg v = 5) :
    Zsum T (nonlow T \ M) = T.excess * Y 6 + (14 - 2 * T.excess + T.num 3 - M.card) * Y 5 := by
  have hsub : M ⊆ nonlow T := fun v hv => by simp [nonlow, hM v hv]
  have h := sum_sdiff (f := fun v => Y (T.deg v)) hsub
  have h1 : ∑ v ∈ M, Y (T.deg v) = M.card * Y 5 := by
    rw [sum_congr rfl fun v hv => by rw [hM v hv], sum_const, nsmul_eq_mul]
  rw [h1] at h
  have h2 := SphereTri.sum_nonlow h7
  unfold Zsum
  unfold nonlow at h ⊢
  linarith

/-- An unmarked set with all high and no low vertices is of that form. -/
theorem marked_form {T : SphereTri 13} {S : Finset (Fin 13)} (hh : ∀ v, 6 ≤ T.deg v → v ∈ S)
    (hl : ∀ v ∈ S, 5 ≤ T.deg v) : ∃ M, (∀ v ∈ M, T.deg v = 5) ∧ S = nonlow T \ M := by
  refine ⟨nonlow T \ S, fun v hv => ?_, ?_⟩
  · simp only [nonlow, mem_sdiff, mem_filter, mem_univ, true_and] at hv
    by_contra h
    exact hv.2 (hh v (by omega))
  · rw [Finset.sdiff_sdiff_eq_self]
    intro v hv; simp [nonlow, hl v hv]

/-- "Its sum is at least `5Y₆ + (4 + i)Y₅`, since all high vertices remain unmarked", in general
`H Y₆ + (14 - 2H + i) Y₅`. -/
theorem sum_ge {T : SphereTri 13} (h7 : ∀ v, T.deg v ≤ 7) {S : Finset (Fin 13)}
    (hh : ∀ v, 6 ≤ T.deg v → v ∈ S) (hl : ∀ v ∈ S, 5 ≤ T.deg v) :
    T.excess * Y 6 + (14 - 2 * T.excess + T.num 3) * Y 5 ≤ Zsum T S := by
  obtain ⟨M, hM, rfl⟩ := marked_form hh hl
  rw [sum_marked h7 hM]
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) M.card) (by linarith [Y5_bounds.2] : 0 ≤ -Y 5)
  linarith

/-- The case `H = 5`. -/
theorem sum_ge_five {T : SphereTri 13} (h7 : ∀ v, T.deg v ≤ 7) (h5 : T.excess = 5)
    {S : Finset (Fin 13)} (hh : ∀ v, 6 ≤ T.deg v → v ∈ S) (hl : ∀ v ∈ S, 5 ≤ T.deg v) :
    5 * Y 6 + (4 + T.num 3) * Y 5 ≤ Zsum T S := by
  have := sum_ge h7 hh hl
  rw [h5] at this; push_cast at this; linarith

/-- "Thus with `H = 5` it is enough to avoid defects": the first row then applies. -/
theorem five_enough {T : SphereTri 13} (h7 : ∀ v, T.deg v ≤ 7) (h5 : T.excess = 5)
    {S : Finset (Fin 13)} (hh : ∀ v, 6 ≤ T.deg v → v ∈ S) (hl : ∀ v ∈ S, 5 ≤ T.deg v) :
    4 * Y 6 + 5 * Y 5 < Zsum T S := by
  have h := sum_ge_five h7 h5 hh hl
  have h3 : (T.num 3 : ℝ) ≤ 2 := by
    have := (SphereTri.census h7).1
    exact_mod_cast (by omega : T.num 3 ≤ 2)
  have := mul_nonneg (sub_nonneg.2 h3) (by linarith [Y5_bounds.2] : 0 ≤ -Y 5)
  have := Ch2.Y6_gt Aa Pp
  linarith [Y5_bounds.1]

/-- "With `H = 4` it suffices to add `1 + i` ordinary marks": the sum is then `4Y₆ + 5Y₅`. -/
theorem four_marks_enough {T : SphereTri 13} (h7 : ∀ v, T.deg v ≤ 7) (h4 : T.excess = 4)
    {M : Finset (Fin 13)} (hM : ∀ v ∈ M, T.deg v = 5) (hc : M.card = 1 + T.num 3) :
    Zsum T (nonlow T \ M) = 4 * Y 6 + 5 * Y 5 := by
  rw [sum_marked h7 hM, h4, hc]; push_cast; ring
/-- "or none if `i = j = 0`": the sum is `4Y₆ + 6Y₅`, and the second row applies. -/
theorem four_none_enough {T : SphereTri 13} (h7 : ∀ v, T.deg v ≤ 7) (h4 : T.excess = 4)
    (hi : T.num 3 = 0) (hj : T.num 7 = 0) : Zsum T (nonlow T) = 4 * Y 6 + 6 * Y 5 ∧
      (∀ v, T.deg v ≤ 6) ∧ ∀ v, 5 ≤ T.deg v → v ∈ nonlow T := by
  refine ⟨?_, fun v => ?_, fun v hv => by simp [nonlow, hv]⟩
  · have := sum_marked h7 (M := ∅) (by simp)
    rw [sdiff_empty, h4, hi, card_empty] at this
    rw [this]; push_cast; ring
  · by_contra h
    have : v ∈ univ.filter fun v => T.deg v = 7 := by
      simp only [mem_filter, mem_univ, true_and]; have := h7 v; omega
    exact absurd hj (card_pos.2 ⟨v, this⟩).ne'

/-- Condition used for the printed ring sets: `9 ∑ d ≥ 46|S| + 28` and `∑ d ≥ 5|S| + 4` give the
strict bound `Z(S) > 4Y₆ + 5Y₅`. -/
theorem Zsum_gt {T : SphereTri 13} {S : Finset (Fin 13)} (h1 : 5 * S.card + 4 ≤ ∑ v ∈ S, T.deg v)
    (h2 : 46 * S.card + 28 ≤ 9 * ∑ v ∈ S, T.deg v) : 4 * Y 6 + 5 * Y 5 < Zsum T S := by
  have hZ : Zsum T S = (∑ v ∈ S, T.deg v : ℕ) * Astar - 2 * Real.pi * S.card := by
    unfold Zsum Y
    rw [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
    push_cast; ring
  rw [hZ]
  have g1 : 5 * (S.card : ℝ) + 4 ≤ (∑ v ∈ S, T.deg v : ℕ) := by exact_mod_cast h1
  have g2 : 46 * (S.card : ℝ) + 28 ≤ 9 * (∑ v ∈ S, T.deg v : ℕ) := by exact_mod_cast h2
  generalize ((∑ v ∈ S, T.deg v : ℕ) : ℝ) = D at *
  have A1 := Aa.1; have P2 := Pp.2; have A2 := Aa.2; have P1 := Pp.1
  have := mul_nonneg (sub_nonneg.2 g2) (by linarith : (0:ℝ) ≤ 2 * Real.pi - 5 * Astar)
  have := mul_nonneg (sub_nonneg.2 g1) (by linarith : (0:ℝ) ≤ 46 * Astar - 18 * Real.pi)
  unfold Y; push_cast; linarith

end Ch4A
end KeplerHand
