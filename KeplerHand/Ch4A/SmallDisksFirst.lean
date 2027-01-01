module

public import KeplerHand.Ch4A.SmallDisksFive

/-! Chapter 4, "Small disks" (`High13.tex`): formula (F7) as printed, and the first statement.

`S` is the set of internal vertices of a disk: `q = S.card`, `t = T.edgesIn S`, `m = (T.rim S).card`,
`δ = T.dfc S`, `η = T.exc S`. If the boundary has length `b` and `f` chords, then
`T.facesMeet S 1 = b - f`, written below as `T.facesMeet S 1 + f = b`.
* `Side.a1`: (A1) in the form printed at the start of the subsection, with the chords in it.
* `Side.f7`: both parts of (F7).
* `Side.first_six`, `Side.first_five`: "First, with `q = 6` ... impossible." -/

@[expose] public section

open Finset
namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n} {S : Finset (Fin n)}

/-- (A1): `t = 2q - b + 3 - δ + η + f`, so `t ≥ 2q - b + 3 - δ + η`. -/
theorem Side.a1 (h : T.Side S) {b f : ℕ} (hb : T.facesMeet S 1 + f = b) :
    T.edgesIn S + b + T.dfc S = 2 * S.card + 3 + T.exc S + f := by
  have h1 := h.count eulerSides
  have h2 := h.edges eulerSides
  have h4 := edges_eq (T := T) S
  have h5 := T.deg_dfc S
  omega

/-- (F7): `t ≤ 3q - 3 - m` and `5(q - m) - δ ≤ t - m + C(q - m, 2)`, when the connected internal graph
has a cycle, that is `q ≤ t`. -/
theorem Side.f7 (h : T.Side S) (hc : S.card ≤ T.edgesIn S) :
    T.edgesIn S + (T.rim S).card + 3 ≤ 3 * S.card ∧
      5 * (S.card - (T.rim S).card) + (T.rim S).card ≤
        T.edgesIn S + (S.card - (T.rim S).card).choose 2 + T.dfc S := by
  have h2 := h.edges eulerSides
  have h4 := edges_eq (T := T) S
  have h0 := card_pos.2 h.1.1
  have h3 := edges_le (T := T) S
  have hq : 2 ≤ S.card := by
    by_contra hcon
    have : S.card = 1 := by omega
    rw [this] at h3; omega
  have h5 := SphereTri.rimLe n T S h hq
  have h6 := SphereTri.rimBound n T S h hc
  have h7 := T.five_le (S \ T.rim S)
  have h8 := dfc_mono (T := T) (sdiff_subset (s := S) (t := T.rim S))
  rw [card_sdiff_of_subset (rim_sub S)] at h6 h7
  constructor <;> omega

/-- `q = 6`, `b ≤ 4`, `δ ≤ 1`: then `m = 5`, `t = 10`, `b = 4`, `δ = 1`, `η = 0`, and there is no chord. -/
theorem Side.first_six (h : T.Side S) {b f : ℕ} (hb : T.facesMeet S 1 + f = b) (hq : S.card = 6)
    (hb4 : b ≤ 4) (hδ : T.dfc S ≤ 1) :
    (T.rim S).card = 5 ∧ T.edgesIn S = 10 ∧ b = 4 ∧ T.dfc S = 1 ∧ T.exc S = 0 ∧ f = 0 := by
  have h1 := h.a1 hb
  obtain ⟨h2, h3⟩ := h.f7 (by omega)
  have h4 := h.three_le_rim (by omega)
  have h5 := card_le_card (rim_sub (T := T) S)
  rw [hq] at h1 h2 h3 h5
  generalize (T.rim S).card = m at *
  interval_cases m <;> simp at h3 <;> omega

/-- `q = 5`, `b = 4`, `δ = 0` is impossible. -/
theorem Side.first_five (h : T.Side S) {b f : ℕ} (hb : T.facesMeet S 1 + f = b) (hq : S.card = 5)
    (hb4 : b = 4) : T.dfc S ≠ 0 := by
  intro hδ
  have h1 := h.a1 hb
  obtain ⟨h2, h3⟩ := h.f7 (by omega)
  have h4 := h.three_le_rim (by omega)
  have h5 := card_le_card (rim_sub (T := T) S)
  rw [hq] at h1 h2 h3 h5
  generalize (T.rim S).card = m at *
  interval_cases m <;> simp at h3 <;> omega

end SphereTri
end KeplerHand
