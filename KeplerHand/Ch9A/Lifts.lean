module

public import KeplerHand.Contracts.Ch9A
public import KeplerHand.Ch9A.Data
public import KeplerHand.Trig
public import KeplerHand.Numerics

/-! Chapter 9, section 5: prices and lift reductions. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Ch9
open KeplerHand.Long

/-- the coefficient of `uᵢ` in the score at fixed dots -/
noncomputable def liftC (F : Face) (γ t : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  F.P i + F.s i * del t i + F.m i * γ i
    + (F.L (i + 1) * pos (0.5 - t (i + 1)) - F.N₂ (i + 1) * pos (t (i + 1) - 0.5))
    + (F.L (i + 2) * pos (0.5 - t (i + 2)) - F.N₁ (i + 2) * pos (t (i + 2) - 0.5))

theorem score_affine (F : Face) (γ t u : Fin 3 → ℝ) :
    scoreWith F γ t u = scoreWith F γ t 0 + ∑ i, liftC F γ t i * u i := by
  unfold scoreWith trans liftC
  simp only [Fin.sum_univ_three, Pi.zero_apply]
  simp only [show (0:Fin 3)+1 = 1 from rfl, show (0:Fin 3)+2 = 2 from rfl,
    show (1:Fin 3)+1 = 2 from rfl, show (1:Fin 3)+2 = 0 from rfl,
    show (2:Fin 3)+1 = 0 from rfl, show (2:Fin 3)+2 = 1 from rfl]
  ring

/-- `min(0, -.13 N, .7062 L)` in units of `10⁻⁸` -/
def minZ (N L : ℤ) : ℤ := min 0 (min (-1300 * N) (7062 * L))
/-- the paper's `π₁` in units of `10⁻⁸` -/
def piZ (x y z : Lab) : ℤ := 10000 * priceZ x y z - 6810 * vertZ x 1
  + minZ (edgeZ z x y 6) (edgeZ z x y 4) + minZ (edgeZ x y z 5) (edgeZ x y z 4)
theorem piZ_nonneg : ∀ x y z, IsFace x y z →
    0 ≤ piZ x y z ∧ 0 ≤ piZ y z x ∧ 0 ≤ piZ z x y := by decide +kernel
theorem vertZ_nonneg : ∀ x, 0 ≤ vertZ x 1 ∧ 0 ≤ vertZ x 3 := by decide +kernel

theorem side_ge (N L : ℤ) {t : ℝ} (h1 : -0.2062 ≤ t) (h2 : t ≤ 0.63) :
    (minZ N L : ℝ) / 100000000 ≤
      (L : ℝ) / 10000 * pos (0.5 - t) - (N : ℝ) / 10000 * pos (t - 0.5) := by
  have a : (minZ N L : ℝ) ≤ 0 := by exact_mod_cast min_le_left _ _
  have b : (minZ N L : ℝ) ≤ -1300 * N := by
    exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)
  have c : (minZ N L : ℝ) ≤ 7062 * L := by
    exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)
  unfold pos
  rcases le_total t 0.5 with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    nlinarith

theorem corner_nonneg {x y z : Lab} (h : 0 ≤ piZ x y z) {δ γ t₂ t₃ : ℝ} (hδ : -0.681 ≤ δ)
    (hγ : 0 ≤ γ) (h2 : -0.2062 ≤ t₂) (h2' : t₂ ≤ 0.63) (h3 : -0.2062 ≤ t₃) (h3' : t₃ ≤ 0.63) :
    0 ≤ price x y z / 10000 + vert x 1 / 10000 * δ + vert x 3 / 10000 * γ
      + (edge z x y 4 / 10000 * pos (0.5 - t₂) - edge z x y 6 / 10000 * pos (t₂ - 0.5))
      + (edge x y z 4 / 10000 * pos (0.5 - t₃) - edge x y z 5 / 10000 * pos (t₃ - 0.5)) := by
  have a := side_ge (edgeZ z x y 6) (edgeZ z x y 4) h2 h2'
  have b := side_ge (edgeZ x y z 5) (edgeZ x y z 4) h3 h3'
  have hr : (0:ℝ) ≤ (piZ x y z : ℝ) := by exact_mod_cast h
  unfold piZ at hr
  push_cast at hr
  obtain ⟨s0, m0⟩ := vertZ_nonneg x
  have s0' : (0:ℝ) ≤ vertZ x 1 := by exact_mod_cast s0
  have m0' : (0:ℝ) ≤ vertZ x 3 := by exact_mod_cast m0
  rw [price_cast, vert_cast, vert_cast, edge_cast, edge_cast, edge_cast, edge_cast]
  have := mul_nonneg s0' (by linarith : (0:ℝ) ≤ δ + 0.681)
  have := mul_nonneg m0' hγ
  linarith

theorem liftC_nonneg {x y z : Lab} {γ t : Fin 3 → ℝ}
    (hf : IsFace x y z) (ht : Priced t) (hγ : ∀ i, 0 ≤ γ i) (i : Fin 3) :
    0 ≤ liftC (face x y z) γ t i := by
  obtain ⟨p1, p2, p3⟩ := piZ_nonneg x y z hf
  have d1 := angLower _ _ _ ht.dots (ht.hi 0) (ht.hi 1) (ht.hi 2) ht.det
  have d2 := angLower _ _ _ ht.dots.rot (ht.hi 1) (ht.hi 2) (ht.hi 0)
    (by rw [gramD_rot]; linarith [ht.det])
  have d3 := angLower _ _ _ ht.dots.rot.rot (ht.hi 2) (ht.hi 0) (ht.hi 1)
    (by rw [gramD_rot, gramD_rot]; linarith [ht.det])
  have hA := Astar_lt
  have e1 : -0.681 ≤ del t 0 := by
    show _ ≤ ang (t 0) (t 1) (t 2) - Astar; linarith
  have e2 : -0.681 ≤ del t 1 := by
    show _ ≤ ang (t 1) (t 2) (t 0) - Astar; linarith
  have e3 : -0.681 ≤ del t 2 := by
    show _ ≤ ang (t 2) (t 0) (t 1) - Astar; linarith
  fin_cases i
  · exact corner_nonneg p1 e1 (hγ 0) (ht.lo 1) (ht.hi 1) (ht.lo 2) (ht.hi 2)
  · exact corner_nonneg p2 e2 (hγ 1) (ht.lo 2) (ht.hi 2) (ht.lo 0) (ht.hi 0)
  · exact corner_nonneg p3 e3 (hγ 2) (ht.lo 0) (ht.hi 0) (ht.lo 1) (ht.hi 1)

theorem liftMono : LiftMono := by
  intro x y z γ t u v hf ht hγ huv
  rw [score_affine _ _ _ u, score_affine _ _ _ v]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (huv i) (liftC_nonneg hf ht hγ i))

/-- the score at a point of a segment of lifts is at least the smaller end value -/
theorem score_segment (F : Face) (γ t v w : Fin 3 → ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min (scoreWith F γ t v) (scoreWith F γ t w)
      ≤ scoreWith F γ t (fun i => (1 - θ) * v i + θ * w i) := by
  have e : scoreWith F γ t (fun i => (1 - θ) * v i + θ * w i)
      = (1 - θ) * scoreWith F γ t v + θ * scoreWith F γ t w := by
    rw [score_affine _ _ _ (fun i => _), score_affine _ _ _ v, score_affine _ _ _ w]
    simp only [Fin.sum_univ_three]; ring
  rw [e]
  have a := min_le_left (scoreWith F γ t v) (scoreWith F γ t w)
  have b := min_le_right (scoreWith F γ t v) (scoreWith F γ t w)
  nlinarith [mul_nonneg h0 (sub_nonneg.2 b), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 a)]

theorem contact_expand {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : contact (1 + a) (1 + b) =
    0.5 + (a + b) / 2 - (3 + a + b) / (2 * (1 + a) * (1 + b)) * (a * b) := by
  unfold contact
  have : 0 < 1 + a := by linarith
  have : 0 < 1 + b := by linarith
  field_simp; ring

theorem contact_half {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    contact (1 + a) (1 + b) ≤ 0.5 + (a + b) / 2 := by
  rw [contact_expand ha hb]
  have : 0 ≤ (3 + a + b) / (2 * (1 + a) * (1 + b)) * (a * b) := by positivity
  linarith

theorem liftOne : LiftOne := by
  intro x y z γ t u hf ht hγ hu h5
  have hc := (hu.contact 2).trans (contact_half (hu.nonneg _) (hu.nonneg _))
  change t 2 ≤ 0.5 + (u 0 + u 1) / 2 at hc
  have u0 := hu.nonneg 0
  have u1 := hu.nonneg 1
  have u2 := hu.nonneg 2
  set S := 2 * t 2 - 1 with hS
  have hS0 : 0 ≤ S := by rw [hS]; linarith
  have mono := liftMono x y z γ t
  by_cases h : S ≤ u 0
  · refine (min_le_left _ _).trans (mono _ _ hf ht hγ ?_)
    intro i; fin_cases i
    · exact h
    · exact u1
    · exact u2
  · push Not at h
    have hSp : 0 < S := u0.trans_lt h
    have := score_segment (face x y z) γ t (sqLift' S) (sqLift S) (div_nonneg u0 hS0)
      ((div_le_one hSp).2 h.le)
    rw [min_comm] at this
    refine this.trans (mono _ _ hf ht hγ ?_)
    intro i; fin_cases i
    · show (1 - u 0 / S) * 0 + u 0 / S * S ≤ u 0
      rw [div_mul_cancel₀ _ hSp.ne']; linarith
    · show (1 - u 0 / S) * S + u 0 / S * 0 ≤ u 1
      have : u 0 / S * S = u 0 := div_mul_cancel₀ _ hSp.ne'
      linarith
    · show (1 - u 0 / S) * 0 + u 0 / S * 0 ≤ u 2
      linarith

/-- the lower bound for the second lift at a contact: `y ≥ (S - x)(1 + 2.58 x)` -/
theorem second_lift {x y S : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 0.26)
    (h : 0.5 + S / 2 ≤ contact (1 + x) (1 + y)) (_hS : x ≤ S) :
    (S - x) * (1 + 2.58 * x) ≤ y := by
  rw [contact_expand hx hy] at h
  set η := (3 + x + y) / ((1 + x) * (1 + y)) with hη
  have e : (3 + x + y) / (2 * (1 + x) * (1 + y)) = η / 2 := by
    rw [hη]; field_simp
  rw [e] at h
  have h1 : S - x ≤ (1 - η * x) * y := by linarith
  have hpos : 0 < (1 + x) * (1 + y) := by positivity
  have h2 : 2.58 ≤ η * (1 + 2.58 * x) := by
    rw [hη, div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith [mul_nonneg hx hy, mul_nonneg hx hx]
  have h3 : (1 - η * x) * (1 + 2.58 * x) ≤ 1 := by nlinarith
  calc (S - x) * (1 + 2.58 * x) ≤ (1 - η * x) * y * (1 + 2.58 * x) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 - η * x) * (1 + 2.58 * x) * y := by ring
    _ ≤ 1 * y := mul_le_mul_of_nonneg_right h3 hy
    _ = y := one_mul y

theorem liftTwo : LiftTwo := by
  intro x y z γ u t a b hf ha hb hab ht5 ht hγ hu
  have mono := liftMono x y z γ ![t, lX a b, lY b]
  have u0 := hu.nonneg 0
  have u1 := hu.nonneg 1
  have u2 := hu.nonneg 2
  have hs := hu.sum
  have c1 : 0.5 + (0.26 * (a + b)) / 2 ≤ contact (1 + u 0) (1 + u 2) := by
    have := hu.contact 1
    change lX a b ≤ contact (1 + u 2) (1 + u 0) at this
    rw [contact_comm] at this
    unfold lX at this; linarith
  have c2 : 0.5 + (0.26 * b) / 2 ≤ contact (1 + u 0) (1 + u 1) := by
    have := hu.contact 2
    change lY b ≤ contact (1 + u 0) (1 + u 1) at this
    unfold lY at this; linarith
  by_cases hP : 0.26 * (a + b) ≤ u 0
  · refine ⟨1, mono _ _ hf ht hγ ?_⟩
    intro i; fin_cases i
    · exact hP
    · exact u1
    · exact u2
  push Not at hP
  have k2 := second_lift u0 u2 (by linarith) c1 hP.le
  by_cases hQ : 0.26 * b ≤ u 0
  · -- between `Q` and `P`
    have hd : 0 < 0.26 * a := by linarith
    set θ := (u 0 - 0.26 * b) / (0.26 * a) with hθ
    have hθm : θ * (0.26 * a) = u 0 - 0.26 * b := div_mul_cancel₀ _ hd.ne'
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
    have hθ1 : θ ≤ 1 := (div_le_one hd).2 (by linarith)
    have := score_segment (face x y z) γ ![t, lX a b, lY b] (longLift 2 a b) (longLift 1 a b)
      hθ0 hθ1
    have le := this.trans (mono _ u hf ht hγ (by
      intro i; fin_cases i
      · show (1 - θ) * (0.26 * b) + θ * (0.26 * (a + b)) ≤ u 0
        linarith
      · show (1 - θ) * 0 + θ * 0 ≤ u 1
        linarith
      · show (1 - θ) * (0.26 * a * (1 + 2.58 * (0.26 * b))) + θ * 0 ≤ u 2
        refine le_trans ?_ k2
        have e : (1 - θ) * (0.26 * a) = 0.26 * (a + b) - u 0 := by linarith
        have := mul_le_mul_of_nonneg_left (by linarith : 1 + 2.58 * (0.26 * b) ≤ 1 + 2.58 * u 0)
          (by linarith : 0 ≤ 0.26 * (a + b) - u 0)
        rw [← e] at this ⊢
        linarith))
    rcases min_le_iff.1 le with h | h
    · exact ⟨2, h⟩
    · exact ⟨1, h⟩
  · push Not at hQ
    have hd : 0 < 0.26 * b := u0.trans_lt hQ
    have k1 := second_lift u0 u1 (by linarith) c2 hQ.le
    set θ := u 0 / (0.26 * b) with hθ
    have hθm : θ * (0.26 * b) = u 0 := div_mul_cancel₀ _ hd.ne'
    have hθ0 : 0 ≤ θ := div_nonneg u0 hd.le
    have hθ1 : θ ≤ 1 := (div_le_one hd).2 hQ.le
    have := score_segment (face x y z) γ ![t, lX a b, lY b] (longLift 0 a b) (longLift 2 a b)
      hθ0 hθ1
    have le := this.trans (mono _ u hf ht hγ (by
      intro i; fin_cases i
      · show (1 - θ) * 0 + θ * (0.26 * b) ≤ u 0
        linarith
      · show (1 - θ) * (0.26 * b) + θ * 0 ≤ u 1
        have := mul_nonneg (by linarith : 0 ≤ 0.26 * b - u 0) (by linarith : 0 ≤ 2.58 * u 0)
        linarith
      · show (1 - θ) * (0.26 * (a + b)) + θ * (0.26 * a * (1 + 2.58 * (0.26 * b))) ≤ u 2
        refine le_trans ?_ k2
        -- `(P-x)(1+2.58x)` minus its chord on `[0,Q]` is `2.58 x (Q-x)`
        have := mul_nonneg u0 (by linarith : 0 ≤ 0.26 * b - u 0)
        have e : θ * (0.26 * a * (1 + 2.58 * (0.26 * b)))
            = θ * (0.26 * a) + 2.58 * (0.26 * a) * u 0 := by rw [← hθm]; ring
        have e' : (1 - θ) * (0.26 * (a + b)) = 0.26 * (a + b) - θ * (0.26 * a) - u 0 := by
          rw [← hθm]; ring
        rw [e, e']; linarith))
    rcases min_le_iff.1 le with h | h
    · exact ⟨0, h⟩
    · exact ⟨2, h⟩

end KeplerHand.Ch9
