module

public import KeplerHand.Contracts.VolSigns

/-! Chapter 23, Section 1, after (tetra-score): Schläfli's formula `∑ |e| dθ_e = 0` (`Vol.schlafli : Schlafli`).

Paper: with the outward unit face normals `nᵢ`, `nᵢ·nⱼ = -cos θᵢⱼ`, and the coefficient of `dnᵢ` in `∑ |e| dθ_e` is
`∑ⱼ |e_ij| nⱼ / sin θᵢⱼ`, whose projection to face `i` vanishes. Here the same scalar products are used in terms of the
lengths. For the outward area vectors `Sᵢ` (normal `nᵢ`, length the area) put `F i = 16 Sᵢ·Sᵢ` and `N ij = -16 Sᵢ·Sⱼ`.
Both are polynomials in the squared lengths (`fc`, `nm`). The vanishing projection is `∑ⱼ Sⱼ = 0`, that is
`∑_{e ⊂ i} N_e = F i` (`face_sum`). The angle is `cos θᵢⱼ = N ij / √(F i F j)`, and `sin θ_e √(F i F j) = 2 |e| √T` with
the same `T` for all six edges (`nm_sq`). -/

@[expose] public section

namespace KeplerHand
namespace Vol
namespace Sch
open Real

/-- `16 Area²` of a face, from the squared sides. -/
def fc (X P Q : ℝ) : ℝ := 4 * X * P - (X + P - Q) ^ 2
/-- `-16 Sᵢ·Sⱼ` for the two faces at the edge `X`. -/
def nm (X P Q A B Z : ℝ) : ℝ := 2 * X * (P + A - Z) - (X + P - Q) * (X + A - B)
/-- `T = 4 W² = 144 V²` -/
def TT (X P Q A B Z : ℝ) : ℝ :=
  4 * X * P * A - X * (P + A - Z) ^ 2 - P * (X + A - B) ^ 2 - A * (X + P - Q) ^ 2
    + (X + P - Q) * (P + A - Z) * (X + A - B)

theorem nm_sq (X P Q A B Z : ℝ) :
    fc X P Q * fc X A B - nm X P Q A B Z ^ 2 = 4 * X * TT X P Q A B Z := by
  unfold fc nm TT; ring

/-- The area vectors of the four faces add to zero. -/
theorem face_sum (X P Q A B Z : ℝ) :
    nm X P Q A B Z + nm P X Q A Z B + nm Q X P B Z A = fc X P Q := by
  unfold fc nm; ring

theorem fc_pos_of {X P Q A B Z : ℝ} (hX : 0 < X) (h : 0 < fc X P Q) (hT : 0 < TT X P Q A B Z) :
    0 < fc X A B := by
  have := nm_sq X P Q A B Z
  have h2 : 0 < fc X P Q * fc X A B := by nlinarith [sq_nonneg (nm X P Q A B Z), mul_pos hX hT]
  exact (pos_iff_pos_of_mul_pos h2).1 h

theorem rad2_eq {x p q : ℝ} (hx : 0 < x) : rad2 x p q = fc (x ^ 2) (p ^ 2) (q ^ 2) / (4 * x ^ 2) := by
  unfold rad2 axial fc; field_simp; ring

theorem perp_eq {x p q a b z : ℝ} (hx : 0 < x) :
    perp x p q a b z = nm (x ^ 2) (p ^ 2) (q ^ 2) (a ^ 2) (b ^ 2) (z ^ 2) / (4 * x ^ 2) := by
  unfold perp axial nm; field_simp; ring

theorem dih_eq {x p q a b z : ℝ} (hx : 0 < x) :
    dih x p q a b z = arccos (nm (x ^ 2) (p ^ 2) (q ^ 2) (a ^ 2) (b ^ 2) (z ^ 2) /
      √(fc (x ^ 2) (p ^ 2) (q ^ 2) * fc (x ^ 2) (a ^ 2) (b ^ 2))) := by
  unfold dih
  rw [rad2_eq hx, rad2_eq hx, perp_eq hx]
  have h4 : (0 : ℝ) < 4 * x ^ 2 := by positivity
  rw [div_mul_div_comm, ← pow_two (4 * x ^ 2), sqrt_div' _ (by positivity), sqrt_sq h4.le,
    div_div_div_cancel_right₀ h4.ne']

/-- The derivative of one dihedral angle. -/
theorem hasDerivAt_angle {x N F G T : ℝ → ℝ} {N' F' G' t : ℝ} (hx : 0 < x t)
    (hN : HasDerivAt N N' t) (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t)
    (hF0 : 0 < F t) (hG0 : 0 < G t) (hT : 0 < T t) (e : F t * G t - N t ^ 2 = 4 * x t ^ 2 * T t) :
    HasDerivAt (fun s => arccos (N s / √(F s * G s)))
      (-(N' - N t / 2 * (F' / F t + G' / G t)) / (2 * x t * √(T t))) t := by
  have hFG : 0 < F t * G t := mul_pos hF0 hG0
  set r := √(F t * G t) with hr
  have hr0 : 0 < r := sqrt_pos.2 hFG
  have hr2 : r ^ 2 = F t * G t := sq_sqrt hFG.le
  have hw0 : 0 < √(T t) := sqrt_pos.2 hT
  have hw2 : √(T t) ^ 2 = T t := sq_sqrt hT.le
  have hd := hN.div ((hF.mul hG).sqrt hFG.ne') (sqrt_pos.2 hFG).ne'
  have hu : 1 - (N t / r) ^ 2 = (2 * x t * √(T t) / r) ^ 2 := by
    have : (2 * x t * √(T t)) ^ 2 = r ^ 2 - N t ^ 2 := by rw [mul_pow, mul_pow, hw2, hr2, e]; ring
    rw [div_pow, div_pow, this]; field_simp
  have hpos : 0 < 2 * x t * √(T t) / r := by positivity
  have hlt : (N t / r) ^ 2 < 1 := by nlinarith [pow_pos hpos 2]
  have hab := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hlt)
  have hc := (hasDerivAt_arccos hab.1.ne' hab.2.ne).comp t hd
  refine hc.congr_deriv ?_
  rw [hu, sqrt_sq hpos.le]
  simp only [Pi.mul_apply, ← hr]
  field_simp
  rw [hr2]
  ring

/-- derivatives of `fc`, `nm` -/
def fcD (X P Q X' P' Q' : ℝ) : ℝ := 4 * X' * P + 4 * X * P' - 2 * (X + P - Q) * (X' + P' - Q')
def nmD (X P Q A B Z X' P' Q' A' B' Z' : ℝ) : ℝ :=
  2 * X' * (P + A - Z) + 2 * X * (P' + A' - Z') - (X' + P' - Q') * (X + A - B)
    - (X + P - Q) * (X' + A' - B')

theorem hasDerivAt_dih {x p q a b z : ℝ → ℝ} {x' p' q' a' b' z' t : ℝ} {N N' F F' G G' T : ℝ}
    (hx : HasDerivAt x x' t) (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t)
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hz : HasDerivAt z z' t) (x0 : 0 < x t)
    (eF : fc (x t ^ 2) (p t ^ 2) (q t ^ 2) = F) (eG : fc (x t ^ 2) (a t ^ 2) (b t ^ 2) = G)
    (eN : nm (x t ^ 2) (p t ^ 2) (q t ^ 2) (a t ^ 2) (b t ^ 2) (z t ^ 2) = N)
    (eT : TT (x t ^ 2) (p t ^ 2) (q t ^ 2) (a t ^ 2) (b t ^ 2) (z t ^ 2) = T)
    (eF' : fcD (x t ^ 2) (p t ^ 2) (q t ^ 2) (2 * x t * x') (2 * p t * p') (2 * q t * q') = F')
    (eG' : fcD (x t ^ 2) (a t ^ 2) (b t ^ 2) (2 * x t * x') (2 * a t * a') (2 * b t * b') = G')
    (eN' : nmD (x t ^ 2) (p t ^ 2) (q t ^ 2) (a t ^ 2) (b t ^ 2) (z t ^ 2)
      (2 * x t * x') (2 * p t * p') (2 * q t * q') (2 * a t * a') (2 * b t * b') (2 * z t * z') = N')
    (F0 : 0 < F) (G0 : 0 < G) (T0 : 0 < T) :
    HasDerivAt (fun s => dih (x s) (p s) (q s) (a s) (b s) (z s))
      (-(N' - N / 2 * (F' / F + G' / G)) / (2 * x t * √T)) t := by
  have sq : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' t →
      HasDerivAt (fun s => f s ^ 2) (2 * f t * f') t := fun h => by
    have := h.pow 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
    exact this
  have X := sq hx; have P := sq hp; have Q := sq hq
  have A := sq ha; have B := sq hb; have Z := sq hz
  have hF : HasDerivAt (fun s => fc (x s ^ 2) (p s ^ 2) (q s ^ 2)) F' t := by
    refine (((X.const_mul 4).mul P).sub (((X.add P).sub Q).pow 2)).congr_deriv ?_
    rw [← eF']; simp [fcD]
  have hG : HasDerivAt (fun s => fc (x s ^ 2) (a s ^ 2) (b s ^ 2)) G' t := by
    refine (((X.const_mul 4).mul A).sub (((X.add A).sub B).pow 2)).congr_deriv ?_
    rw [← eG']; simp [fcD]
  have hN : HasDerivAt (fun s => nm (x s ^ 2) (p s ^ 2) (q s ^ 2) (a s ^ 2) (b s ^ 2) (z s ^ 2)) N' t := by
    refine (((X.const_mul 2).mul ((P.add A).sub Z)).sub
      (((X.add P).sub Q).mul ((X.add A).sub B))).congr_deriv ?_
    rw [← eN']; simp [nmD]; ring
  subst eF eG eN eT
  have := hasDerivAt_angle
    (T := fun s => TT (x s ^ 2) (p s ^ 2) (q s ^ 2) (a s ^ 2) (b s ^ 2) (z s ^ 2))
    x0 hN hF hG F0 G0 T0 (nm_sq _ _ _ _ _ _)
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [hx.continuousAt.eventually (lt_mem_nhds x0)] with s hs
  exact dih_eq hs

/-- The sum over the edges, regrouped by faces. -/
theorem regroup {x p q a b z w F₁ F₂ F₃ F₄ : ℝ} (N : Fin 6 → ℝ) (N' : Fin 6 → ℝ) (D₁ D₂ D₃ D₄ : ℝ)
    (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) (hw : 0 < w)
    (h1 : 0 < F₁) (h2 : 0 < F₂) (h3 : 0 < F₃) (h4 : 0 < F₄)
    (e1 : N 0 + N 1 + N 2 = F₁) (e2 : N 0 + N 3 + N 4 = F₂)
    (e3 : N 1 + N 3 + N 5 = F₃) (e4 : N 2 + N 4 + N 5 = F₄)
    (e' : 2 * (N' 0 + N' 1 + N' 2 + N' 3 + N' 4 + N' 5) = D₁ + D₂ + D₃ + D₄) :
    x * (-(N' 0 - N 0 / 2 * (D₁ / F₁ + D₂ / F₂)) / (2 * x * w))
    + p * (-(N' 1 - N 1 / 2 * (D₁ / F₁ + D₃ / F₃)) / (2 * p * w))
    + q * (-(N' 2 - N 2 / 2 * (D₁ / F₁ + D₄ / F₄)) / (2 * q * w))
    + a * (-(N' 3 - N 3 / 2 * (D₃ / F₃ + D₂ / F₂)) / (2 * a * w))
    + b * (-(N' 4 - N 4 / 2 * (D₄ / F₄ + D₂ / F₂)) / (2 * b * w))
    + z * (-(N' 5 - N 5 / 2 * (D₃ / F₃ + D₄ / F₄)) / (2 * z * w)) = 0 := by
  have c : ∀ {y : ℝ} (E : ℝ), 0 < y → y * (E / (2 * y * w)) = E / (2 * w) := fun E hy => by
    field_simp
  rw [c _ hx, c _ hp, c _ hq, c _ ha, c _ hb, c _ hz]
  have g : ∀ {F D : ℝ}, 0 < F → D / F * F = D := fun h => div_mul_cancel₀ _ h.ne'
  have g1 := g (D := D₁) h1; have g2 := g (D := D₂) h2
  have g3 := g (D := D₃) h3; have g4 := g (D := D₄) h4
  generalize D₁ / F₁ = r₁ at *
  generalize D₂ / F₂ = r₂ at *
  generalize D₃ / F₃ = r₃ at *
  generalize D₄ / F₄ = r₄ at *
  subst e1 e2 e3 e4
  rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div, div_eq_zero_iff]
  left
  linear_combination (1 / 2 : ℝ) * (g1 + g2 + g3 + g4) - (1 / 2 : ℝ) * e'

end Sch
open Sch Real

/-- Schläfli's formula. -/
theorem schlafli : Schlafli := by
  intro x p q a b z x' p' q' a' b' z' t hx hp hq ha hb hz x0 p0 q0 a0 b0 z0 h1 h2 h3
  rw [rad2_eq x0] at h1 h2 h3
  rw [rad2_eq x0, perp_eq x0] at h3
  have x4 : (0 : ℝ) < 4 * x t ^ 2 := by positivity
  have F1 := (div_pos_iff_of_pos_right x4).1 h1
  have F2 := (div_pos_iff_of_pos_right x4).1 h2
  have T0 : 0 < TT (x t ^ 2) (p t ^ 2) (q t ^ 2) (a t ^ 2) (b t ^ 2) (z t ^ 2) := by
    rw [div_mul_div_comm, div_pow, ← pow_two (4 * x t ^ 2), ← sub_div, nm_sq] at h3
    have := (div_pos_iff_of_pos_right (by positivity)).1 h3
    exact (pos_iff_pos_of_mul_pos this).1 x4
  have F3 : 0 < fc (p t ^ 2) (a t ^ 2) (z t ^ 2) := by
    refine fc_pos_of (P := x t ^ 2) (Q := q t ^ 2) (Z := b t ^ 2) (by positivity) ?_ ?_
    · convert F1 using 1; unfold fc; ring
    · convert T0 using 1; unfold TT; ring
  have F4 : 0 < fc (q t ^ 2) (b t ^ 2) (z t ^ 2) := by
    refine fc_pos_of (P := x t ^ 2) (Q := p t ^ 2) (Z := a t ^ 2) (by positivity) ?_ ?_
    · convert F1 using 1; unfold fc; ring
    · convert T0 using 1; unfold TT; ring
  have dx := hasDerivAt_dih hx hp hq ha hb hz x0 rfl rfl rfl rfl rfl rfl rfl F1 F2 T0
  have dp := hasDerivAt_dih hp hx hq ha hz hb p0
    (F := fc (x t ^ 2) (p t ^ 2) (q t ^ 2)) (T := TT (x t ^ 2) (p t ^ 2) (q t ^ 2) (a t ^ 2) (b t ^ 2) (z t ^ 2))
    (F' := fcD (x t ^ 2) (p t ^ 2) (q t ^ 2) (2 * x t * x') (2 * p t * p') (2 * q t * q'))
    (by unfold fc; ring) rfl rfl (by unfold TT; ring) (by unfold fcD; ring) rfl rfl F1 F3 T0
  have dq := hasDerivAt_dih hq hx hp hb hz ha q0
    (F := fc (x t ^ 2) (p t ^ 2) (q t ^ 2)) (T := TT (x t ^ 2) (p t ^ 2) (q t ^ 2) (a t ^ 2) (b t ^ 2) (z t ^ 2))
    (F' := fcD (x t ^ 2) (p t ^ 2) (q t ^ 2) (2 * x t * x') (2 * p t * p') (2 * q t * q'))
    (by unfold fc; ring) rfl rfl (by unfold TT; ring) (by unfold fcD; ring) rfl rfl F1 F4 T0
  have da := hasDerivAt_dih ha hp hz hx hb hq a0
    (F := fc (p t ^ 2) (a t ^ 2) (z t ^ 2)) (G := fc (x t ^ 2) (a t ^ 2) (b t ^ 2))
    (T := TT (x t ^ 2) (p t ^ 2) (q t ^ 2) (a t ^ 2) (b t ^ 2) (z t ^ 2))
    (F' := fcD (p t ^ 2) (a t ^ 2) (z t ^ 2) (2 * p t * p') (2 * a t * a') (2 * z t * z'))
    (G' := fcD (x t ^ 2) (a t ^ 2) (b t ^ 2) (2 * x t * x') (2 * a t * a') (2 * b t * b'))
    (by unfold fc; ring) (by unfold fc; ring) rfl (by unfold TT; ring)
    (by unfold fcD; ring) (by unfold fcD; ring) rfl F3 F2 T0
  have db := hasDerivAt_dih hb hq hz hx ha hp b0
    (F := fc (q t ^ 2) (b t ^ 2) (z t ^ 2)) (G := fc (x t ^ 2) (a t ^ 2) (b t ^ 2))
    (T := TT (x t ^ 2) (p t ^ 2) (q t ^ 2) (a t ^ 2) (b t ^ 2) (z t ^ 2))
    (F' := fcD (q t ^ 2) (b t ^ 2) (z t ^ 2) (2 * q t * q') (2 * b t * b') (2 * z t * z'))
    (G' := fcD (x t ^ 2) (a t ^ 2) (b t ^ 2) (2 * x t * x') (2 * a t * a') (2 * b t * b'))
    (by unfold fc; ring) (by unfold fc; ring) rfl (by unfold TT; ring)
    (by unfold fcD; ring) (by unfold fcD; ring) rfl F4 F2 T0
  have dz := hasDerivAt_dih hz hp ha hq hb hx z0
    (F := fc (p t ^ 2) (a t ^ 2) (z t ^ 2)) (G := fc (q t ^ 2) (b t ^ 2) (z t ^ 2))
    (T := TT (x t ^ 2) (p t ^ 2) (q t ^ 2) (a t ^ 2) (b t ^ 2) (z t ^ 2))
    (F' := fcD (p t ^ 2) (a t ^ 2) (z t ^ 2) (2 * p t * p') (2 * a t * a') (2 * z t * z'))
    (G' := fcD (q t ^ 2) (b t ^ 2) (z t ^ 2) (2 * q t * q') (2 * b t * b') (2 * z t * z'))
    (by unfold fc; ring) (by unfold fc; ring) rfl (by unfold TT; ring)
    (by unfold fcD; ring) (by unfold fcD; ring) rfl F3 F4 T0
  refine ⟨_, _, _, _, _, _, dx, dp, dq, da, db, dz, ?_⟩
  refine regroup ![_, _, _, _, _, _] ![_, _, _, _, _, _] _ _ _ _ x0 p0 q0 a0 b0 z0 (sqrt_pos.2 T0)
    F1 F2 F3 F4 ?_ ?_ ?_ ?_ ?_
  all_goals simp only [Matrix.cons_val, fc, nm, fcD, nmD]; ring

end Vol
end KeplerHand

