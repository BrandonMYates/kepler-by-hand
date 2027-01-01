module

public import KeplerHand.Trig.Angles

/-! Lemma "signed" (`Hand14.tex`, section 1, "What two faces share"), by the paper's geometric proof.
The three unit vectors are `u = v_i`, `v = v_j`, `w = v_k`; the edge is `v w`, opposite `u`. The dots are
`t_i = ⟪v,w⟫`, `t_j = ⟪w,u⟫`, `t_k = ⟪u,v⟫`. Nothing here uses `sgnArctan`.

* `FaceNormal p h u v w`: `p` is the outward unit normal, `p·u = p·v = p·w = h > 0`.
* `SideNormal z v w u`: `z` is the unit normal to the great circle of the edge on the side of `u`.
  It exists (`exists_sideNormal`) and is unique (`sideNormal_unique`).
* `edgeAngle v w z p`: "at an endpoint `v` of the edge `v w` take the angle from the edge toward `p`,
  with sign positive on the side" of `z`: the argument of the tangent part of `p` at `v`, in the orthonormal
  frame (`tang v w`, `z`), `tang v w` being the unit tangent at `v` toward `w`.

First paragraph of the proof:
* `inner_edge`: `p·(v_k - t_i v_j) = h(1-t_i) > 0`.
* `edgeAngle_symm`: same value at either endpoint.
* `edgeAngle_mem`: strictly between `-π/2` and `π/2`.
* `ang_eq_angle`: `ang` of the dots is the angle between the unit tangents of the two sides.
* `edgeAngle_add`: at each vertex the two signed angles add to the spherical angle, for every position of `p`.
* `edgeAngle_eq_sgnAng`: hence these signed angles are the `b_i`.

Second paragraph:
* `edgeMid v w = m`, the unit sum direction; `exists_delta`: `p = m cos δ + z sin δ`, `cos δ > 0`.
* `tan_edgeAngle`: `tan b_i = tan δ / sin(ℓ/2)`, `ℓ = arccos t_i`.
* `inner_sideNormal`: `z·v_i = √D / sin ℓ`.
* `tan_delta`: `tan δ` from `p·(v_i - v_j) = 0`; `edgeAngle_eq_arctan`, `sgnAng_eq_arctan`: the stated arctangent.

The second face `v w x`, on the other side of the edge (`z·x < 0`):
* `tan_delta_le`: the support inequality on `v_i` gives `tan δ' ≤ tan δ`.
* `edgeAngle_pair_nonneg`, `sgnAng_pair_nonneg`: the two signed angles have nonnegative sum.
* `sgnAng_pair_coplanar`: for coplanar faces the sum is zero (included above, `p' = p`).
* `lemma_signed`: the whole lemma for linearly independent unit vectors.
* `opposite_side_of_support`: for non-coplanar faces, `z·x < 0` follows from the support inequalities. -/

@[expose] public section

open Real
namespace KeplerHand.TrigSigned

local notation "⟪" x ", " y "⟫" => inner ℝ x y

structure FaceNormal (p : V3) (h : ℝ) (u v w : V3) : Prop where
  norm : ‖p‖ = 1
  pos : 0 < h
  on₁ : ⟪p, u⟫ = h
  on₂ : ⟪p, v⟫ = h
  on₃ : ⟪p, w⟫ = h

theorem FaceNormal.rot {p u v w : V3} {h : ℝ} (H : FaceNormal p h u v w) : FaceNormal p h v w u :=
  ⟨H.norm, H.pos, H.on₂, H.on₃, H.on₁⟩

structure SideNormal (z v w u : V3) : Prop where
  norm : ‖z‖ = 1
  perp₁ : ⟪z, v⟫ = 0
  perp₂ : ⟪z, w⟫ = 0
  side : 0 < ⟪z, u⟫

theorem SideNormal.swap {z v w u : V3} (H : SideNormal z v w u) : SideNormal z w v u :=
  ⟨H.norm, H.perp₂, H.perp₁, H.side⟩

/-- Reversing the inward sign: the normal for a point on the other side. -/
theorem SideNormal.neg {z v w u x : V3} (H : SideNormal z v w u) (hx : ⟪z, x⟫ < 0) :
    SideNormal (-z) v w x :=
  ⟨by rw [norm_neg]; exact H.norm, by rw [inner_neg_left, H.perp₁, neg_zero],
    by rw [inner_neg_left, H.perp₂, neg_zero], by rw [inner_neg_left]; linarith⟩

/-- The unit tangent at `v` of the side from `v` to `w`. -/
noncomputable def tang (v w : V3) : V3 := (√(1 - ⟪v, w⟫ ^ 2))⁻¹ • (w - ⟪v, w⟫ • v)

/-- The signed angle at `v` from the edge `v w` toward `p`, positive on the side of `z`. -/
noncomputable def edgeAngle (v w z p : V3) : ℝ := Complex.arg ⟨⟪p, tang v w⟫, ⟪p, z⟫⟩

/-- The unit sum direction of the edge. -/
noncomputable def edgeMid (v w : V3) : V3 := ‖v + w‖⁻¹ • (v + w)

/-- The three dots of the triangle, opposite `u`, `v`, `w`, are admissible: `D > 0`. -/
abbrev Dots (u v w : V3) : Prop := TriDots ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫

section
variable {u v w x p p' z : V3} {h h' : ℝ}

theorem self_one (hu : ‖u‖ = 1) : ⟪u, u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu]; norm_num

/-- Linearly independent unit vectors have admissible dots. -/
theorem dots_of_linearIndependent (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (H : LinearIndependent ℝ ![u, v, w]) : Dots u v w := by
  have key : ∀ a b : V3, ‖a‖ = 1 → ‖b‖ = 1 → |⟪a, b⟫| ≤ 1 := by
    intro a b ha hb
    have := abs_real_inner_le_norm a b
    rwa [ha, hb, one_mul] at this
  refine triDotsOfLe _ _ _ (key v w hv hw) (key w u hw hu) (key u v hu hv) ?_
  have hd := (Matrix.posDef_gram_iff_linearIndependent.2 H : (Matrix.gram ℝ ![u, v, w]).PosDef).det_pos
  rw [Matrix.det_fin_three] at hd
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    self_one hu, self_one hv, self_one hw, real_inner_comm u v, real_inner_comm v w,
    real_inner_comm w u] at hd
  unfold gramD
  linarith

/-! ### Orthonormal frames of space -/

/-- Expansion of a vector in an orthonormal frame. -/
theorem frame_expand {e₁ e₂ e₃ : V3} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) (x : V3) :
    x = ⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ + ⟪e₃, x⟫ • e₃ := by
  have ho : Orthonormal ℝ ![e₁, e₂, e₃] := by
    constructor
    · intro i; fin_cases i <;> simpa
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [real_inner_comm]
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  have := (OrthonormalBasis.mk ho hs.ge).sum_repr x
  simp only [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
  exact this.symm

/-! ### The frame at a vertex -/

theorem tang_perp (hv : ‖v‖ = 1) : ⟪v, tang v w⟫ = 0 := by
  unfold tang
  rw [inner_smul_right, inner_sub_right, inner_smul_right, self_one hv]; ring

theorem inner_tang (y : V3) :
    ⟪y, tang v w⟫ = (⟪y, w⟫ - ⟪v, w⟫ * ⟪y, v⟫) / √(1 - ⟪v, w⟫ ^ 2) := by
  unfold tang
  rw [inner_smul_right, inner_sub_right, inner_smul_right]; ring

theorem tang_norm (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ht : 0 < 1 - ⟪v, w⟫ ^ 2) : ‖tang v w‖ = 1 := by
  have hs := Real.sqrt_pos.2 ht
  have hs2 := Real.sq_sqrt ht.le
  have : ⟪tang v w, tang v w⟫ = 1 := by
    rw [inner_tang, real_inner_comm w, real_inner_comm v (tang v w), tang_perp hv, inner_tang,
      self_one hw, real_inner_comm v w]
    field_simp
    rw [hs2]; ring
  rw [real_inner_self_eq_norm_sq] at this
  nlinarith [norm_nonneg (tang v w)]

/-- The spherical angle at `v` is the angle between the unit tangents of its two sides. -/
theorem ang_eq_angle (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (H : Dots u v w) :
    ang ⟪w, u⟫ ⟪u, v⟫ ⟪v, w⟫ = InnerProductGeometry.angle (tang v w) (tang v u) := by
  have h1 : 0 < 1 - ⟪v, u⟫ ^ 2 := by rw [real_inner_comm]; exact H.sq₃
  unfold InnerProductGeometry.angle ang
  rw [tang_norm hv hw H.sq₁, tang_norm hv hu h1, inner_tang, real_inner_comm u (tang v w), inner_tang,
    real_inner_comm v (tang v w), tang_perp hv, real_inner_comm u v]
  congr 1
  rw [real_inner_comm w u]
  field_simp
  ring

/-! ### The first paragraph -/

/-- `p·(v_k - t_i v_j) = h(1-t_i) > 0`. -/
theorem inner_edge (F : FaceNormal p h u v w) (ht : ⟪v, w⟫ < 1) :
    ⟪p, w - ⟪v, w⟫ • v⟫ = h * (1 - ⟪v, w⟫) ∧ 0 < h * (1 - ⟪v, w⟫) := by
  refine ⟨?_, mul_pos F.pos (by linarith)⟩
  rw [inner_sub_right, inner_smul_right, F.on₂, F.on₃]; ring

theorem inner_p_tang (F : FaceNormal p h u v w) :
    ⟪p, tang v w⟫ = h * (1 - ⟪v, w⟫) / √(1 - ⟪v, w⟫ ^ 2) := by
  rw [inner_tang, F.on₂, F.on₃]; ring

theorem inner_p_tang_pos (F : FaceNormal p h u v w) (ht : -1 < ⟪v, w⟫) (ht' : ⟪v, w⟫ < 1) :
    0 < ⟪p, tang v w⟫ := by
  rw [inner_p_tang F]
  exact div_pos (inner_edge F ht').2 (Real.sqrt_pos.2 (by nlinarith))

/-- The signed angle has the same value at either endpoint. -/
theorem edgeAngle_symm (F : FaceNormal p h u v w) : edgeAngle v w z p = edgeAngle w v z p := by
  have h1 : ⟪p, tang w v⟫ = ⟪p, tang v w⟫ := by
    rw [inner_tang, inner_tang, F.on₂, F.on₃, real_inner_comm v w]
  unfold edgeAngle; rw [h1]

/-- It lies strictly between `-π/2` and `π/2`. -/
theorem edgeAngle_mem (F : FaceNormal p h u v w) (ht : -1 < ⟪v, w⟫) (ht' : ⟪v, w⟫ < 1) :
    -(π / 2) < edgeAngle v w z p ∧ edgeAngle v w z p < π / 2 := by
  rw [← abs_lt]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (inner_p_tang_pos F ht ht'))

/-- Plane geometry: `(x₂,y₂)` are the coordinates of the direction `(x,y)` measured backward from the
ray at angle `α`. -/
theorem arg_add_arg {x y x₂ y₂ α : ℝ} (hx : 0 < x) (hx₂ : 0 < x₂) (h0 : 0 < α) (h1 : α < π)
    (e1 : x₂ = x * cos α + y * sin α) (e2 : y₂ = x * sin α - y * cos α) :
    Complex.arg ⟨x, y⟩ + Complex.arg ⟨x₂, y₂⟩ = α := by
  have a1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx : 0 < (⟨x, y⟩ : ℂ).re ∨ _))
  have a2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx₂ : 0 < (⟨x₂, y₂⟩ : ℂ).re ∨ _))
  have n1 : (⟨x, y⟩ : ℂ) ≠ 0 := fun h => hx.ne' (congrArg Complex.re h)
  have n2 : (⟨x₂, y₂⟩ : ℂ) ≠ 0 := fun h => hx₂.ne' (congrArg Complex.re h)
  rw [← Complex.arg_mul n1 n2 ⟨by linarith, by linarith⟩]
  have hm : (⟨x, y⟩ : ℂ) * ⟨x₂, y₂⟩ =
      ((x ^ 2 + y ^ 2 : ℝ) : ℂ) * (Complex.cos α + Complex.sin α * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    all_goals
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, e1, e2]
      ring
  rw [hm]
  exact Complex.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith, h1.le⟩

/-! ### The normal of the edge -/

/-- `z·v_i = √D / sin ℓ`, `ℓ = arccos t_i`. -/
theorem inner_sideNormal (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (H : Dots u v w)
    (Z : SideNormal z v w u) :
    ⟪z, u⟫ = √(gramD ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫) / sin (arccos ⟪v, w⟫) := by
  have hs := Real.sqrt_pos.2 H.sq₁
  have hs2 := Real.sq_sqrt H.sq₁.le
  have E := frame_expand hv (tang_norm hv hw H.sq₁) Z.norm (tang_perp hv)
    (by rw [real_inner_comm]; exact Z.perp₁)
    (by rw [real_inner_comm, inner_tang, Z.perp₁, Z.perp₂]; simp) u
  have E2 : ⟪u, u⟫ = ⟪v, u⟫ ^ 2 + ⟪tang v w, u⟫ ^ 2 + ⟪z, u⟫ ^ 2 := by
    conv_lhs => rw [E]
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    rw [← E]; ring
  rw [self_one hu, real_inner_comm u (tang v w), inner_tang, real_inner_comm u v,
    real_inner_comm w u] at E2
  rw [Real.sin_arccos, eq_div_iff hs.ne']
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq H.pos.le (mul_nonneg Z.side.le hs.le)]
  have E3 : ⟪z, u⟫ ^ 2 = 1 - ⟪u, v⟫ ^ 2 - (⟪w, u⟫ - ⟪v, w⟫ * ⟪u, v⟫) ^ 2 / (1 - ⟪v, w⟫ ^ 2) := by
    rw [div_pow, hs2] at E2; linarith
  symm
  calc _ = ⟪z, u⟫ ^ 2 * √(1 - ⟪v, w⟫ ^ 2) ^ 2 := by ring
    _ = _ := by
      rw [hs2, E3]
      have := H.sq₁.ne'
      unfold gramD
      field_simp
      ring

theorem exists_sideNormal (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (H : Dots u v w) :
    ∃ z, SideNormal z v w u := by
  have ht := H.sq₁
  set A := (⟪u, v⟫ - ⟪v, w⟫ * ⟪w, u⟫) / (1 - ⟪v, w⟫ ^ 2) with hA
  set B := (⟪w, u⟫ - ⟪v, w⟫ * ⟪u, v⟫) / (1 - ⟪v, w⟫ ^ 2) with hB
  set q : V3 := u - A • v - B • w with hq
  have e1 : ⟪q, v⟫ = 0 := by
    rw [hq, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, self_one hv,
      real_inner_comm v w, hA, hB]
    simp only [conj_trivial]
    field_simp; ring
  have e2 : ⟪q, w⟫ = 0 := by
    rw [hq, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, self_one hw,
      real_inner_comm w u, hA, hB]
    simp only [conj_trivial]
    field_simp; ring
  have e3 : ⟪q, u⟫ = gramD ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫ / (1 - ⟪v, w⟫ ^ 2) := by
    rw [hq, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, self_one hu,
      real_inner_comm u v, hA, hB]
    simp only [conj_trivial]
    unfold gramD
    field_simp; ring
  have hp : 0 < ⟪q, u⟫ := by rw [e3]; exact div_pos H.pos ht
  have hq0 : q ≠ 0 := by intro h0; rw [h0, inner_zero_left] at hp; exact lt_irrefl _ hp
  have hn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  refine ⟨‖q‖⁻¹ • q, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [inner_smul_left, e1, mul_zero]
  · rw [inner_smul_left, e2, mul_zero]
  · rw [inner_smul_left]; exact mul_pos (inv_pos.2 hn) hp

theorem sideNormal_unique {z' : V3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (H : Dots u v w)
    (Z : SideNormal z v w u) (Z' : SideNormal z' v w u) : z' = z := by
  have E := frame_expand hv (tang_norm hv hw H.sq₁) Z.norm (tang_perp hv)
    (by rw [real_inner_comm]; exact Z.perp₁)
    (by rw [real_inner_comm, inner_tang, Z.perp₁, Z.perp₂]; simp) z'
  rw [real_inner_comm z' v, Z'.perp₁, real_inner_comm z' (tang v w), inner_tang, Z'.perp₁,
    Z'.perp₂] at E
  simp only [mul_zero, sub_zero, zero_div, zero_smul, zero_add] at E
  have hn : |⟪z, z'⟫| = 1 := by
    have := congrArg norm E
    rw [norm_smul, Z'.norm, Z.norm, mul_one] at this
    exact this.symm
  have hp : 0 < ⟪z, z'⟫ := by
    have h1 := Z'.side
    rw [E, inner_smul_left] at h1
    exact pos_of_mul_pos_left h1 Z.side.le
  rw [abs_of_pos hp] at hn
  rw [E, hn, one_smul]

/-! ### The two signed angles at a vertex -/

/-- At the vertex `v` the signed angles from the sides `v w` (positive toward `u`) and `v u` (positive
toward `w`) add to the spherical angle. `p` may fall outside the sector. -/
theorem edgeAngle_add {z₁ z₂ : V3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (H : Dots u v w)
    (F : FaceNormal p h u v w) (Z₁ : SideNormal z₁ v w u) (Z₂ : SideNormal z₂ u v w) :
    edgeAngle v w z₁ p + edgeAngle v u z₂ p = ang ⟪w, u⟫ ⟪u, v⟫ ⟪v, w⟫ := by
  have cvu : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm _ _
  have cuw : ⟪u, w⟫ = ⟪w, u⟫ := real_inner_comm _ _
  have hs1 := Real.sqrt_pos.2 H.sq₁
  have hs3 := Real.sqrt_pos.2 H.sq₃
  have hr := angRange _ _ _ H.rot
  have hc := cosAng _ _ _ H.rot
  have hsn := sinAng _ _ _ H.rot
  rw [gramD_rot] at hsn
  set α := ang ⟪w, u⟫ ⟪u, v⟫ ⟪v, w⟫ with hα
  have hsp := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have h1 : 0 < 1 - ⟪v, u⟫ ^ 2 := by rw [cvu]; exact H.sq₃
  -- the orthonormal frame `v`, `tang v w`, `z₁`
  have frame := frame_expand hv (tang_norm hv hw H.sq₁) Z₁.norm (tang_perp hv)
    (by rw [real_inner_comm]; exact Z₁.perp₁)
    (by rw [real_inner_comm, inner_tang, Z₁.perp₁, Z₁.perp₂]; simp)
  -- the other side: `tang v u = cos α • tang v w + sin α • z₁`
  have a1 : ⟪tang v w, tang v u⟫ = cos α := by
    rw [inner_tang, real_inner_comm u, inner_tang, real_inner_comm v (tang v w), tang_perp hv, hc,
      cvu, cuw]
    field_simp
    ring
  have a2 : ⟪z₁, tang v u⟫ = sin α := by
    rw [inner_tang, Z₁.perp₁, inner_sideNormal hu hv hw H Z₁, hsn, Real.sin_arccos, cvu]
    field_simp
    ring
  have E1 := frame (tang v u)
  rw [tang_perp hv, a1, a2, zero_smul, zero_add] at E1
  -- its normal: `z₂ = sin α • tang v w - cos α • z₁`
  have b1 : ⟪tang v w, z₂⟫ = sin α := by
    have H' : Dots w u v := H.rot.rot
    rw [real_inner_comm, inner_tang, Z₂.perp₂, inner_sideNormal hw hu hv H' Z₂, hsn,
      Real.sin_arccos, gramD_rot, gramD_rot]
    field_simp
    ring
  have b2 : ⟪z₁, z₂⟫ = -cos α := by
    have : ⟪tang v u, z₂⟫ = 0 := by
      rw [real_inner_comm, inner_tang, Z₂.perp₁, Z₂.perp₂]; simp
    rw [E1, inner_add_left, inner_smul_left, inner_smul_left, b1] at this
    simp only [conj_trivial] at this
    have h2 : sin α * (⟪z₁, z₂⟫ + cos α) = 0 := by linarith
    linarith [(mul_eq_zero.1 h2).resolve_left hsp.ne']
  have E2 := frame z₂
  rw [real_inner_comm z₂ v, Z₂.perp₂, b1, b2, zero_smul, zero_add] at E2
  have F' : FaceNormal p h w v u := ⟨F.norm, F.pos, F.on₃, F.on₂, F.on₁⟩
  unfold edgeAngle
  refine arg_add_arg (inner_p_tang_pos F H.lo₁ H.hi₁)
    (inner_p_tang_pos F' (by rw [cvu]; exact H.lo₃) (by rw [cvu]; exact H.hi₃)) hr.1 hr.2 ?_ ?_
  · conv_lhs => rw [E1]
    rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
  · conv_lhs => rw [E2]
    rw [inner_add_right, inner_smul_right, inner_smul_right]; ring

/-- Hence the signed angles are the `b_i = (α_j + α_k - α_i)/2`. -/
theorem edgeAngle_eq_sgnAng (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (H : Dots u v w)
    (F : FaceNormal p h u v w) (Z : SideNormal z v w u) :
    edgeAngle v w z p = sgnAng ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫ := by
  obtain ⟨z₂, Z₂⟩ := exists_sideNormal hw hu hv H.rot.rot
  obtain ⟨z₃, Z₃⟩ := exists_sideNormal hv hw hu H.rot
  have e1 := edgeAngle_add hu hv hw H F Z Z₂
  have e2 := edgeAngle_add hv hw hu H.rot F.rot Z₃ Z
  have e3 := edgeAngle_add hw hu hv H.rot.rot F.rot.rot Z₂ Z₃
  rw [edgeAngle_symm F.rot.rot] at e3
  rw [edgeAngle_symm F.rot, ← edgeAngle_symm F] at e2
  unfold sgnAng
  linarith

/-! ### The direct calculation -/

/-- half the length of the edge -/
theorem half_edge (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ht : -1 < ⟪v, w⟫) (ht' : ⟪v, w⟫ < 1) :
    0 < sin (arccos ⟪v, w⟫ / 2) ∧ 0 < cos (arccos ⟪v, w⟫ / 2) ∧
    ⟪v, w⟫ = 2 * cos (arccos ⟪v, w⟫ / 2) ^ 2 - 1 ∧
    √(1 - ⟪v, w⟫ ^ 2) = 2 * sin (arccos ⟪v, w⟫ / 2) * cos (arccos ⟪v, w⟫ / 2) ∧
    ‖v + w‖ = 2 * cos (arccos ⟪v, w⟫ / 2) := by
  have l0 := Real.arccos_pos.2 ht'
  have l1 : arccos ⟪v, w⟫ < π := by
    refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h' => ?_
    linarith [Real.arccos_eq_pi.1 h']
  have hc : 0 < cos (arccos ⟪v, w⟫ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht2 : ⟪v, w⟫ = 2 * cos (arccos ⟪v, w⟫ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ _ (two_ne_zero), Real.cos_arccos ht.le ht'.le]
  refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), hc, ht2, ?_, ?_⟩
  · rw [← Real.sin_arccos, ← Real.sin_two_mul, mul_div_cancel₀ _ (two_ne_zero)]
  · have : ‖v + w‖ ^ 2 = (2 * cos (arccos ⟪v, w⟫ / 2)) ^ 2 := by
      rw [norm_add_sq_real, hv, hw]; linarith
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

theorem inner_edgeMid (y : V3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ht : -1 < ⟪v, w⟫) (ht' : ⟪v, w⟫ < 1) :
    ⟪y, edgeMid v w⟫ = (⟪y, v⟫ + ⟪y, w⟫) / (2 * cos (arccos ⟪v, w⟫ / 2)) := by
  unfold edgeMid
  rw [(half_edge hv hw ht ht').2.2.2.2, inner_smul_right, inner_add_right]; ring

theorem edgeMid_norm (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ht : -1 < ⟪v, w⟫) (ht' : ⟪v, w⟫ < 1) :
    ‖edgeMid v w‖ = 1 := by
  obtain ⟨-, hc, -, -, hn⟩ := half_edge hv hw ht ht'
  unfold edgeMid
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by rw [hn]; positivity)]

/-- `p = m cos δ + z sin δ` with `cos δ > 0`. Only `p·v = p·w = h > 0` is used. -/
theorem exists_delta (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ht : -1 < ⟪v, w⟫) (ht' : ⟪v, w⟫ < 1)
    (F : FaceNormal p h u v w) (hz : ‖z‖ = 1) (hzv : ⟪z, v⟫ = 0) (hzw : ⟪z, w⟫ = 0) :
    ∃ δ, -(π / 2) < δ ∧ δ < π / 2 ∧ 0 < cos δ ∧ p = cos δ • edgeMid v w + sin δ • z := by
  have hm := edgeMid_norm hv hw ht ht'
  have hmi := fun y : V3 => inner_edgeMid y hv hw ht ht'
  obtain ⟨-, hc, -, -, -⟩ := half_edge hv hw ht ht'
  have hwv : ⟪w, v⟫ = ⟪v, w⟫ := real_inner_comm _ _
  -- the third direction is that of `w - v`, orthogonal to `p`
  have hd : w - v ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0, self_one hv] at ht'
    exact lt_irrefl _ ht'
  have hn := norm_pos_iff.2 hd
  have hpm : ⟪edgeMid v w, p⟫ = h / cos (arccos ⟪v, w⟫ / 2) := by
    rw [real_inner_comm, hmi, F.on₂, F.on₃]; field_simp; ring
  have E := frame_expand (e₁ := edgeMid v w) (e₂ := z) (e₃ := ‖w - v‖⁻¹ • (w - v)) hm hz
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    (by rw [real_inner_comm, hmi, hzv, hzw]; simp)
    (by rw [real_inner_comm, hmi, inner_smul_left, inner_smul_left, inner_sub_left, inner_sub_left,
          self_one hv, self_one hw, hwv]; simp only [conj_trivial]; ring)
    (by rw [inner_smul_right, inner_sub_right, hzv, hzw]; simp) p
  have h3 : ⟪‖w - v‖⁻¹ • (w - v), p⟫ = 0 := by
    rw [real_inner_comm, inner_smul_right, inner_sub_right, F.on₂, F.on₃]; simp
  rw [h3, zero_smul, add_zero] at E
  have hpos : 0 < ⟪edgeMid v w, p⟫ := by rw [hpm]; exact div_pos F.pos hc
  have hsq : ⟪edgeMid v w, p⟫ ^ 2 + ⟪z, p⟫ ^ 2 = 1 := by
    rw [← self_one F.norm]
    conv_rhs => rw [E]
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    rw [← E]; ring
  have hz1 : -1 < ⟪z, p⟫ ∧ ⟪z, p⟫ < 1 := by constructor <;> nlinarith
  have hcos : cos (arcsin ⟪z, p⟫) = ⟪edgeMid v w, p⟫ := by
    rw [Real.cos_arcsin, ← hsq, add_sub_cancel_right, Real.sqrt_sq hpos.le]
  refine ⟨arcsin ⟪z, p⟫, Real.neg_pi_div_two_lt_arcsin.2 hz1.1, Real.arcsin_lt_pi_div_two.2 hz1.2,
    by rw [hcos]; exact hpos, ?_⟩
  rw [hcos, Real.sin_arcsin hz1.1.le hz1.2.le]
  exact E

/-- `tan b_i = tan δ / sin(ℓ/2)`. -/
theorem tan_edgeAngle {δ : ℝ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ht : -1 < ⟪v, w⟫) (ht' : ⟪v, w⟫ < 1)
    (hz : ‖z‖ = 1) (hzv : ⟪z, v⟫ = 0) (hzw : ⟪z, w⟫ = 0)
    (hp : p = cos δ • edgeMid v w + sin δ • z) :
    tan (edgeAngle v w z p) = tan δ / sin (arccos ⟪v, w⟫ / 2) := by
  obtain ⟨hs, hc, h1, h2, -⟩ := half_edge hv hw ht ht'
  have hmi := fun y : V3 => inner_edgeMid y hv hw ht ht'
  have hwv : ⟪w, v⟫ = ⟪v, w⟫ := real_inner_comm _ _
  have hvz : ⟪v, z⟫ = 0 := by rw [real_inner_comm]; exact hzv
  have hwz : ⟪w, z⟫ = 0 := by rw [real_inner_comm]; exact hzw
  have e1 : ⟪p, z⟫ = sin δ := by
    rw [hp, inner_add_left, inner_smul_left, inner_smul_left, self_one hz, real_inner_comm z, hmi,
      hzv, hzw]
    simp
  have pv : ⟪p, v⟫ = cos δ * cos (arccos ⟪v, w⟫ / 2) := by
    rw [hp, inner_add_left, inner_smul_left, inner_smul_left, hzv, real_inner_comm v, hmi,
      self_one hv]
    simp only [conj_trivial]
    field_simp
    linear_combination cos δ * h1
  have pw : ⟪p, w⟫ = cos δ * cos (arccos ⟪v, w⟫ / 2) := by
    rw [hp, inner_add_left, inner_smul_left, inner_smul_left, hzw, real_inner_comm w, hmi,
      self_one hw, hwv]
    simp only [conj_trivial]
    field_simp
    linear_combination cos δ * h1
  -- the tangent component along the edge
  have e2 : ⟪p, tang v w⟫ = cos δ * sin (arccos ⟪v, w⟫ / 2) := by
    rw [inner_tang, pv, pw, h2, div_eq_iff (by positivity)]
    have := Real.sin_sq_add_cos_sq (arccos ⟪v, w⟫ / 2)
    linear_combination (-cos δ * cos (arccos ⟪v, w⟫ / 2)) * h1
      - 2 * cos δ * cos (arccos ⟪v, w⟫ / 2) * this
  unfold edgeAngle
  rw [Complex.tan_arg]
  simp only [e1, e2]
  rw [Real.tan_eq_sin_div_cos, div_div]

/-- `tan δ` from `p·(v_i - v_j) = 0` (with `y = v_i`). -/
theorem tan_delta {δ : ℝ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ht : -1 < ⟪v, w⟫) (ht' : ⟪v, w⟫ < 1)
    (hzv : ⟪z, v⟫ = 0) (hzu : 0 < ⟪z, u⟫) (hδ : 0 < cos δ)
    (hp : p = cos δ • edgeMid v w + sin δ • z) (h0 : ⟪p, u - v⟫ = 0) :
    tan δ = (1 + ⟪v, w⟫ - ⟪w, u⟫ - ⟪u, v⟫) / (2 * cos (arccos ⟪v, w⟫ / 2) * ⟪z, u⟫) := by
  obtain ⟨-, hc, h1, -, -⟩ := half_edge hv hw ht ht'
  rw [inner_sub_right, hp, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_smul_left, hzv, real_inner_comm u, real_inner_comm v (edgeMid v w),
    inner_edgeMid _ hv hw ht ht', inner_edgeMid _ hv hw ht ht', self_one hv,
    real_inner_comm w u] at h0
  simp only [conj_trivial] at h0
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hδ.ne' (by positivity)]
  field_simp at h0
  linarith

/-- The formula for the geometric signed angle, by the direct calculation. -/
theorem edgeAngle_eq_arctan (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (H : Dots u v w)
    (F : FaceNormal p h u v w) (Z : SideNormal z v w u) :
    edgeAngle v w z p =
      arctan ((1 + ⟪v, w⟫ - ⟪w, u⟫ - ⟪u, v⟫) / √(gramD ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫)) := by
  obtain ⟨δ, -, -, hδ, hp⟩ := exists_delta hv hw H.lo₁ H.hi₁ F Z.norm Z.perp₁ Z.perp₂
  obtain ⟨hs, hc, -, h2, -⟩ := half_edge hv hw H.lo₁ H.hi₁
  have hD := H.sqrt_pos
  have hr := edgeAngle_mem (z := z) F H.lo₁ H.hi₁
  have e := tan_edgeAngle hv hw H.lo₁ H.hi₁ Z.norm Z.perp₁ Z.perp₂ hp
  rw [tan_delta hv hw H.lo₁ H.hi₁ Z.perp₁ Z.side hδ hp
    (by rw [inner_sub_right, F.on₁, F.on₂, sub_self]),
    inner_sideNormal hu hv hw H Z, Real.sin_arccos, h2] at e
  rw [← Real.arctan_tan hr.1 hr.2, e]
  congr 1
  field_simp

/-- Lemma "signed", first formula: `b_i = arctan((1 + t_i - t_j - t_k)/√D)`, for a face with an
outward normal. -/
theorem sgnAng_eq_arctan (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (H : Dots u v w)
    (F : FaceNormal p h u v w) :
    sgnAng ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫ =
      arctan ((1 + ⟪v, w⟫ - ⟪w, u⟫ - ⟪u, v⟫) / √(gramD ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫)) := by
  obtain ⟨z, Z⟩ := exists_sideNormal hu hv hw H
  rw [← edgeAngle_eq_sgnAng hu hv hw H F Z, edgeAngle_eq_arctan hu hv hw H F Z]

/-! ### The second face -/

/-- The support inequality of the second face on `v_i` gives `tan δ' ≤ tan δ`. -/
theorem tan_delta_le {δ δ' : ℝ} (hzv : ⟪z, v⟫ = 0) (hzu : 0 < ⟪z, u⟫)
    (hδ : 0 < cos δ) (hδ' : 0 < cos δ')
    (hp : p = cos δ • edgeMid v w + sin δ • z) (hp' : p' = cos δ' • edgeMid v w + sin δ' • z)
    (h0 : ⟪p, u - v⟫ = 0) (h1 : ⟪p', u - v⟫ ≤ 0) : tan δ' ≤ tan δ := by
  rw [hp, inner_add_left, inner_smul_left, inner_smul_left, inner_sub_right z, hzv, sub_zero] at h0
  rw [hp', inner_add_left, inner_smul_left, inner_smul_left, inner_sub_right z, hzv, sub_zero] at h1
  simp only [conj_trivial] at h0 h1
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_le_div_iff₀ hδ' hδ]
  generalize ⟪edgeMid v w, u - v⟫ = q at h0 h1
  have h2 : (sin δ' * cos δ - sin δ * cos δ') * ⟪z, u⟫ ≤ 0 := by
    have := mul_le_mul_of_nonneg_left h1 hδ.le
    linear_combination this - cos δ' * h0
  by_contra h3
  exact absurd h2 (not_le.2 (mul_pos (by linarith) hzu))

/-- The two signed angles at the shared edge, the second with reversed inward sign, have nonnegative
sum. Only the support inequality of the second plane on `v_i` is needed. -/
theorem edgeAngle_pair_nonneg (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ht : -1 < ⟪v, w⟫) (ht' : ⟪v, w⟫ < 1)
    (F : FaceNormal p h u v w) (F' : FaceNormal p' h' x v w) (Z : SideNormal z v w u)
    (S : ⟪p', u⟫ ≤ h') : 0 ≤ edgeAngle v w z p + edgeAngle v w (-z) p' := by
  obtain ⟨δ, -, -, hδ, hp⟩ := exists_delta hv hw ht ht' F Z.norm Z.perp₁ Z.perp₂
  obtain ⟨δ', -, -, hδ', hp'⟩ := exists_delta hv hw ht ht' F' Z.norm Z.perp₁ Z.perp₂
  have hs := (half_edge hv hw ht ht').1
  have hle := tan_delta_le Z.perp₁ Z.side hδ hδ' hp hp'
    (by rw [inner_sub_right, F.on₁, F.on₂, sub_self])
    (by rw [inner_sub_right, F'.on₂]; linarith)
  have r1 := edgeAngle_mem (z := z) F ht ht'
  have r2 := edgeAngle_mem (z := -z) F' ht ht'
  have t1 := tan_edgeAngle hv hw ht ht' Z.norm Z.perp₁ Z.perp₂ hp
  have t2 := tan_edgeAngle (z := -z) (δ := -δ') (p := p') hv hw ht ht'
    (by rw [norm_neg]; exact Z.norm) (by rw [inner_neg_left, Z.perp₁, neg_zero])
    (by rw [inner_neg_left, Z.perp₂, neg_zero])
    (by rw [Real.cos_neg, Real.sin_neg, smul_neg, neg_smul, neg_neg]; exact hp')
  have : tan (-edgeAngle v w (-z) p') ≤ tan (edgeAngle v w z p) := by
    rw [Real.tan_neg, t1, t2, Real.tan_neg, neg_div, neg_neg]
    exact div_le_div_of_nonneg_right hle hs.le
  have := (Real.strictMonoOn_tan.le_iff_le (a := -edgeAngle v w (-z) p') (b := edgeAngle v w z p)
    ⟨by linarith, by linarith⟩ ⟨r1.1, r1.2⟩).1 this
  linarith

/-- Lemma "signed", last statement: across the shared edge `v w` of the faces `u v w` and `x v w`, with
`x` on the other side of the edge from `u`, the two values of `b` opposite the edge have nonnegative sum.
Coplanar faces are allowed. -/
theorem sgnAng_pair_nonneg (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hx : ‖x‖ = 1)
    (H : Dots u v w) (H' : Dots x v w)
    (F : FaceNormal p h u v w) (F' : FaceNormal p' h' x v w)
    (Z : SideNormal z v w u) (O : ⟪z, x⟫ < 0) (S : ⟪p', u⟫ ≤ h') :
    0 ≤ sgnAng ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫ + sgnAng ⟪v, w⟫ ⟪w, x⟫ ⟪x, v⟫ := by
  rw [← edgeAngle_eq_sgnAng hu hv hw H F Z, ← edgeAngle_eq_sgnAng hx hv hw H' F' (Z.neg O)]
  exact edgeAngle_pair_nonneg hv hw H.lo₁ H.hi₁ F F' Z S

/-- Coplanar faces: one supporting plane carries both, and the sum is zero. -/
theorem sgnAng_pair_coplanar (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hx : ‖x‖ = 1)
    (H : Dots u v w) (H' : Dots x v w)
    (F : FaceNormal p h u v w) (F' : FaceNormal p h x v w)
    (Z : SideNormal z v w u) (O : ⟪z, x⟫ < 0) :
    sgnAng ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫ + sgnAng ⟪v, w⟫ ⟪w, x⟫ ⟪x, v⟫ = 0 := by
  rw [← edgeAngle_eq_sgnAng hu hv hw H F Z, ← edgeAngle_eq_sgnAng hx hv hw H' F' (Z.neg O)]
  have h1 := edgeAngle_pair_nonneg hv hw H.lo₁ H.hi₁ F F' Z F.on₁.le
  have h2 := edgeAngle_pair_nonneg hv hw H.lo₁ H.hi₁ F' F (Z.neg O) F'.on₁.le
  rw [neg_neg] at h2
  have e : edgeAngle v w (-z) p = -edgeAngle v w z p := by
    have hc : (⟨⟪p, tang v w⟫, ⟪p, -z⟫⟩ : ℂ) = (starRingEnd ℂ) ⟨⟪p, tang v w⟫, ⟪p, z⟫⟩ := by
      apply Complex.ext <;> simp [inner_neg_right]
    have hr := edgeAngle_mem (z := z) F H.lo₁ H.hi₁
    unfold edgeAngle at hr ⊢
    rw [hc, Complex.arg_conj, ite_eq_right (by intro h; linarith [Real.pi_pos])]
  rw [e]; ring

/-- When the faces are not coplanar, "on the other side of the edge" follows from the two supporting
planes: `x` strictly below the plane of `u v w`, and `u` not above the plane of `x v w`. -/
theorem opposite_side_of_support (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ht : -1 < ⟪v, w⟫) (ht' : ⟪v, w⟫ < 1)
    (F : FaceNormal p h u v w) (F' : FaceNormal p' h' x v w) (Z : SideNormal z v w u)
    (S : ⟪p', u⟫ ≤ h') (S' : ⟪p, x⟫ < h) : ⟪z, x⟫ < 0 := by
  obtain ⟨δ, -, -, hδ, hp⟩ := exists_delta hv hw ht ht' F Z.norm Z.perp₁ Z.perp₂
  obtain ⟨δ', -, -, hδ', hp'⟩ := exists_delta hv hw ht ht' F' Z.norm Z.perp₁ Z.perp₂
  have hle := tan_delta_le Z.perp₁ Z.side hδ hδ' hp hp'
    (by rw [inner_sub_right, F.on₁, F.on₂, sub_self])
    (by rw [inner_sub_right, F'.on₂]; linarith)
  have a : ⟪p, x - v⟫ < 0 := by rw [inner_sub_right, F.on₂]; linarith
  have b : ⟪p', x - v⟫ = 0 := by rw [inner_sub_right, F'.on₁, F'.on₂, sub_self]
  rw [hp, inner_add_left, inner_smul_left, inner_smul_left, inner_sub_right z, Z.perp₁, sub_zero] at a
  rw [hp', inner_add_left, inner_smul_left, inner_smul_left, inner_sub_right z, Z.perp₁, sub_zero] at b
  simp only [conj_trivial] at a b
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_le_div_iff₀ hδ' hδ] at hle
  generalize ⟪edgeMid v w, x - v⟫ = q at a b
  by_contra h3
  have h4 := mul_nonneg (sub_nonneg.2 hle) (not_lt.1 h3)
  have h5 := mul_pos_of_neg_of_neg a (neg_lt_zero.2 hδ')
  have : (sin δ * cos δ' - sin δ' * cos δ) * ⟪z, x⟫
      = (cos δ * q + sin δ * ⟪z, x⟫) * cos δ' - cos δ * (cos δ' * q + sin δ' * ⟪z, x⟫) := by ring
  rw [this, b] at h4
  linarith

/-- Lemma "signed" as a whole, for linearly independent unit vectors: the arctangent formula at the three
corners, `α_i = b_j + b_k`, and the nonnegative sum across the edge `v w` with a second face `x v w`. -/
theorem lemma_signed (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (L : LinearIndependent ℝ ![u, v, w])
    (F : FaceNormal p h u v w) :
    let t₁ := ⟪v, w⟫; let t₂ := ⟪w, u⟫; let t₃ := ⟪u, v⟫
    let D := gramD t₁ t₂ t₃
    sgnAng t₁ t₂ t₃ = arctan ((1 + t₁ - t₂ - t₃) / √D) ∧
    sgnAng t₂ t₃ t₁ = arctan ((1 + t₂ - t₃ - t₁) / √D) ∧
    sgnAng t₃ t₁ t₂ = arctan ((1 + t₃ - t₁ - t₂) / √D) ∧
    ang t₁ t₂ t₃ = sgnAng t₂ t₃ t₁ + sgnAng t₃ t₁ t₂ ∧
    ∀ (x p' z : V3) (h' : ℝ), ‖x‖ = 1 → LinearIndependent ℝ ![x, v, w] → FaceNormal p' h' x v w →
      ⟪p', u⟫ ≤ h' → SideNormal z v w u → ⟪z, x⟫ < 0 →
      0 ≤ sgnAng t₁ t₂ t₃ + sgnAng t₁ ⟪w, x⟫ ⟪x, v⟫ := by
  intro t₁ t₂ t₃ D
  have H := dots_of_linearIndependent hu hv hw L
  have e2 := sgnAng_eq_arctan hv hw hu H.rot F.rot
  have e3 := sgnAng_eq_arctan hw hu hv H.rot.rot F.rot.rot
  rw [gramD_rot] at e2
  rw [gramD_rot, gramD_rot] at e3
  exact ⟨sgnAng_eq_arctan hu hv hw H F, e2, e3, ang_eq_sgn _ _ _,
    fun x p' z h' hx L' F' S Z O =>
      sgnAng_pair_nonneg hu hv hw hx H (dots_of_linearIndependent hx hv hw L') F F' Z O S⟩

end
end KeplerHand.TrigSigned
