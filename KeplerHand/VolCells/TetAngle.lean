module

public import KeplerHand.VolCells.Defs

/-! Chapter 23, Section 1: the angles of a tetrahedron as densities.

`tetEdge`: a small ball centred at the midpoint of the edge `A C` meets the open tetrahedron
`A B C D` in volume `dih · (2/3) ε³`, `dih` being the dihedral angle at `A C`.
`tetSolid`: a small ball centred at `A` meets it in volume `(Σ dih - π) · ε³/3`, the sum being over
the three edges at `A` (Girard's formula).

Argument. In cylindrical coordinates about the line `A C`, with the first axis along the
perpendicular component of `B - A` and the second on the side of `D`, the open wedge at `A C` is
exactly `{0 < arg < dih}`; `CylPreserving` and `CylWedge` then give its share of a ball centred on
the line (`wedge_vol`). Near the midpoint of `A C` the tetrahedron is this wedge. Near `A` it is the
cone of points with three positive coordinates. The three planes through `A` cut the ball, up to a
null set, into eight cones, and opposite cones have equal volume; so the three wedges at `A` add up
to twice the cone plus half the ball. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators
namespace KeplerHand.Vol
noncomputable section

/-- The open wedge at the edge `A C` between `B` and `D`. -/
def Wdg (A B C D : V3) : Set V3 :=
  {z | ∃ s β δ : ℝ, 0 < β ∧ 0 < δ ∧ z = A + s • (C - A) + β • (B - A) + δ • (D - A)}

lemma linInd_of_aff {A B C D : V3} (h : AffineIndependent ℝ ![A, B, C, D]) :
    LinearIndependent ℝ ![C - A, B - A, D - A] := by
  have h1 := (affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)).1 h
  let e : Fin 3 → {x : Fin 4 // x ≠ 0} := ![⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]
  have he : Function.Injective e := by decide
  have h2 := h1.comp e he
  convert h2 using 1
  funext i
  fin_cases i <;> rfl

/-- An orthonormal basis in which `u, v, w` are triangular with positive diagonal. -/
lemma tet_exists_frame {u v w : V3} (h : LinearIndependent ℝ ![u, v, w]) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ V3) (a p q r s t : ℝ), 0 < a ∧ 0 < q ∧ 0 < t ∧
      u = a • b 0 ∧ v = p • b 0 + q • b 1 ∧ w = r • b 0 + s • b 1 + t • b 2 := by
  classical
  have hc : Module.finrank ℝ V3 = Fintype.card (Fin 3) := by simp
  let f : Fin 3 → V3 := ![u, v, w]
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hc f
  have hz : ∀ i j : Fin 3, i < j → inner ℝ (b j) (f i) = 0 := fun i j hij =>
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hc f hij
  have hd : ∀ i : Fin 3, 0 < inner ℝ (b i) (f i) := by
    intro i
    have hne := InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ) i h
    have hn : InnerProductSpace.gramSchmidtNormed ℝ f i ≠ 0 := by
      intro h0
      have := InnerProductSpace.gramSchmidtNormed_unit_length (𝕜 := ℝ) i h
      rw [show InnerProductSpace.gramSchmidtNormed ℝ ![u, v, w] i = 0 from h0] at this
      simp at this
    have hb : b i = InnerProductSpace.gramSchmidtNormed ℝ f i :=
      InnerProductSpace.gramSchmidtOrthonormalBasis_apply hc hn
    have hin : inner ℝ (InnerProductSpace.gramSchmidt ℝ f i) (f i) =
        ‖InnerProductSpace.gramSchmidt ℝ f i‖ ^ 2 := by
      conv_lhs => rw [InnerProductSpace.gramSchmidt_def'' ℝ f i]
      rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero, real_inner_self_eq_norm_sq]
      intro j hj
      rw [inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℝ f
        (Finset.mem_Iio.1 hj).ne', mul_zero]
    have hp : 0 < ‖InnerProductSpace.gramSchmidt ℝ f i‖ := norm_pos_iff.2 hne
    rw [hb, InnerProductSpace.gramSchmidtNormed, real_inner_smul_left, hin]
    simp only [RCLike.ofReal_real_eq_id, id]
    positivity
  have hx : ∀ x : V3, x = inner ℝ (b 0) x • b 0 + inner ℝ (b 1) x • b 1 + inner ℝ (b 2) x • b 2 := by
    intro x
    have := b.sum_repr' x
    rw [Fin.sum_univ_three] at this
    exact this.symm
  refine ⟨b, inner ℝ (b 0) u, inner ℝ (b 0) v, inner ℝ (b 1) v, inner ℝ (b 0) w, inner ℝ (b 1) w,
    inner ℝ (b 2) w, hd 0, hd 1, hd 2, ?_, ?_, hx w⟩
  · have h1 : inner ℝ (b 1) u = 0 := hz 0 1 (by decide)
    have h2 : inner ℝ (b 2) u = 0 := hz 0 2 (by decide)
    have := hx u
    rw [h1, h2] at this
    simpa using this
  · have h2 : inner ℝ (b 2) v = 0 := hz 1 2 (by decide)
    have := hx v
    rw [h2] at this
    simpa using this

lemma norm_sq_frame (b : OrthonormalBasis (Fin 3) ℝ V3) (x y z : ℝ) :
    ‖x • b 0 + y • b 1 + z • b 2‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  have h := b.sum_sq_norm_inner_right (x • b 0 + y • b 1 + z • b 2)
  rw [← h, Fin.sum_univ_three]
  simp [inner_add_right, inner_smul_right, b.inner_eq_ite]

lemma frame_inj (b : OrthonormalBasis (Fin 3) ℝ V3) {x y z x' y' z' : ℝ}
    (h : x • b 0 + y • b 1 + z • b 2 = x' • b 0 + y' • b 1 + z' • b 2) :
    x = x' ∧ y = y' ∧ z = z' := by
  have h0 : (x - x') • b 0 + (y - y') • b 1 + (z - z') • b 2 = 0 := by
    linear_combination (norm := module) h
  have := norm_sq_frame b (x - x') (y - y') (z - z')
  rw [h0, norm_zero] at this
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y'), sq_nonneg (z - z')]

/-- `dih` in the frame. -/
lemma dih_frame {A B C D : V3} {b : OrthonormalBasis (Fin 3) ℝ V3} {a p q r s t : ℝ}
    (ha : 0 < a) (hq : 0 < q) (ht : 0 < t) (hu : C - A = a • b 0)
    (hv : B - A = p • b 0 + q • b 1) (hw : D - A = r • b 0 + s • b 1 + t • b 2) :
    at4 dih A B C D = Complex.arg ⟨s, t⟩ := by
  have e1 : dist A C ^ 2 = a ^ 2 := by
    rw [dist_comm, dist_eq_norm, hu, ← add_zero (a ^ 2)]
    have := norm_sq_frame b a 0 0
    simpa using this
  have e1' : dist A C = a := by
    exact (pow_left_inj₀ dist_nonneg ha.le two_ne_zero).1 e1
  have e2 : dist A B ^ 2 = p ^ 2 + q ^ 2 := by
    rw [dist_comm, dist_eq_norm, hv]
    have := norm_sq_frame b p q 0
    simpa using this
  have e3 : dist A D ^ 2 = r ^ 2 + s ^ 2 + t ^ 2 := by
    rw [dist_comm, dist_eq_norm, hw]
    exact norm_sq_frame b r s t
  have e4 : dist B C ^ 2 = (p - a) ^ 2 + q ^ 2 := by
    rw [dist_eq_norm, show B - C = (p - a) • b 0 + q • b 1 + (0 : ℝ) • b 2 by
      linear_combination (norm := module) hv - hu, norm_sq_frame]
    ring
  have e5 : dist C D ^ 2 = (r - a) ^ 2 + s ^ 2 + t ^ 2 := by
    rw [dist_comm, dist_eq_norm, show D - C = (r - a) • b 0 + s • b 1 + t • b 2 by
      linear_combination (norm := module) hw - hu, norm_sq_frame]
  have e6 : dist B D ^ 2 = (r - p) ^ 2 + (s - q) ^ 2 + t ^ 2 := by
    rw [dist_comm, dist_eq_norm, show D - B = (r - p) • b 0 + (s - q) • b 1 + t • b 2 by
      linear_combination (norm := module) hw - hv, norm_sq_frame]
  have a1 : axial (dist A C) (dist A B) (dist B C) = p := by
    unfold axial; rw [e2, e4, e1']; field_simp; ring
  have a2 : axial (dist A C) (dist A D) (dist C D) = r := by
    unfold axial; rw [e3, e5, e1']; field_simp; ring
  unfold at4 dih perp rad2
  rw [a1, a2, e2, e3, e6, Complex.arg_of_im_pos (show 0 < (⟨s, t⟩ : ℂ).im from ht)]
  congr 1
  have hn : ‖(⟨s, t⟩ : ℂ)‖ = Real.sqrt (s ^ 2 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  rw [hn, show (p ^ 2 + q ^ 2 - p ^ 2) * (r ^ 2 + s ^ 2 + t ^ 2 - r ^ 2) =
    q ^ 2 * (s ^ 2 + t ^ 2) by ring, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le]
  have : 0 < Real.sqrt (s ^ 2 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp
  ring

/-- The angles between `0` and `arg ω`. -/
lemma arg_mem_iff {ω : ℂ} (hω : 0 < ω.im) (z : ℂ) :
    Complex.arg z ∈ Set.Ioo 0 (Complex.arg ω) ↔ 0 < z.im ∧ 0 < z.re * ω.im - z.im * ω.re := by
  have hw0 : ω ≠ 0 := by rintro rfl; simp at hω
  have hwn : 0 < ‖ω‖ := norm_pos_iff.2 hw0
  have w1 : 0 ≤ ω.arg := Complex.arg_nonneg_iff.2 hω.le
  have w2 : ω.arg ≤ Real.pi := Complex.arg_le_pi _
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have z1 := Complex.neg_pi_lt_arg z
  have z2 := Complex.arg_le_pi z
  have key : z.re * ω.im - z.im * ω.re = ‖z‖ * ‖ω‖ * Real.sin (ω.arg - z.arg) := by
    rw [Real.sin_sub, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hz, Complex.cos_arg hw0]
    field_simp
  have him : z.im = ‖z‖ * Real.sin z.arg := by rw [Complex.sin_arg]; field_simp
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [him]; exact mul_pos hzn (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))
    · exact mul_pos (mul_pos hzn hwn) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · rintro ⟨h1, h2⟩
    have h3 : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 h1.le
    have h4 : z.arg ≠ 0 := by
      intro h0; rw [him, h0] at h1; simp at h1
    refine ⟨lt_of_le_of_ne h3 (Ne.symm h4), ?_⟩
    by_contra hcon
    push Not at hcon
    have : Real.sin (ω.arg - z.arg) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hzn hwn).le this
    linarith

/-- The share of a wedge in a ball centred on its edge. -/
lemma wedge_vol (hP : CylPreserving) (hW : CylWedge) {A B C D : V3}
    (h : AffineIndependent ℝ ![A, B, C, D]) (κ ε : ℝ) (hε : 0 < ε) :
    volume (Wdg A B C D ∩ Metric.ball (A + κ • (C - A)) ε) =
      ENNReal.ofReal (at4 dih A B C D * (2 / 3 * ε ^ 3)) := by
  obtain ⟨b, a, p, q, r, s, t, ha, hq, ht, hu, hv, hw⟩ := tet_exists_frame (linInd_of_aff h)
  rw [dih_frame ha hq ht hu hv hw]
  set P := A + κ • (C - A) with hPdef
  set ω : ℂ := ⟨s, t⟩ with hω
  have hωim : 0 < ω.im := ht
  let R : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 < ε ^ 2}
  have hR : MeasurableSet R :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hball : cylMap P b ⁻¹' Metric.ball P ε = {x : ℝ × ℂ | (x.1, ‖x.2‖) ∈ R} := by
    ext x
    have e : cylMap P b x - P = x.1 • b 0 + x.2.re • b 1 + x.2.im • b 2 := by
      unfold cylMap; abel
    have hn : ‖x.2‖ ^ 2 = x.2.re ^ 2 + x.2.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_ofPred_eq, R]
    rw [e, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero, norm_sq_frame, hn, add_assoc]
  have hwed : cylMap P b ⁻¹' Wdg A B C D = {x : ℝ × ℂ | Complex.arg x.2 ∈ Set.Ioo 0 ω.arg} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [arg_mem_iff hωim]
    constructor
    · rintro ⟨σ, β, δ, hβ, hδ, he⟩
      have he2 : (κ * a + x.1) • b 0 + x.2.re • b 1 + x.2.im • b 2 =
          (σ * a + β * p + δ * r) • b 0 + (β * q + δ * s) • b 1 + (δ * t) • b 2 := by
        have he' := he
        rw [hu, hv, hw] at he'
        unfold cylMap at he'
        rw [hPdef, hu] at he'
        linear_combination (norm := module) he'
      obtain ⟨-, h2, h3⟩ := frame_inj b he2
      rw [h2, h3]
      refine ⟨mul_pos hδ ht, ?_⟩
      simp only [hω]
      have : (β * q + δ * s) * t - δ * t * s = β * (q * t) := by ring
      rw [this]; positivity
    · rintro ⟨h1, h2⟩
      simp only [hω] at h2
      refine ⟨(κ * a + x.1 - (x.2.re * t - x.2.im * s) / (q * t) * p - x.2.im / t * r) / a,
        (x.2.re * t - x.2.im * s) / (q * t), x.2.im / t, by positivity, by positivity, ?_⟩
      rw [hu, hv, hw]
      unfold cylMap
      rw [hPdef, hu]
      match_scalars <;> field_simp <;> ring
  have hmW : MeasurableSet (Metric.ball P ε) := Metric.isOpen_ball.measurableSet
  have hcont : Continuous (cylMap P b) := by unfold cylMap; fun_prop
  -- the map is a bijection, so measurability of the wedge can be read off in coordinates
  have hWopen : MeasurableSet (Wdg A B C D) := by
    let g : V3 → ℝ × ℂ := fun z =>
      (inner ℝ (b 0) (z - P), ⟨inner ℝ (b 1) (z - P), inner ℝ (b 2) (z - P)⟩)
    have hg : Measurable g := by
      have h1 : Continuous fun z : V3 => (inner ℝ (b 1) (z - P) : ℝ) := by fun_prop
      have h2 : Continuous fun z : V3 => (inner ℝ (b 2) (z - P) : ℝ) := by fun_prop
      have h0 : Continuous fun z : V3 => (inner ℝ (b 0) (z - P) : ℝ) := by fun_prop
      have h3 : Continuous fun z : V3 =>
          (⟨inner ℝ (b 1) (z - P), inner ℝ (b 2) (z - P)⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)
      exact (h0.prodMk h3).measurable
    have hgi : ∀ z, cylMap P b (g z) = z := by
      intro z
      have := b.sum_repr' (z - P)
      rw [Fin.sum_univ_three] at this
      simp only [cylMap, g]
      rw [add_assoc, add_assoc, ← add_assoc (_ • b 0), this]; abel
    have : Wdg A B C D = g ⁻¹' (cylMap P b ⁻¹' Wdg A B C D) := by
      ext z; simp only [Set.mem_preimage, hgi]
    rw [this, hwed]
    exact hg ((Complex.measurable_arg.comp measurable_snd) measurableSet_Ioo)
  have hpre := hP P b
  have v1 : volume (Wdg A B C D ∩ Metric.ball P ε) =
      volume {x : ℝ × ℂ | (x.1, ‖x.2‖) ∈ R ∧ Complex.arg x.2 ∈ Set.Ioo 0 ω.arg} := by
    rw [← hpre.measure_preimage (hWopen.inter hmW).nullMeasurableSet, Set.preimage_inter, hball,
      hwed, Set.inter_comm]
    rfl
  have v2 : volume {x : ℝ × ℂ | (x.1, ‖x.2‖) ∈ R} = ENNReal.ofReal (ε ^ 3 * (Real.pi * 4 / 3)) := by
    rw [← hball, hpre.measure_preimage hmW.nullMeasurableSet, EuclideanSpace.volume_ball_fin_three,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hε.le]
  have hω0 : 0 ≤ ω.arg := Complex.arg_nonneg_iff.2 hωim.le
  have key := hW R (Set.Ioo 0 ω.arg) hR measurableSet_Ioo (fun x hx =>
    ⟨by linarith [hx.1, Real.pi_pos], hx.2.le.trans (Complex.arg_le_pi _)⟩)
  rw [← v1, v2, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hω0] at key
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have : ENNReal.ofReal (ω.arg * (2 / 3 * ε ^ 3)) * ENNReal.ofReal (2 * Real.pi) =
      ENNReal.ofReal (ω.arg * (ε ^ 3 * (Real.pi * 4 / 3))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [← this] at key
  exact (ENNReal.mul_left_inj (by simpa using h2pi) ENNReal.ofReal_ne_top).1 key

/-- Linear coordinates in the three edges at `A`. -/
lemma exists_coords {u v w : V3} (h : LinearIndependent ℝ ![u, v, w]) :
    ∃ γ β δ : V3 →ₗ[ℝ] ℝ, (∀ x, x = γ x • u + β x • v + δ x • w) ∧
      ∀ s b d : ℝ, γ (s • u + b • v + d • w) = s ∧ β (s • u + b • v + d • w) = b ∧
        δ (s • u + b • v + d • w) = d := by
  let e := basisOfLinearIndependentOfCardEqFinrank h (by simp)
  have e0 : e 0 = u := by simp [e]
  have e1 : e 1 = v := by simp [e]
  have e2 : e 2 = w := by simp [e]
  refine ⟨e.coord 0, e.coord 1, e.coord 2, ?_, ?_⟩
  · intro x
    have := e.sum_repr x
    rw [Fin.sum_univ_three, e0, e1, e2] at this
    exact this.symm
  · intro s b d
    rw [← e0, ← e1, ← e2]
    refine ⟨?_, ?_, ?_⟩ <;> simp [Module.Basis.coord_apply]

section coords
variable {A B C D : V3} {γ β δ : V3 →ₗ[ℝ] ℝ}

lemma openTet_eq (hx : ∀ x, x = γ x • (C - A) + β x • (B - A) + δ x • (D - A))
    (hc : ∀ s b d : ℝ, γ (s • (C - A) + b • (B - A) + d • (D - A)) = s ∧
      β (s • (C - A) + b • (B - A) + d • (D - A)) = b ∧
      δ (s • (C - A) + b • (B - A) + d • (D - A)) = d) :
    openTet A B C D = {z | 0 < γ (z - A) ∧ 0 < β (z - A) ∧ 0 < δ (z - A) ∧
      γ (z - A) + β (z - A) + δ (z - A) < 1} := by
  ext z
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc', hd, hs, rfl⟩
    have e : a • A + b • B + c • C + d • D - A = c • (C - A) + b • (B - A) + d • (D - A) := by
      obtain rfl : a = 1 - b - c - d := by linarith
      module
    obtain ⟨h1, h2, h3⟩ := hc c b d
    simp only [Set.mem_ofPred_eq]
    rw [e, h1, h2, h3]
    exact ⟨hc', hb, hd, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨1 - γ (z - A) - β (z - A) - δ (z - A), β (z - A), γ (z - A), δ (z - A), by linarith,
      h2, h1, h3, by ring, ?_⟩
    have := hx (z - A)
    linear_combination (norm := module) this

lemma wdg_eq (hx : ∀ x, x = γ x • (C - A) + β x • (B - A) + δ x • (D - A))
    (hc : ∀ s b d : ℝ, γ (s • (C - A) + b • (B - A) + d • (D - A)) = s ∧
      β (s • (C - A) + b • (B - A) + d • (D - A)) = b ∧
      δ (s • (C - A) + b • (B - A) + d • (D - A)) = d) :
    Wdg A B C D = {z | 0 < β (z - A) ∧ 0 < δ (z - A)} := by
  ext z
  constructor
  · rintro ⟨s, b, d, hb, hd, rfl⟩
    have e : A + s • (C - A) + b • (B - A) + d • (D - A) - A =
      s • (C - A) + b • (B - A) + d • (D - A) := by abel
    obtain ⟨h1, h2, h3⟩ := hc s b d
    simp only [Set.mem_ofPred_eq]
    rw [e, h2, h3]
    exact ⟨hb, hd⟩
  · rintro ⟨h2, h3⟩
    refine ⟨γ (z - A), β (z - A), δ (z - A), h2, h3, ?_⟩
    have := hx (z - A)
    linear_combination (norm := module) this

end coords

theorem tetEdge (hP : CylPreserving) (hW : CylWedge) : TetEdge := by
  intro A B C D h
  obtain ⟨γ, β, δ, hx, hc⟩ := exists_coords (linInd_of_aff h)
  have cγ := γ.continuous_of_finiteDimensional
  have cβ := β.continuous_of_finiteDimensional
  have cδ := δ.continuous_of_finiteDimensional
  let U : Set V3 := {z | 0 < γ (z - A) ∧ γ (z - A) + β (z - A) + δ (z - A) < 1}
  have o1 : IsOpen {z : V3 | 0 < γ (z - A)} := isOpen_lt (by fun_prop) (by fun_prop)
  have o2 : IsOpen {z : V3 | γ (z - A) + β (z - A) + δ (z - A) < 1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hU : IsOpen U := o1.inter o2
  have hm : midpoint ℝ A C = A + (1 / 2 : ℝ) • (C - A) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have hmU : midpoint ℝ A C ∈ U := by
    have e : midpoint ℝ A C - A =
        (1 / 2 : ℝ) • (C - A) + (0 : ℝ) • (B - A) + (0 : ℝ) • (D - A) := by rw [hm]; module
    obtain ⟨h1, h2, h3⟩ := hc (1 / 2) 0 0
    simp only [U, Set.mem_ofPred_eq]
    rw [e, h1, h2, h3]
    norm_num
  obtain ⟨ε₀, h0, hsub⟩ := Metric.isOpen_iff.1 hU _ hmU
  refine ⟨ε₀, h0, fun ε hε hlt => ?_⟩
  rw [← wedge_vol hP hW h (1 / 2) ε hε, ← hm, openTet_eq hx hc, wdg_eq hx hc]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨-, h2, h3, -⟩, hz⟩
    exact ⟨⟨h2, h3⟩, hz⟩
  · rintro ⟨⟨h2, h3⟩, hz⟩
    obtain ⟨h1, h4⟩ := hsub (Metric.ball_subset_ball hlt.le hz)
    exact ⟨⟨h1, h2, h3, h4⟩, hz⟩

/-- A plane through `A` is null. -/
lemma plane_null (A : V3) {f : V3 →ₗ[ℝ] ℝ} (hf : f ≠ 0) : volume {z : V3 | f (z - A) = 0} = 0 := by
  have h1 : volume ((LinearMap.ker f : Submodule ℝ V3) : Set V3) = 0 :=
    Measure.addHaar_submodule _ _ (fun h => hf (LinearMap.ker_eq_top.1 h))
  have h2 := measure_preimage_add_right (volume : Measure V3) (-A)
    ((LinearMap.ker f : Submodule ℝ V3) : Set V3)
  rw [h1] at h2
  rw [← h2]
  congr 1

/-- A plane through `A` cuts a set of finite volume in two. -/
lemma cut (A : V3) {f : V3 →ₗ[ℝ] ℝ} (hf : f ≠ 0) (X : Set V3) (hX : volume X ≠ ⊤) :
    volume.real X = volume.real (X ∩ {z | 0 < f (z - A)}) +
      volume.real (X ∩ {z | f (z - A) < 0}) := by
  have cf := f.continuous_of_finiteDimensional
  have hm : MeasurableSet {z : V3 | 0 < f (z - A)} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  rw [← measureReal_inter_add_sdiff (μ := volume) (s := X) hm hX]
  congr 1
  apply measureReal_congr
  have hn : ∀ᵐ z ∂(volume : Measure V3), f (z - A) ≠ 0 := by
    rw [ae_iff]; simpa using plane_null A hf
  filter_upwards [hn] with z hz
  change (z ∈ X ∧ ¬ 0 < f (z - A)) ↔ (z ∈ X ∧ f (z - A) < 0)
  exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne (not_lt.1 h) hz, fun h => h.not_gt⟩

/-- Reflection in `A`. -/
lemma refl_vol (A : V3) (X Y : Set V3) (hY : MeasurableSet Y)
    (h : ∀ z, z ∈ X ↔ A + A - z ∈ Y) : volume.real X = volume.real Y := by
  have hp := Measure.measurePreserving_sub_left (volume : Measure V3) (A + A)
  have : X = (fun z => A + A - z) ⁻¹' Y := Set.ext h
  rw [this, measureReal_def, measureReal_def, hp.measure_preimage hY.nullMeasurableSet]

theorem tetSolid_real (hP : CylPreserving) (hW : CylWedge) (A B C D : V3)
    (h : AffineIndependent ℝ ![A, B, C, D]) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      volume.real (openTet A B C D ∩ Metric.ball A ε) = at4 solidA A B C D * (ε ^ 3 / 3) := by
  have hind := linInd_of_aff h
  obtain ⟨γ, β, δ, hx, hc⟩ := exists_coords hind
  have cγ := γ.continuous_of_finiteDimensional
  have cβ := β.continuous_of_finiteDimensional
  have cδ := δ.continuous_of_finiteDimensional
  let U : Set V3 := {z | γ (z - A) + β (z - A) + δ (z - A) < 1}
  have hU : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨ε₀, h0, hsub⟩ := Metric.isOpen_iff.1 hU A (by simp [U])
  refine ⟨ε₀, h0, fun ε hε hlt => ?_⟩
  set Q := Metric.ball A ε with hQ
  have hQfin : volume Q ≠ ⊤ := measure_ball_lt_top.ne
  have fin : ∀ X : Set V3, volume (Q ∩ X) ≠ ⊤ := fun X =>
    ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hγ0 : γ ≠ 0 := by rintro rfl; simpa using (hc 1 0 0).1
  have hβ0 : β ≠ 0 := by rintro rfl; simpa using (hc 0 1 0).2.1
  have hδ0 : δ ≠ 0 := by rintro rfl; simpa using (hc 0 0 1).2.2
  -- the three wedges at `A`
  have wAC : Wdg A B C D = {z | 0 < β (z - A) ∧ 0 < δ (z - A)} := wdg_eq hx hc
  have wAB : Wdg A C B D = {z | 0 < γ (z - A) ∧ 0 < δ (z - A)} :=
    wdg_eq (γ := β) (β := γ) (δ := δ) (fun x => by
      have := hx x; linear_combination (norm := module) this)
      (fun s b d => by
        rw [show s • (B - A) + b • (C - A) + d • (D - A) =
          b • (C - A) + s • (B - A) + d • (D - A) by abel]
        exact ⟨(hc b s d).2.1, (hc b s d).1, (hc b s d).2.2⟩)
  have wAD : Wdg A B D C = {z | 0 < β (z - A) ∧ 0 < γ (z - A)} :=
    wdg_eq (γ := δ) (β := β) (δ := γ) (fun x => by
      have := hx x; linear_combination (norm := module) this)
      (fun s b d => by
        rw [show s • (D - A) + b • (B - A) + d • (C - A) =
          d • (C - A) + b • (B - A) + s • (D - A) by abel]
        exact ⟨(hc d b s).2.2, (hc d b s).2.1, (hc d b s).1⟩)
  have iAB : AffineIndependent ℝ ![A, C, B, D] := by
    have := h.comp_embedding (⟨![0, 2, 1, 3], by decide⟩ : Fin 4 ↪ Fin 4)
    convert this using 1; funext i; fin_cases i <;> rfl
  have iAD : AffineIndependent ℝ ![A, B, D, C] := by
    have := h.comp_embedding (⟨![0, 1, 3, 2], by decide⟩ : Fin 4 ↪ Fin 4)
    convert this using 1; funext i; fin_cases i <;> rfl
  have vol' : ∀ {B C D : V3}, AffineIndependent ℝ ![A, B, C, D] →
      volume.real (Q ∩ Wdg A B C D) = at4 dih A B C D * (2 / 3 * ε ^ 3) := by
    intro B C D h
    have := wedge_vol hP hW h 0 ε hε
    rw [zero_smul, add_zero, Set.inter_comm] at this
    rw [measureReal_def, this, ENNReal.toReal_ofReal]
    exact mul_nonneg (Real.arccos_nonneg _) (by positivity)
  have v1 := vol' h
  have v2 := vol' iAB
  have v3 := vol' iAD
  rw [wAC] at v1; rw [wAB] at v2; rw [wAD] at v3
  have hball : volume.real Q = ε ^ 3 * (Real.pi * 4 / 3) := by
    rw [measureReal_def, hQ, EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hε.le,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hmem : ∀ z, z ∈ Q ↔ A + A - z ∈ Q := by
    intro z
    rw [hQ, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, ← norm_neg (z - A)]
    rw [show A + A - z - A = -(z - A) by abel]
  have hneg : ∀ (f : V3 →ₗ[ℝ] ℝ) (z : V3), f (A + A - z - A) = -f (z - A) := by
    intro f z; rw [show A + A - z - A = -(z - A) by abel, map_neg]
  -- cones
  let Pγ : Set V3 := {z | 0 < γ (z - A)}
  let Nγ : Set V3 := {z | γ (z - A) < 0}
  let Pβ : Set V3 := {z | 0 < β (z - A)}
  let Nβ : Set V3 := {z | β (z - A) < 0}
  let Pδ : Set V3 := {z | 0 < δ (z - A)}
  let Nδ : Set V3 := {z | δ (z - A) < 0}
  have mQ : MeasurableSet Q := Metric.isOpen_ball.measurableSet
  have mNβ : MeasurableSet Nβ := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have mNγ : MeasurableSet Nγ := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have mPδ : MeasurableSet Pδ := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have mPγ : MeasurableSet Pγ := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  -- lunes
  have l1 : volume.real (Q ∩ {z | 0 < β (z - A) ∧ 0 < δ (z - A)}) =
      volume.real (Q ∩ Pβ ∩ Pγ ∩ Pδ) + volume.real (Q ∩ Pβ ∩ Nγ ∩ Pδ) := by
    rw [cut A hγ0 _ (fin _)]
    congr 2 <;> ext z <;> simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pβ, Pγ, Pδ, Nγ] <;> tauto
  have l2 : volume.real (Q ∩ {z | 0 < γ (z - A) ∧ 0 < δ (z - A)}) =
      volume.real (Q ∩ Pβ ∩ Pγ ∩ Pδ) + volume.real (Q ∩ Nβ ∩ Pγ ∩ Pδ) := by
    rw [cut A hβ0 _ (fin _)]
    congr 2 <;> ext z <;> simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pβ, Pγ, Pδ, Nβ] <;> tauto
  have l3 : volume.real (Q ∩ {z | 0 < β (z - A) ∧ 0 < γ (z - A)}) =
      volume.real (Q ∩ Pβ ∩ Pγ ∩ Pδ) + volume.real (Q ∩ Pβ ∩ Pγ ∩ Nδ) := by
    rw [cut A hδ0 _ (fin _)]
    congr 2 <;> ext z <;> simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pβ, Pγ, Pδ, Nδ] <;> tauto
  -- half ball
  have b1 : volume.real Q = volume.real (Q ∩ Pβ) + volume.real (Q ∩ Nβ) := cut A hβ0 _ hQfin
  have b2 : volume.real (Q ∩ Pβ) = volume.real (Q ∩ Nβ) :=
    refl_vol A _ _ (mQ.inter mNβ) fun z => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pβ, Nβ, hneg, ← hmem, neg_lt_zero]
  have b3 : volume.real (Q ∩ Pβ) = volume.real (Q ∩ Pβ ∩ Pγ) + volume.real (Q ∩ Pβ ∩ Nγ) :=
    cut A hγ0 _ (fin _)
  have fin2 : ∀ X Y : Set V3, volume (Q ∩ X ∩ Y) ≠ ⊤ := fun X Y => by
    rw [Set.inter_assoc]; exact fin _
  have b4 : volume.real (Q ∩ Pβ ∩ Pγ) =
      volume.real (Q ∩ Pβ ∩ Pγ ∩ Pδ) + volume.real (Q ∩ Pβ ∩ Pγ ∩ Nδ) := cut A hδ0 _ (fin2 _ _)
  have b5 : volume.real (Q ∩ Pβ ∩ Nγ) =
      volume.real (Q ∩ Pβ ∩ Nγ ∩ Pδ) + volume.real (Q ∩ Pβ ∩ Nγ ∩ Nδ) := cut A hδ0 _ (fin2 _ _)
  have b6 : volume.real (Q ∩ Pβ ∩ Nγ ∩ Nδ) = volume.real (Q ∩ Nβ ∩ Pγ ∩ Pδ) :=
    refl_vol A _ _ (((mQ.inter mNβ).inter mPγ).inter mPδ) fun z => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pβ, Nβ, Pγ, Nγ, Pδ, Nδ, hneg, ← hmem,
        neg_lt_zero, neg_pos]
  -- the cone is the tetrahedron near `A`
  have hcone : openTet A B C D ∩ Q = Q ∩ Pβ ∩ Pγ ∩ Pδ := by
    rw [openTet_eq hx hc]
    ext z
    constructor
    · rintro ⟨⟨h1, h2, h3, -⟩, hz⟩
      exact ⟨⟨⟨hz, h2⟩, h1⟩, h3⟩
    · rintro ⟨⟨⟨hz, h2⟩, h1⟩, h3⟩
      exact ⟨⟨h1, h2, h3, hsub (Metric.ball_subset_ball hlt.le hz)⟩, hz⟩
  have hs : at4 solidA A B C D =
      at4 dih A B C D + at4 dih A C B D + at4 dih A B D C - Real.pi := by
    unfold at4 solidA
    rw [dist_comm C B, dist_comm D C]
  have hfin : volume.real (Q ∩ Pβ ∩ Pγ ∩ Pδ) = at4 solidA A B C D * (ε ^ 3 / 3) := by
    rw [hs]
    linarith
  rw [hcone, hfin]

theorem tetSolid (hP : CylPreserving) (hW : CylWedge) : TetSolid := by
  intro A B C D h
  obtain ⟨ε₀, h0, H⟩ := tetSolid_real hP hW A B C D h
  refine ⟨ε₀, h0, fun ε hε hlt => ?_⟩
  rw [← H ε hε hlt, measureReal_def, ENNReal.ofReal_toReal]
  exact ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne

end
end KeplerHand.Vol
