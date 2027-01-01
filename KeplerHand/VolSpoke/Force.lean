module

public import KeplerHand.VolSpoke.Defs

/-! Piece FORCE of part VolSpoke: the derivative of the score along the spoke `p`. -/

@[expose] public section

namespace KeplerHand
namespace VolSpoke
open Vol (mm tetG tetW dih axial rad2 perp cc)

/-! ### Differentiation of an angle -/

lemma hd_angle {H R T : ℝ → ℝ} {H' R' T' p : ℝ} (hH : HasDerivAt H H' p)
    (hR : HasDerivAt R R' p) (hT : HasDerivAt T T' p) (Rp : 0 < R p) (Tp : 0 < T p)
    (hD : 0 < R p * T p - H p ^ 2) :
    HasDerivAt (fun s => Real.arccos (H s / Real.sqrt (R s * T s)))
      (-(H' - H p / 2 * (R' / R p + T' / T p)) / Real.sqrt (R p * T p - H p ^ 2)) p := by
  have hRT : 0 < R p * T p := mul_pos Rp Tp
  have hS : 0 < Real.sqrt (R p * T p) := Real.sqrt_pos.2 hRT
  have hS2 : Real.sqrt (R p * T p) ^ 2 = R p * T p := Real.sq_sqrt hRT.le
  have hE : 0 < Real.sqrt (R p * T p - H p ^ 2) := Real.sqrt_pos.2 hD
  have hE2 : Real.sqrt (R p * T p - H p ^ 2) ^ 2 = R p * T p - H p ^ 2 := Real.sq_sqrt hD.le
  have hs := (hR.mul hT).sqrt hRT.ne'
  have hq := hH.div hs hS.ne'
  have hk : R' * T p + R p * T' = Real.sqrt (R p * T p) ^ 2 * (R' / R p + T' / T p) := by
    rw [hS2]; field_simp
  have hy : 1 - (H p / Real.sqrt (R p * T p)) ^ 2
      = (Real.sqrt (R p * T p - H p ^ 2) / Real.sqrt (R p * T p)) ^ 2 := by
    rw [div_pow, div_pow, hE2, hS2]; field_simp
  have hy1 : 0 < 1 - (H p / Real.sqrt (R p * T p)) ^ 2 := by rw [hy]; positivity
  have h1 : H p / Real.sqrt (R p * T p) ≠ -1 := by
    intro h; rw [h] at hy1; norm_num at hy1
  have h2 : H p / Real.sqrt (R p * T p) ≠ 1 := by
    intro h; rw [h] at hy1; norm_num at hy1
  have hc := (Real.hasDerivAt_arccos h1 h2).comp p hq
  refine hc.congr_deriv ?_
  rw [hy, Real.sqrt_sq (by positivity)]
  simp only [Pi.mul_apply]
  rw [hk]
  generalize Real.sqrt (R p * T p) = S at *
  generalize Real.sqrt (R p * T p - H p ^ 2) = D at *
  generalize R' / R p + T' / T p = k at *
  field_simp

/-! ### Derivatives of the ingredients -/

lemma hd_axial (e j p : ℝ) : HasDerivAt (fun s => axial e s j) (p / e) p := by
  have h := (((hasDerivAt_pow 2 p).const_add (e ^ 2)).sub_const (j ^ 2)).div_const (2 * e)
  refine h.congr_deriv ?_
  norm_num
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma hd_rad2 (e j p : ℝ) :
    HasDerivAt (fun s => rad2 e s j) (2 * p - 2 * axial e p j * (p / e)) p := by
  have h := (hasDerivAt_pow 2 p).sub ((hd_axial e j p).pow 2)
  refine h.congr_deriv ?_
  norm_num

lemma hd_perp (e j c d o p : ℝ) :
    HasDerivAt (fun s => perp e s j c d o) (p - p / e * axial e c d) p := by
  have h := ((((hasDerivAt_pow 2 p).add_const (c ^ 2)).sub_const (o ^ 2)).div_const 2).sub
    ((hd_axial e j p).mul_const (axial e c d))
  refine h.congr_deriv ?_
  norm_num

lemma hd_wSq (x p q a b z : ℝ) :
    HasDerivAt (fun s => wSq x s q a b z) (2 * p * EE x p q a b z) p := by
  have h2 := hasDerivAt_pow 2 p
  have d1 := ((h2.add_const (x ^ 2)).sub_const (q ^ 2)).div_const 2
  have d2 := ((h2.add_const (a ^ 2)).sub_const (z ^ 2)).div_const 2
  have h := (((((h2.mul_const (x ^ 2)).mul_const (a ^ 2)).add
    (((d1.const_mul 2).mul d2).mul_const ((x ^ 2 + a ^ 2 - b ^ 2) / 2))).sub
    (h2.mul_const (((x ^ 2 + a ^ 2 - b ^ 2) / 2) ^ 2))).sub
    ((d2.pow 2).const_mul (x ^ 2))).sub ((d1.pow 2).const_mul (a ^ 2))
  refine h.congr_deriv ?_
  unfold EE
  norm_num
  ring

/-! ### Faces -/

lemma rad2_heron {e : ℝ} (he : e ≠ 0) (p j : ℝ) :
    rad2 e p j = ((p + j) ^ 2 - e ^ 2) * (e ^ 2 - (p - j) ^ 2) / (4 * e ^ 2) := by
  unfold rad2 axial; field_simp; ring

lemma rad2_pos {e p j : ℝ} (he : 2 ≤ e) (hp : 2 ≤ p) (hj : 2 ≤ j) (he' : e ^ 2 < 8)
    (hp' : p ^ 2 < 8) (hj' : j ^ 2 < 8) : 0 < rad2 e p j := by
  rw [rad2_heron (by linarith)]
  have h1 : p < 3 := by nlinarith
  have h2 : j < 3 := by nlinarith
  have h3 : 0 < (p + j) ^ 2 - e ^ 2 := by nlinarith
  have h4 : 0 < e ^ 2 - (p - j) ^ 2 := by nlinarith
  positivity

lemma rr_rad2 {e p : ℝ} (he : e ≠ 0) (hp : p ≠ 0) (j : ℝ) :
    rr p e j = e ^ 2 * rad2 e p j / p ^ 2 := by
  unfold rr Uu rad2 axial; field_simp; ring

lemma dih_flip (e p j c d o : ℝ) (he : e ≠ 0) : dih e p j c d o = dih e j p d c o := by
  have h1 : ∀ u v, rad2 e u v = rad2 e v u := by
    intro u v; unfold rad2 axial; field_simp; ring
  have h2 : perp e p j c d o = perp e j p d c o := by
    unfold perp axial; field_simp; ring
  unfold dih; rw [h1 p j, h1 c d, h2]

/-! ### The four edges next to `p` -/

/-- `λ_e` -/
noncomputable def lam (e p j c d o : ℝ) : ℝ :=
  Uu p o c - (1 - Uu p e j) * (hh e p j c d o / rr p e j)

lemma lam_key {e p : ℝ} (he : e ≠ 0) (hp : p ≠ 0) (j c d o : ℝ) :
    rad2 e p j * (1 - axial e c d / e - Uu p o c)
      = perp e p j c d o * (1 - axial e p j / e)
        - (1 - Uu p e j) * p ^ 2 * hh e p j c d o / e ^ 2 := by
  unfold rad2 perp hh axial Uu; field_simp; ring

lemma lam_eq {e p : ℝ} (he : e ≠ 0) (hp : p ≠ 0) (j c d o T : ℝ) (hR : rad2 e p j ≠ 0) :
    (p - p / e * axial e c d) - perp e p j c d o / 2 *
      ((2 * p - 2 * axial e p j * (p / e)) / rad2 e p j + 0 / T) = p * lam e p j c d o := by
  have k := lam_key he hp j c d o
  unfold lam
  rw [rr_rad2 he hp]
  generalize rad2 e p j = R at *
  generalize perp e p j c d o = H at *
  generalize hh e p j c d o = h at *
  generalize axial e p j = A at *
  generalize axial e c d = B at *
  generalize Uu p o c = V at *
  generalize Uu p e j = U at *
  field_simp at k ⊢
  linear_combination (2 * p) * k

lemma tet_pos {e p j c d o W : ℝ} (he : 0 < e) (hW : 0 < W) (h : tetW e p j c d o = W) :
    0 < rad2 e p j * rad2 e c d - perp e p j c d o ^ 2 ∧
    Real.sqrt (rad2 e p j * rad2 e c d - perp e p j c d o ^ 2) = W / e := by
  unfold tetW at h
  have h2 : Real.sqrt (rad2 e p j * rad2 e c d - perp e p j c d o ^ 2) = W / e := by
    rw [← h]; field_simp
  exact ⟨Real.sqrt_pos.1 (by rw [h2]; positivity), h2⟩

lemma T_pos {R T H : ℝ} (hR : 0 < R) (h : 0 < R * T - H ^ 2) : 0 < T := by
  by_contra hT
  nlinarith [mul_nonneg hR.le (neg_nonneg.2 (not_lt.1 hT)), sq_nonneg H]

lemma hd_side {e p j c d o W : ℝ} (he : 0 < e) (hp : 0 < p) (hW : 0 < W)
    (h : tetW e p j c d o = W) (hR : 0 < rad2 e p j) :
    HasDerivAt (fun s => dih e s j c d o) (-(p * e * lam e p j c d o) / W) p := by
  obtain ⟨h1, h2⟩ := tet_pos he hW h
  have hT := T_pos hR h1
  have hd := hd_angle (T := fun _ => rad2 e c d) (hd_perp e j c d o p) (hd_rad2 e j p)
    (hasDerivAt_const p _) hR hT h1
  refine hd.congr_deriv ?_
  rw [lam_eq he.ne' hp.ne' j c d o _ hR.ne', h2]
  field_simp

/-! ### The opposite edge -/

lemma hd_opp {b q z x a p W : ℝ} (hb : 0 < b) (hW : 0 < W)
    (h : tetW b q z x a p = W) (hR : 0 < rad2 b q z) :
    HasDerivAt (fun s => dih b q z x a s) (p * b / W) p := by
  obtain ⟨h1, h2⟩ := tet_pos hb hW h
  have hT := T_pos hR h1
  have hH : HasDerivAt (fun s => perp b q z x a s) (-p) p := by
    have h := (((hasDerivAt_pow 2 p).const_sub (q ^ 2 + x ^ 2)).div_const 2).sub_const
      (axial b q z * axial b x a)
    refine h.congr_deriv ?_
    norm_num
    ring
  have hd := hd_angle (R := fun _ => rad2 b q z) (T := fun _ => rad2 b x a) hH
    (hasDerivAt_const p _) (hasDerivAt_const p _) hR hT h1
  refine hd.congr_deriv ?_
  rw [h2]
  simp only [zero_div, add_zero, mul_zero, sub_zero, neg_neg]
  field_simp

/-! ### The edge `p` itself (Schläfli) -/

lemma hd_Uu {p : ℝ} (hp : p ≠ 0) (y j : ℝ) :
    HasDerivAt (fun s => Uu s y j) ((1 - 2 * Uu p y j) / p) p := by
  have h := (((hasDerivAt_pow 2 p).add_const (y ^ 2)).sub_const (j ^ 2)).div
    ((hasDerivAt_pow 2 p).const_mul 2) (by positivity)
  refine h.congr_deriv ?_
  unfold Uu
  norm_num
  field_simp

lemma hd_rr {p : ℝ} (hp : p ≠ 0) (y j : ℝ) :
    HasDerivAt (fun s => rr s y j) (-(2 * p * Uu p y j * (1 - Uu p y j))) p := by
  have h := ((hasDerivAt_pow 2 p).mul ((hd_Uu hp y j).pow 2)).const_sub (y ^ 2)
  refine h.congr_deriv ?_
  norm_num
  field_simp
  ring

lemma hd_hh {p : ℝ} (hp : p ≠ 0) (x q a b z : ℝ) :
    HasDerivAt (fun s => hh x s q a b z)
      (p * (-1 + Uu p x q + Uu p z a - 2 * Uu p x q * Uu p z a)) p := by
  have h := (((hasDerivAt_pow 2 p).const_sub (q ^ 2 + a ^ 2 - b ^ 2)).div_const 2).add
    (((hasDerivAt_pow 2 p).mul (hd_Uu hp x q)).mul (hd_Uu hp z a))
  refine h.congr_deriv ?_
  norm_num
  field_simp
  ring

lemma rad2_p {p : ℝ} (hp : p ≠ 0) (x q : ℝ) : rad2 p x q = rr p x q := by
  unfold rad2 rr axial Uu; field_simp

lemma rad2_p' {p : ℝ} (hp : p ≠ 0) (z a : ℝ) : rad2 p a z = rr p z a := by
  unfold rad2 rr axial Uu; field_simp; ring

lemma perp_p {p : ℝ} (hp : p ≠ 0) (x q a b z : ℝ) : perp p x q a z b = hh x p q a b z := by
  unfold perp hh axial Uu; field_simp; ring

lemma face_id {p : ℝ} (hp : p ≠ 0) (y j : ℝ) :
    y ^ 2 * (1 - Uu p y j) + j ^ 2 * Uu p y j
      = rr p y j + p ^ 2 * Uu p y j * (1 - Uu p y j) := by
  unfold rr Uu; field_simp; ring

lemma schl_poly {p : ℝ} (hp : p ≠ 0) (x q a b z : ℝ) :
    p ^ 2 * (-1 + Uu p x q + Uu p z a - 2 * Uu p x q * Uu p z a) - 2 * hh x p q a b z
      = b ^ 2 - (x ^ 2 * Uu p z a + q ^ 2 * (1 - Uu p z a) + z ^ 2 * Uu p x q
          + a ^ 2 * (1 - Uu p x q)) := by
  unfold hh Uu; field_simp; ring

lemma schl_alg {p r t : ℝ} (hp : p ≠ 0) (hr : r ≠ 0) (ht : t ≠ 0) (U V h x q a b z : ℝ)
    (f1 : x ^ 2 * (1 - U) + q ^ 2 * U = r + p ^ 2 * U * (1 - U))
    (f2 : z ^ 2 * (1 - V) + a ^ 2 * V = t + p ^ 2 * V * (1 - V))
    (f3 : p ^ 2 * (-1 + U + V - 2 * U * V) - 2 * h
      = b ^ 2 - (x ^ 2 * V + q ^ 2 * (1 - V) + z ^ 2 * U + a ^ 2 * (1 - U))) :
    p * (p * (-1 + U + V - 2 * U * V) - h / 2 *
        (-(2 * p * U * (1 - U)) / r + -(2 * p * V * (1 - V)) / t))
      = b ^ 2 - (x ^ 2 * (V - (1 - U) * (h / r)) + q ^ 2 * (1 - V - U * (h / r))
          + z ^ 2 * (U - (1 - V) * (h / t)) + a ^ 2 * (1 - U - V * (h / t))) := by
  have e1 : r * (h / r) = h := by field_simp
  have e2 : t * (h / t) = h := by field_simp
  have e3 : h / 2 * (-(2 * p * U * (1 - U)) / r + -(2 * p * V * (1 - V)) / t)
      = -(p * U * (1 - U) * (h / r)) - p * V * (1 - V) * (h / t) := by field_simp; ring
  rw [e3]
  linear_combination f3 - (h / r) * f1 - (h / t) * f2 - e1 - e2

/-- the sum `∑ i² λ_i` -/
noncomputable def lsum (x p q a b z : ℝ) : ℝ :=
  x ^ 2 * (Uu p z a - (1 - Uu p x q) * (hh x p q a b z / rr p x q))
    + q ^ 2 * (1 - Uu p z a - Uu p x q * (hh x p q a b z / rr p x q))
    + z ^ 2 * (Uu p x q - (1 - Uu p z a) * (hh x p q a b z / rr p z a))
    + a ^ 2 * (1 - Uu p x q - Uu p z a * (hh x p q a b z / rr p z a))

lemma hd_p {x p q a b z W : ℝ} (hp : 0 < p) (hW : 0 < W)
    (h : tetW p x q a z b = W) (hR : 0 < rad2 p x q) :
    HasDerivAt (fun s => dih s x q a z b) (-(b ^ 2 - lsum x p q a b z) / W) p := by
  obtain ⟨h1, h2⟩ := tet_pos hp hW h
  have hT := T_pos hR h1
  rw [rad2_p hp.ne', rad2_p' hp.ne', perp_p hp.ne'] at h1 h2
  rw [rad2_p hp.ne'] at hR
  rw [rad2_p' hp.ne'] at hT
  have hd := hd_angle (hd_hh hp.ne' x q a b z) (hd_rr hp.ne' x q) (hd_rr hp.ne' z a) hR hT h1
  have hev : (fun s => dih s x q a z b) =ᶠ[nhds p]
      (fun s => Real.arccos (hh x s q a b z / Real.sqrt (rr s x q * rr s z a))) := by
    filter_upwards [lt_mem_nhds hp] with s hs
    unfold dih
    rw [rad2_p hs.ne', rad2_p' hs.ne', perp_p hs.ne']
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have k := schl_alg hp.ne' hR.ne' hT.ne' _ _ (hh x p q a b z) x q a b z
    (face_id hp.ne' x q) (face_id hp.ne' z a) (schl_poly hp.ne' x q a b z)
  have k' : b ^ 2 - lsum x p q a b z = _ := k.symm
  rw [h2, k']
  field_simp

/-! ### The tangent -/

lemma cot_anti : AntitoneOn (fun u : ℝ => u * Real.cos u / Real.sin u) (Set.Ioo 0 Real.pi) := by
  have hd : ∀ u ∈ Set.Ioo 0 Real.pi, HasDerivAt (fun u : ℝ => u * Real.cos u / Real.sin u)
      ((Real.sin u * Real.cos u - u) / Real.sin u ^ 2) u := by
    intro u hu
    have hs := Real.sin_pos_of_mem_Ioo hu
    have h := ((hasDerivAt_id u).mul (Real.hasDerivAt_cos u)).div (Real.hasDerivAt_sin u) hs.ne'
    refine h.congr_deriv ?_
    simp only [id, Pi.mul_apply]
    congr 1
    linear_combination (-u) * Real.sin_sq_add_cos_sq u
  refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) ?_ ?_
  · intro u hu; rw [interior_Ioo] at hu
    exact (hd u hu).differentiableAt.differentiableWithinAt
  · intro u hu; rw [interior_Ioo] at hu
    rw [(hd u hu).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have h := Real.sin_lt (x := 2 * u) (by linarith [hu.1])
    rw [Real.sin_two_mul] at h
    linarith

lemma tangent_u {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Real.pi) :
    Real.sin u * u ≤ (1 / 2 + 2 * Real.pi / (3 * Real.sqrt 3))
      - (1 + Real.pi / (3 * Real.sqrt 3)) * Real.cos u := by
  set k := Real.pi / (3 * Real.sqrt 3) with hk
  have hpi := Real.pi_pos
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h33 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk2 : 2 * Real.pi / (3 * Real.sqrt 3) = 2 * k := by rw [hk]; ring
  have hkc : Real.pi / 3 * Real.cos (Real.pi / 3) / Real.sin (Real.pi / 3) = k := by
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three, hk]; field_simp
  have hks : Real.sin (Real.pi / 3) * (Real.pi / 3) = 3 / 2 * k := by
    rw [Real.sin_pi_div_three, hk]; field_simp; linear_combination h33
  let G : ℝ → ℝ := fun u => (1 / 2 + 2 * k) - (1 + k) * Real.cos u - Real.sin u * u
  have hd : ∀ v, HasDerivAt G (k * Real.sin v - v * Real.cos v) v := by
    intro v
    have h := (((Real.hasDerivAt_cos v).const_mul (1 + k)).const_sub (1 / 2 + 2 * k)).sub
      ((Real.hasDerivAt_sin v).mul (hasDerivAt_id v))
    refine h.congr_deriv ?_
    simp only [id]; ring
  have hc : Continuous G := by fun_prop
  have hdf : Differentiable ℝ G := fun v => (hd v).differentiableAt
  have hG0 : G (Real.pi / 3) = 0 := by
    simp only [G]; rw [hks, Real.cos_pi_div_three]; ring
  have hm : Real.pi / 3 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith⟩
  have key : 0 ≤ G u := by
    rw [← hG0]
    rcases le_total u (Real.pi / 3) with hu | hu
    · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 3)) hc.continuousOn
        hdf.differentiableOn ?_ ⟨h0, hu⟩ ⟨by positivity, le_rfl⟩ hu
      intro v hv; rw [interior_Icc] at hv
      have hv' : v ∈ Set.Ioo 0 Real.pi := ⟨hv.1, by linarith [hv.2]⟩
      have hs := Real.sin_pos_of_mem_Ioo hv'
      have h := cot_anti hv' hm hv.2.le
      simp only [hkc] at h
      rw [le_div_iff₀ hs] at h
      rw [(hd v).deriv]; linarith
    · refine monotoneOn_of_deriv_nonneg (convex_Icc (Real.pi / 3) Real.pi) hc.continuousOn
        hdf.differentiableOn ?_ ⟨le_rfl, by linarith⟩ ⟨hu, h1⟩ hu
      intro v hv; rw [interior_Icc] at hv
      have hv' : v ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hv.1], hv.2⟩
      have hs := Real.sin_pos_of_mem_Ioo hv'
      have h := cot_anti hm hv' hv.1.le
      simp only [hkc] at h
      rw [div_le_iff₀ hs] at h
      rw [(hd v).deriv]; linarith
  rw [hk2]
  simp only [G] at key
  linarith

lemma tangent_y {y : ℝ} (h0 : -1 ≤ y) (h1 : y ≤ 1) :
    Real.sqrt (1 - y ^ 2) * Real.arccos y ≤ (1 / 2 + 2 * Real.pi / (3 * Real.sqrt 3))
      - (1 + Real.pi / (3 * Real.sqrt 3)) * y := by
  have h := tangent_u (Real.arccos_nonneg y) (Real.arccos_le_pi y)
  rwa [Real.sin_arccos, Real.cos_arccos h0 h1] at h

lemma theta_p_bound {r t h m : ℝ} (hr : 0 < r) (ht : 0 < t) (hD : 0 < r * t - h ^ 2)
    (hm : 0 < m) :
    m * (Real.sqrt (r * t - h ^ 2) * Real.arccos (h / Real.sqrt (r * t)))
      ≤ m * (1 / 2 + 2 * Real.pi / (3 * Real.sqrt 3)) / 2 * (10 / 13 * r + 13 / 10 * t)
        - m * (1 + Real.pi / (3 * Real.sqrt 3)) * h := by
  have hrt : 0 < r * t := mul_pos hr ht
  have hS : 0 < Real.sqrt (r * t) := Real.sqrt_pos.2 hrt
  have hS2 : Real.sqrt (r * t) ^ 2 = r * t := Real.sq_sqrt hrt.le
  have hc2 : 0 < 1 / 2 + 2 * Real.pi / (3 * Real.sqrt 3) := by positivity
  have hy : r * t - h ^ 2 = Real.sqrt (r * t) ^ 2 * (1 - (h / Real.sqrt (r * t)) ^ 2) := by
    rw [mul_sub, div_pow, mul_div_cancel₀ _ (by positivity), hS2]; ring
  have hy2 : (h / Real.sqrt (r * t)) ^ 2 ≤ 1 := by
    rw [div_pow, hS2, div_le_one hrt]; linarith
  have hy3 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hy2)
  have ht1 := tangent_y hy3.1 hy3.2
  have hsq : Real.sqrt (r * t - h ^ 2)
      = Real.sqrt (r * t) * Real.sqrt (1 - (h / Real.sqrt (r * t)) ^ 2) := by
    rw [hy, Real.sqrt_mul (by positivity), Real.sqrt_sq hS.le]
  have hSh : Real.sqrt (r * t) * (h / Real.sqrt (r * t)) = h := by field_simp
  have ham : Real.sqrt (r * t) ≤ (10 / 13 * r + 13 / 10 * t) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (10 / 13 * r - 13 / 10 * t)]
  rw [hsq]
  generalize Real.sqrt (1 - (h / Real.sqrt (r * t)) ^ 2) = Q at *
  generalize Real.arccos (h / Real.sqrt (r * t)) = θ at *
  generalize h / Real.sqrt (r * t) = y at *
  generalize Real.sqrt (r * t) = S at *
  generalize 1 / 2 + 2 * Real.pi / (3 * Real.sqrt 3) = c2 at *
  generalize 1 + Real.pi / (3 * Real.sqrt 3) = c1 at *
  have e1 := mul_le_mul_of_nonneg_left ht1 (mul_pos hm hS).le
  have e2 := mul_le_mul_of_nonneg_left ham (mul_pos hm hc2).le
  subst hSh
  linarith

/-! ### Coefficients -/

lemma cc_eq (i : ℝ) : cc i = al + mm * i - mm * max (i - 2.52) 0 := by
  unfold cc al
  have : max (2.52 - i) 0 = 2.52 - i + max (i - 2.52) 0 := by
    rcases le_total i 2.52 with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [this]; ring

lemma hd_cc {p : ℝ} (hp : p < 2.52) : HasDerivAt cc mm p := by
  have h : HasDerivAt (fun s => al + mm * s) mm p := by
    simpa using ((hasDerivAt_id p).const_mul mm).const_add al
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hp] with s hs
  rw [cc_eq, max_eq_right (by linarith)]; ring

/-! ### Assembly -/

lemma assemble {p W E m α θ B Cc : ℝ} (hp : 0 < p) (hW : 0 < W)
    (x q a b z lx lq la lz dx dq da db dz ηx ηb : ℝ)
    (hdb : 0 ≤ db + ηb) (hb : 0 ≤ b)
    (hθ : m * (W / p * θ) ≤ Cc) (hB : B = -Cc) :
    p * (E / 6 - α * b * (1 - b / p)
        + (α * (1 - x / p) - (dx + ηx)) * x * lx + (α * (1 - q / p) - dq) * q * lq
        + (α * (1 - z / p) - dz) * z * lz + (α * (1 - a / p) - da) * a * la + B)
      ≤ W * (2 * p * E / (2 * W) / 6
        - ((α + m * x - dx) * (-(p * x * lx) / W) + (α + m * z - dz) * (-(p * z * lz) / W)
          + (m * θ + (α + m * p) * (-(b ^ 2 - (x ^ 2 * lx + q ^ 2 * lq + z ^ 2 * lz
              + a ^ 2 * la)) / W))
          + (α + m * q - dq) * (-(p * q * lq) / W) + (α + m * a - da) * (-(p * a * la) / W)
          + (α + m * b - db) * (p * b / W))
        + ηx * (-(p * x * lx) / W) + ηb * (p * b / W)) := by
  have e : W * (2 * p * E / (2 * W) / 6
        - ((α + m * x - dx) * (-(p * x * lx) / W) + (α + m * z - dz) * (-(p * z * lz) / W)
          + (m * θ + (α + m * p) * (-(b ^ 2 - (x ^ 2 * lx + q ^ 2 * lq + z ^ 2 * lz
              + a ^ 2 * la)) / W))
          + (α + m * q - dq) * (-(p * q * lq) / W) + (α + m * a - da) * (-(p * a * la) / W)
          + (α + m * b - db) * (p * b / W))
        + ηx * (-(p * x * lx) / W) + ηb * (p * b / W))
      = p * E / 6
        - ((α + m * x - dx) * (-(p * x * lx)) + (α + m * z - dz) * (-(p * z * lz))
          + (m * W * θ + (α + m * p) * (-(b ^ 2 - (x ^ 2 * lx + q ^ 2 * lq + z ^ 2 * lz
              + a ^ 2 * la))))
          + (α + m * q - dq) * (-(p * q * lq)) + (α + m * a - da) * (-(p * a * la))
          + (α + m * b - db) * (p * b))
        + ηx * (-(p * x * lx)) + ηb * (p * b) := by
    field_simp
  have e2 : p * (E / 6 - α * b * (1 - b / p)
        + (α * (1 - x / p) - (dx + ηx)) * x * lx + (α * (1 - q / p) - dq) * q * lq
        + (α * (1 - z / p) - dz) * z * lz + (α * (1 - a / p) - da) * a * la + B)
      = p * E / 6 - α * b * (p - b)
        + (α * (p - x) - p * (dx + ηx)) * x * lx + (α * (p - q) - p * dq) * q * lq
        + (α * (p - z) - p * dz) * z * lz + (α * (p - a) - p * da) * a * la + p * B := by
    field_simp
  have e3 : p * (m * (W / p * θ)) = m * W * θ := by field_simp
  have h1 := mul_le_mul_of_nonneg_left hθ hp.le
  rw [e3] at h1
  have h2 : 0 ≤ p * b * (db + ηb) := by positivity
  rw [e, e2, hB]
  linarith

lemma lam_z (p x q a b z : ℝ) : lam z p a q b x
    = Uu p x q - (1 - Uu p z a) * (hh x p q a b z / rr p z a) := by
  have : hh z p a q b x = hh x p q a b z := by unfold hh; ring
  unfold lam; rw [this]

lemma Uu_flip {p : ℝ} (hp : p ≠ 0) (y j : ℝ) : Uu p j y = 1 - Uu p y j := by
  unfold Uu; field_simp; ring
lemma rr_flip {p : ℝ} (hp : p ≠ 0) (y j : ℝ) : rr p j y = rr p y j := by
  unfold rr Uu; field_simp; ring

lemma lam_a {p : ℝ} (hp : p ≠ 0) (x q a b z : ℝ) : lam a p z x b q
    = 1 - Uu p x q - Uu p z a * (hh x p q a b z / rr p z a) := by
  have : hh a p z x b q = hh x p q a b z := by unfold hh Uu; field_simp; ring
  unfold lam; rw [this, Uu_flip hp x q, Uu_flip hp z a, rr_flip hp z a]; ring

lemma lam_q {p : ℝ} (hp : p ≠ 0) (x q a b z : ℝ) : lam q p x z b a
    = 1 - Uu p z a - Uu p x q * (hh x p q a b z / rr p x q) := by
  have : hh q p x z b a = hh x p q a b z := by unfold hh Uu; field_simp; ring
  unfold lam; rw [this, Uu_flip hp x q, Uu_flip hp z a, rr_flip hp x q]; ring

theorem force_of (h1 : WPos) (h2 : TetWEq) : Force := by
  intro _ hm ηx ηb x p q a b z hok p2 p252 hηx hηb
  have hw := h1 x p q a b z hok p2 (by nlinarith)
  obtain ⟨⟨x2, x8⟩, ⟨q2, q8⟩, ⟨a2, a8⟩, ⟨b2, b8⟩, ⟨z2, z8⟩⟩ := hok
  have p8 : p ^ 2 < 8 := by nlinarith
  have hp : 0 < p := by linarith
  obtain ⟨W, hWd⟩ : ∃ W, W = Real.sqrt (wSq x p q a b z) := ⟨_, rfl⟩
  have hW : 0 < W := by rw [hWd]; exact Real.sqrt_pos.2 hw
  have wx : tetW x p q a b z = W := by rw [h2 _ _ _ _ _ _ (by linarith), hWd]
  have wz : tetW z p a q b x = W := by
    rw [h2 _ _ _ _ _ _ (by linarith), hWd]; congr 1; unfold wSq; ring
  have wa : tetW a p z x b q = W := by
    rw [h2 _ _ _ _ _ _ (by linarith), hWd]; congr 1; unfold wSq; ring
  have wq : tetW q p x z b a = W := by
    rw [h2 _ _ _ _ _ _ (by linarith), hWd]; congr 1; unfold wSq; ring
  have wb : tetW b q z x a p = W := by
    rw [h2 _ _ _ _ _ _ (by linarith), hWd]; congr 1; unfold wSq; ring
  have wp : tetW p x q a z b = W := by
    rw [h2 _ _ _ _ _ _ (by linarith), hWd]; congr 1; unfold wSq; ring
  have dx := hd_side (by linarith) hp hW wx (rad2_pos x2 p2 q2 x8 p8 q8)
  have dz := hd_side (by linarith) hp hW wz (rad2_pos z2 p2 a2 z8 p8 a8)
  have da := hd_side (by linarith) hp hW wa (rad2_pos a2 p2 z2 a8 p8 z8)
  have dq' := hd_side (by linarith) hp hW wq (rad2_pos q2 p2 x2 q8 p8 x8)
  have dq : HasDerivAt (fun s => dih q x s b z a) _ p :=
    dq'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
      dih_flip q x s b z a (by linarith))
  have db := hd_opp (by linarith) hW wb (rad2_pos b2 q2 z2 b8 q8 z8)
  have dp := hd_p hp hW wp (rad2_pos p2 x2 q2 p8 x8 q8)
  have dW : HasDerivAt (fun s => tetW x s q a b z) (2 * p * EE x p q a b z / (2 * W)) p := by
    have h := (hd_wSq x p q a b z).sqrt hw.ne'
    rw [← hWd] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
      h2 _ _ _ _ _ _ (by linarith))
  have dF := ((((dW.div_const 6).add_const (2 * Real.pi * k₁)).sub
    (((((dx.const_mul (cc x)).add (dz.const_mul (cc z))).add ((hd_cc p252).mul dp)).add
      (dq.const_mul (cc q))).add (da.const_mul (cc a)) |>.add (db.const_mul (cc b)))).add
    (dx.const_mul ηx)).add (db.const_mul ηb)
  refine ⟨_, dF, ?_⟩
  obtain ⟨hD, hDW⟩ := tet_pos hp hW wp
  have hR := rad2_pos p2 x2 q2 p8 x8 q8
  have hT := T_pos hR hD
  have hθ := theta_p_bound hR hT hD hm
  rw [hDW] at hθ
  have hdih : Real.arccos (perp p x q a z b / Real.sqrt (rad2 p x q * rad2 p a z))
      = dih p x q a z b := rfl
  rw [hdih, rad2_p hp.ne', rad2_p' hp.ne', perp_p hp.ne'] at hθ
  have hcp : cc p = al + mm * p := by
    rw [cc_eq, max_eq_right (by linarith)]; ring
  rw [wx, hcp, cc_eq x, cc_eq z, cc_eq q, cc_eq a, cc_eq b, lam_z p x q a b z,
    lam_a hp.ne' x q a b z, lam_q hp.ne' x q a b z]
  have hdb : 0 ≤ mm * max (b - 2.52) 0 + ηb := by positivity
  have fin := assemble (E := EE x p q a b z) (α := al) hp hW x q a b z
    (Uu p z a - (1 - Uu p x q) * (hh x p q a b z / rr p x q))
    (1 - Uu p z a - Uu p x q * (hh x p q a b z / rr p x q))
    (1 - Uu p x q - Uu p z a * (hh x p q a b z / rr p z a))
    (Uu p x q - (1 - Uu p z a) * (hh x p q a b z / rr p z a))
    (mm * max (x - 2.52) 0) (mm * max (q - 2.52) 0) (mm * max (a - 2.52) 0)
    (mm * max (b - 2.52) 0) (mm * max (z - 2.52) 0) ηx ηb hdb (by linarith) hθ rfl
  refine le_trans (le_of_eq ?_) (fin.trans (le_of_eq ?_))
  · unfold Phi ph₁ ph₂; ring
  · unfold lam lsum; rfl

end VolSpoke
end KeplerHand
