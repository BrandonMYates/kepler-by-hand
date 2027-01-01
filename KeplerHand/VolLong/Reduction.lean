module

public import KeplerHand.VolLong.RegionDefs
public import KeplerHand.VolSector.GeomScore

/-! Chapter 23, section 7, "The regions": two or three long edges reduce to the regions of
`RegionDefs.lean`. `A₂`: shorten the short edges by Lemma (spokes)(c). `A₃`: the long edges contain
no triangle, so they meet in one corner or form a path; the moment of inertia bounds the lengths. -/

@[expose] public section

open Real
namespace KeplerHand.Vol.Long

/-! ### The score in the squared lengths -/

theorem ang6_sq (x p q a b z : ℝ) :
    ang6 (x ^ 2) (p ^ 2) (q ^ 2) (a ^ 2) (b ^ 2) (z ^ 2) = dih x p q a b z := by
  have r : ∀ p q : ℝ, fR (x ^ 2) (p ^ 2) (q ^ 2) = rad2 x p q := fun p q => by
    unfold fR rad2 axial; rw [div_pow]; ring
  have h : fH (x ^ 2) (p ^ 2) (q ^ 2) (a ^ 2) (b ^ 2) (z ^ 2) = perp x p q a b z := by
    unfold fH perp axial; rw [div_mul_div_comm]; ring
  unfold ang6 dih; rw [r, r, h]

theorem Ws_sq {x : ℝ} (hx : 0 < x) (p q a b z : ℝ) :
    Ws ![x ^ 2, p ^ 2, q ^ 2, a ^ 2, b ^ 2, z ^ 2] = tetW x p q a b z := by
  have k : ∀ u, x * √u = √(x ^ 2 * u) := fun u => by
    rw [sqrt_mul (sq_nonneg _), sqrt_sq hx.le]
  unfold tetW; rw [k]
  show √(W2 (x ^ 2) (p ^ 2) (q ^ 2) (a ^ 2) (b ^ 2) (z ^ 2)) = _
  congr 1
  unfold W2 rad2 perp axial
  field_simp
  ring

theorem th0_sq (x p q a b z : ℝ) :
    th 0 ![x ^ 2, p ^ 2, q ^ 2, a ^ 2, b ^ 2, z ^ 2] = dih x p q a b z := ang6_sq x p q a b z

theorem Gs_sq {x p q a b z : ℝ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < z) :
    Gs ![x ^ 2, p ^ 2, q ^ 2, a ^ 2, b ^ 2, z ^ 2] = tetG x p q a b z := by
  have t1 : th 1 ![x ^ 2, p ^ 2, q ^ 2, a ^ 2, b ^ 2, z ^ 2] = dih p x q a z b :=
    ang6_sq p x q a z b
  have t2 : th 2 ![x ^ 2, p ^ 2, q ^ 2, a ^ 2, b ^ 2, z ^ 2] = dih q x p b z a :=
    ang6_sq q x p b z a
  have t3 : th 3 ![x ^ 2, p ^ 2, q ^ 2, a ^ 2, b ^ 2, z ^ 2] = dih a p z x b q :=
    (ang6_sq a x b p z q).trans (dih_s2 a p z x b q)
  have t4 : th 4 ![x ^ 2, p ^ 2, q ^ 2, a ^ 2, b ^ 2, z ^ 2] = dih b q z x a p :=
    (ang6_sq b x a q z p).trans (dih_s2 b q z x a p)
  have t5 : th 5 ![x ^ 2, p ^ 2, q ^ 2, a ^ 2, b ^ 2, z ^ 2] = dih z p a q b x :=
    ang6_sq z p a q b x
  unfold Gs tetG
  rw [Ws_sq hx, Fin.sum_univ_six, t1, t2, t3, t4, t5, th0_sq]
  show _ - (cc √(x ^ 2) * _ + cc √(p ^ 2) * _ + cc √(q ^ 2) * _ + cc √(a ^ 2) * _ + cc √(b ^ 2) * _
    + cc √(z ^ 2) * _) = _
  rw [sqrt_sq hx.le, sqrt_sq hp.le, sqrt_sq hq.le, sqrt_sq ha.le, sqrt_sq hb.le, sqrt_sq hz.le]
  ring

/-! ### Two long edges -/

private lemma dd_mono {i j : ℝ} (hi : 0 ≤ i) (h : i ≤ j) : dd i ≤ dd j := by
  unfold dd; nlinarith

/-- The long spoke is `q`. -/
theorem longA2_q (hS : SpokesC) (hR : RegionA2) {x p q a b z : ℝ} (h : TetLen x p q a b z)
    (hx : Crit x) (hq : 2.4635 ≤ q) (hp : p < 2.4635) (ha : a < 2.4635) (hb : b < 2.4635)
    (hz : z < 2.4635) :
    0.0138 < tetG x p q a b z ∧ 0.07458 < tetG x p q a b z + 0.05 * dih x p q a b z := by
  obtain ⟨x2, p2, q2, a2, b2, z2⟩ := h.two_le
  obtain ⟨hx1, hx2⟩ := hx
  have t := triangleLong _ _ _ _ _ _ h
  have d0 : (0.5172 : ℝ) ≤ dd 2.4635 := by unfold dd; norm_num
  have dx := d0.trans (dd_mono (by norm_num) hx1)
  have dq := d0.trans (dd_mono (by norm_num) hq)
  have dp := dd_nonneg p2
  have hq' : q ≤ 2.726 := by
    by_contra hc
    have h1 : (0.8577 : ℝ) ≤ dd q := le_trans (by unfold dd; norm_num) (dd_mono (by norm_num) (not_le.1 hc).le)
    have h2 : 0 ≤ dd x * dd p * dd q := by positivity
    nlinarith
  have hp' : p ≤ 2.422 := by
    by_contra hc
    have h1 : (0.4665 : ℝ) ≤ dd p := le_trans (by unfold dd; norm_num) (dd_mono (by norm_num) (not_le.1 hc).le)
    have h2 : (0.5172 * 0.4665 * 0.5172 : ℝ) ≤ dd x * dd p * dd q := by gcongr
    nlinarith
  have s := fun η h0 h1 => hS η x p q a b z h0 h1 (by linarith) (by linarith) (by linarith) hq' p2 hp'
    a2 b2 z2 (by linarith) (by linarith) (by linarith)
  have e : ptA2 (x ^ 2) (q ^ 2) = ![x ^ 2, (2:ℝ) ^ 2, q ^ 2, 2 ^ 2, 2 ^ 2, 2 ^ 2] := by
    unfold ptA2; norm_num
  obtain ⟨r1, r2⟩ := hR x q (by linarith) (by linarith) (by linarith) hq'
  rw [e, Gs_sq (by linarith) (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num)]
    at r1 r2
  rw [th0_sq] at r2
  have s0 := s 0 le_rfl (by norm_num)
  have s5 := s 0.05 (by norm_num) le_rfl
  constructor <;> linarith

theorem longA2_of (hS : SpokesC) (hR : RegionA2) : LongA2 := by
  classical
  rintro x p q a b z ⟨h, hx, hs, hc⟩
  have x0 : x ≠ 0 := by linarith [h.two_le.1]
  have z0 : z ≠ 0 := by linarith [h.two_le.2.2.2.2.2]
  unfold longCount at hc
  rw [filter_length (fun i => 2.4635 ≤ i), if_pos hx.1] at hc
  unfold ShortSpokes Short at hs
  by_cases h1 : 2.4635 ≤ p <;> by_cases h2 : 2.4635 ≤ q <;> by_cases h3 : 2.4635 ≤ a <;>
    by_cases h4 : 2.4635 ≤ b <;> by_cases h5 : 2.4635 ≤ z <;>
    simp only [h1, h2, h3, h4, h5, if_true, if_false] at hc <;> try omega
  all_goals simp only [not_le] at h1 h2 h3 h4 h5
  · have := longA2_q hS hR h.s1 hx h1 h2 h4 h3 h5
    rwa [tetG_s1 x0, dih_s1 x0] at this
  · exact longA2_q hS hR h hx h2 h1 h3 h4 h5
  · have := longA2_q hS hR h.s2.s1 hx h3 h4 h2 h1 h5
    rwa [tetG_s1 x0, dih_s1 x0, tetG_s2 z0, dih_s2] at this
  · have := longA2_q hS hR h.s2 hx h4 h3 h1 h2 h5
    rwa [tetG_s2 z0, dih_s2] at this
  · exact absurd ⟨h1, h2, h3, h4⟩ hs

/-! ### Three long edges -/

/-- The moment of inertia about the center of mass is at most that about the circumcenter. -/
theorem inertia {x p q a b z : ℝ} (h : TetLen x p q a b z) (m₀ m₁ m₂ m₃ : ℝ) :
    m₀ * m₂ * x ^ 2 + m₀ * m₁ * p ^ 2 + m₁ * m₂ * q ^ 2 + m₀ * m₃ * a ^ 2 + m₂ * m₃ * b ^ 2
      + m₁ * m₃ * z ^ 2 ≤ 2 * (m₀ + m₁ + m₂ + m₃) ^ 2 := by
  obtain ⟨A, B, C, D, ⟨-, -, o, c, hc, hA, hB, hC, hD⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  have c0 : 0 ≤ c := hA ▸ dist_nonneg
  have c2 : c ^ 2 < 2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have n : ∀ X : V3, dist X o = c → inner ℝ (X - o) (X - o) = c ^ 2 := fun X h => by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, h]
  have k : 0 ≤ inner ℝ (m₀ • (A - o) + m₁ • (B - o) + m₂ • (C - o) + m₃ • (D - o))
      (m₀ • (A - o) + m₁ • (B - o) + m₂ • (C - o) + m₃ • (D - o)) := real_inner_self_nonneg
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    n A hA, n B hB, n C hC, n D hD] at k
  rw [real_inner_comm (A - o) (B - o), real_inner_comm (A - o) (C - o),
    real_inner_comm (A - o) (D - o), real_inner_comm (B - o) (C - o),
    real_inner_comm (B - o) (D - o), real_inner_comm (C - o) (D - o)] at k
  rw [dist_sq_center hA hC, dist_sq_center hA hB, dist_sq_center hB hC, dist_sq_center hA hD,
    dist_sq_center hC hD, dist_sq_center hB hD]
  have := mul_nonneg (sq_nonneg (m₀ + m₁ + m₂ + m₃)) (sub_nonneg.2 c2.le)
  linarith

private lemma sq_long {i : ℝ} (h : 2.4635 ≤ i) : (2.463:ℝ) ^ 2 ≤ i ^ 2 := by gcongr; linarith
private lemma sq_two {i : ℝ} (h : 2 ≤ i) : (4:ℝ) ≤ i ^ 2 := by nlinarith

/-- long edges at one corner -/
theorem longA3_star (hR : RegionStar) {x p q a b z : ℝ} (h : TetLen x p q a b z)
    (hx : 2.4635 ≤ x) (hp : 2.4635 ≤ p) (ha : 2.4635 ≤ a) : 0.0534 < tetG x p q a b z := by
  obtain ⟨x2, p2, q2, a2, b2, z2⟩ := h.two_le
  rw [← Gs_sq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)]
  refine hR _ ?_ ?_ ?_
  · intro i
    fin_cases i
    exacts [sq_long hx, sq_long hp, sq_two q2, sq_long ha, sq_two b2, sq_two z2]
  · rw [Fin.sum_univ_six]; exact h.sum_lt.le
  · have := inertia h 2 1 1 1
    rw [Fin.sum_univ_six]
    show 2 * x ^ 2 + 2 * p ^ 2 + 1 * q ^ 2 + 2 * a ^ 2 + 1 * b ^ 2 + 1 * z ^ 2 ≤ _
    linarith

/-- long edges on the path `A B C D` -/
theorem longA3_path (hR : RegionPath) {x p q a b z : ℝ} (h : TetLen x p q a b z)
    (hp : 2.4635 ≤ p) (hq : 2.4635 ≤ q) (hb : 2.4635 ≤ b) : 0.0534 < tetG x p q a b z := by
  obtain ⟨x2, p2, q2, a2, b2, z2⟩ := h.two_le
  rw [← Gs_sq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)]
  refine hR _ ?_ ?_ ?_
  · intro i
    fin_cases i
    exacts [sq_two x2, sq_long hp, sq_long hq, sq_two a2, sq_long hb, sq_two z2]
  · rw [Fin.sum_univ_six]; exact h.sum_lt.le
  · have := inertia h 2 3 3 2
    rw [Fin.sum_univ_six]
    show 6 * x ^ 2 + 6 * p ^ 2 + 9 * q ^ 2 + 4 * a ^ 2 + 6 * b ^ 2 + 6 * z ^ 2 ≤ _
    linarith

/-- path `B A C D` -/
theorem longA3_xpb (hR : RegionPath) {x p q a b z : ℝ} (h : TetLen x p q a b z)
    (hx : 2.4635 ≤ x) (hp : 2.4635 ≤ p) (hb : 2.4635 ≤ b) : 0.0534 < tetG x p q a b z := by
  have t := h.two_le
  have := longA3_path hR h.s3 hp hx hb
  rwa [tetG_s3 (by linarith) (by linarith) (by linarith)] at this
/-- path `C A B D` -/
theorem longA3_xpz (hR : RegionPath) {x p q a b z : ℝ} (h : TetLen x p q a b z)
    (hx : 2.4635 ≤ x) (hp : 2.4635 ≤ p) (hz : 2.4635 ≤ z) : 0.0534 < tetG x p q a b z := by
  have t := h.two_le
  have := longA3_path hR h.s3.s1 hx hp hz
  rwa [tetG_s1 (by linarith), tetG_s3 (by linarith) (by linarith) (by linarith)] at this

/-- Three long edges contain no triangle. -/
theorem no_long_face {x p q a b z : ℝ} (h : TetLen x p q a b z) (hx : 2.4635 ≤ x)
    (hp : 2.4635 ≤ p) (hq : 2.4635 ≤ q) : False := by
  have t := triangleLong _ _ _ _ _ _ h
  have d0 : (0.5172 : ℝ) ≤ dd 2.4635 := by unfold dd; norm_num
  have dx := d0.trans (dd_mono (by norm_num) hx)
  have dp := d0.trans (dd_mono (by norm_num) hp)
  have dq := d0.trans (dd_mono (by norm_num) hq)
  have h2 : (0.5172 * 0.5172 * 0.5172 : ℝ) ≤ dd x * dd p * dd q := by gcongr
  nlinarith

theorem longA3_of (hS : RegionStar) (hP : RegionPath) : LongA3 := by
  classical
  rintro x p q a b z ⟨h, hx, -, hc⟩
  have x0 : x ≠ 0 := by linarith [h.two_le.1]
  have z0 : z ≠ 0 := by linarith [h.two_le.2.2.2.2.2]
  unfold longCount at hc
  rw [filter_length (fun i => 2.4635 ≤ i), if_pos hx.1] at hc
  by_cases h1 : 2.4635 ≤ p <;> by_cases h2 : 2.4635 ≤ q <;> by_cases h3 : 2.4635 ≤ a <;>
    by_cases h4 : 2.4635 ≤ b <;> by_cases h5 : 2.4635 ≤ z <;>
    simp only [h1, h2, h3, h4, h5, if_true, if_false] at hc <;> try omega
  · exact (no_long_face h hx.1 h1 h2).elim
  · exact longA3_star hS h hx.1 h1 h3
  · exact longA3_xpb hP h hx.1 h1 h4
  · exact longA3_xpz hP h hx.1 h1 h5
  · have := longA3_xpb hP h.s1 hx.1 h2 h3
    rwa [tetG_s1 x0] at this
  · have := longA3_star hS h.s1 hx.1 h2 h4
    rwa [tetG_s1 x0] at this
  · have := longA3_xpz hP h.s1 hx.1 h2 h5
    rwa [tetG_s1 x0] at this
  · exact (no_long_face h.s2 hx.1 h3 h4).elim
  · have := longA3_xpz hP h.s2 hx.1 h3 h5
    rwa [tetG_s2 z0] at this
  · have := longA3_xpz hP h.s2.s1 hx.1 h4 h5
    rwa [tetG_s1 x0, tetG_s2 z0] at this

end KeplerHand.Vol.Long
