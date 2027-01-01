module

public import KeplerHand.Insertion.PrintedFace
public import KeplerHand.Insertion.ExcludeText

/-! Section 7.1 of the paper, "The pair to be estimated": weights, the coefficient and transfer on a
base, table (I1), the quantities `Y_d`, `B₁₃`, `M_i` and the printed numbers, each as stated. The proof
itself (`ExcludeText.lean`) uses one bound 5.0055 for all `M_i` and does not use this file; here
`summation` and `contradiction` give the printed inequality and the printed conclusion again.
The full list is `coverage/Sec07-1-2.md`; Section 7.2 is in `PrintedFace.lean`. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ins.Printed
open Ch2 Lab Classical Text

variable {T : SphereTri 13} {p : Fin 13 → V3} {t a b c x y z : Fin 13}

/-! ### The standing assumptions -/

/-- The plane height exceeds `.63`, and `-.2062 < t_i ≤ .63` on every edge of a face. -/
theorem standing (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) {i j k : Fin 13}
    (hf : T.Tri i j k) : (∃ (m : V3) (h : ℝ), ‖m‖ = 1 ∧ 0.63 < h ∧ inner ℝ m (dir p i) = h ∧
      inner ℝ m (dir p j) = h ∧ inner ℝ m (dir p k) = h) ∧ -0.2062 < dot p i j ∧ dot p i j ≤ 0.63 := by
  obtain ⟨n1, n2, n3⟩ := hf.ne
  obtain ⟨m, h, m1, h1, h2, -⟩ := hT.support _ hf
  have ei := h2 i (by simp)
  have ej := h2 j (by simp)
  refine ⟨⟨m, h, m1, h1, ei, ej, h2 k (by simp)⟩, ?_, (face_facts hp hT hU n1 n2 n3 hf).2.2.2.2.1⟩
  have h3 := real_inner_le_norm m (dir p i + dir p j)
  rw [inner_add_right, ei, ej, m1, one_mul] at h3
  have h4 : ‖dir p i + dir p j‖ ^ 2 = 2 + 2 * dot p i j := by
    rw [norm_add_sq_real, norm_dir hp, norm_dir hp]; unfold dot; ring
  have h5 : (h + h) ^ 2 ≤ ‖dir p i + dir p j‖ ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
  rw [h4] at h5
  nlinarith

/-- `Y_d = dA - 2π`, `B₁₃ = 22(3A-π) - 4π` -/
theorem Y_B (d : ℕ) : Y d = d * Astar - 2 * π ∧ KeplerHand.B 13 = 22 * (3 * Astar - π) - 4 * π := by
  refine ⟨rfl, ?_⟩
  unfold KeplerHand.B; push_cast; ring

/-- `C = 2+.46(b+c)-1.79(1+t)^{1/3}`, `D_e = .78(.5-t)` -/
theorem C_D (b c t : ℝ) : insC b c t = 2 + 0.46 * (b + c) - 1.79 * (1 + t) ^ (1 / 3 : ℝ) ∧
    insD t = 0.78 * (0.5 - t) := ⟨rfl, rfl⟩

/-- the weights: `.26+.87u` at `T`, those of `F` at the marked vertices, those of `L` elsewhere -/
theorem weights (h : Base T t a b c x y z) (u : ℝ) : wT t {x, y, z} t u = 0.26 + 0.87 * u ∧
    (∀ v ∈ ({x, y, z} : Finset (Fin 13)), wT t {x, y, z} v u = 1.46) ∧
    (∀ v, v ≠ t → v ∉ ({x, y, z} : Finset (Fin 13)) → wT t {x, y, z} v u = 1 + 0.46 * u) := by
  have H := marks h
  refine ⟨by unfold wT; rw [ite_eq_left rfl], fun v hv => ?_, fun v h1 h2 => ?_⟩
  · unfold wT lb
    rw [ite_eq_right (by rintro rfl; exact H.tM hv), ite_eq_left hv]; simp [W, wt, sl]
  · unfold wT lb
    rw [ite_eq_right h1, ite_eq_right h2]; simp [W, wt, sl]

/-- the coefficients: zero on edges at `T`, `C > 0` on a base -/
theorem coefficients (h : Base T t a b c x y z) (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) :
    (∀ v, cT p t {a, b, c} {x, y, z} t v = 0 ∧ cT p t {a, b, c} {x, y, z} v t = 0) ∧
    0 < insC (lift p a) (lift p b) (dot p a b) ∧
    cT p t {a, b, c} {x, y, z} a b = insC (lift p a) (lift p b) (dot p a b) := by
  have H := marks h
  have lt := (at_t h hp hT hU).2.2.2
  have lo := (standing hp hT hU h.ab.rot).2.1
  have hC := PrintedFace.insC_pos (lift_nonneg hp a) (lift_nonneg hp b) (by linarith) lt
  refine ⟨fun v => ⟨by simp [cT], by simp [cT]⟩, hC, ?_⟩
  unfold cT
  rw [ite_eq_right (by simp [h.ab.ne.1.symm, h.ab.ne.2.2.symm]), ite_eq_left (by simp), max_eq_left hC.le]

/-- table (I1) -/
theorem table_I1 (h : Base T t a b c x y z) :
    prT t {a, b, c} {x, y, z} t {t, b, c} = 0.916 ∧ prT t {a, b, c} {x, y, z} b {t, b, c} = 1.06 ∧
    prT t {a, b, c} {x, y, z} x {x, b, c} = 2.50 ∧ prT t {a, b, c} {x, y, z} b {x, b, c} = 0.925 := by
  have H := marks h
  have hx : T.Tri x b c := h.hx.rot.rot
  have hb : IsBaseF {a, b, c} {x, b, c} := isBase_of (by simp) (by simp) hx.ne.2.1
  have nt := no_t h hx
  refine ⟨by simp [prT], ?_, ?_, ?_⟩ <;> unfold prT
  · rw [ite_eq_left (by simp), ite_eq_right h.bc.ne.1.symm]
  · rw [ite_eq_right nt, ite_eq_left hb, ite_eq_left (by simp)]
  · rw [ite_eq_right nt, ite_eq_left hb, ite_eq_right (H.dis b (by simp))]

/-- the transfers: `+D_e` on the face at `T`, `-D_e` on the exterior face, and their sum is zero -/
theorem transfer_signs (h : Base T t a b c x y z) :
    trT p t {a, b, c} {x, y, z} t {t, b, c} = insD (dot p b c) ∧
    trT p t {a, b, c} {x, y, z} x {x, b, c} = -insD (dot p b c) ∧
    ∑ v, trS p T t {a, b, c} {x, y, z} v = 0 := by
  have hx : T.Tri x b c := h.hx.rot.rot
  refine ⟨?_, ?_, transfers h⟩ <;> unfold trT
  · rw [ite_eq_left (by simp), ite_eq_left rfl, pairD_eq p h.bc.ne.1 h.bc.ne.2.2 h.bc.ne.2.1]
  · rw [ite_eq_right (no_t h hx), ite_eq_left (isBase_of (by simp) (by simp) hx.ne.2.1),
      ite_eq_left (by simp), pairD_eq p hx.ne.1 hx.ne.2.2 hx.ne.2.1]

/-- (2.4) with these weights, coefficients, prices and transfers, on every face -/
theorem face_estimate (h : Base T t a b c x y z) (hloc : TriangleIneq) (hext : ExteriorFace)
    (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) {i j k : Fin 13} (hf : T.Tri i j k) :
    0 ≤ qT p t {a, b, c} {x, y, z} i j k :=
  face_all (marks h) hloc hext hp hT hU (at_t_all h hp hT hU) hf

/-! ### The summation -/

/-- the constant part `w` of the weight -/
noncomputable def w0 (t : Fin 13) (M : Finset (Fin 13)) (v : Fin 13) : ℝ :=
  if v = t then 0.26 else wt (lb M v)
/-- the slope `s` of the weight -/
noncomputable def s0 (t : Fin 13) (M : Finset (Fin 13)) (v : Fin 13) : ℝ :=
  if v = t then 0.87 else sl (lb M v)
/-- `M_i = ∑_{f∋i} p_{fi} - s_i Y_{d_i}` -/
noncomputable def Mv (T : SphereTri 13) (t : Fin 13) (P M : Finset (Fin 13)) (v : Fin 13) : ℝ :=
  ∑ f ∈ T.faces.filter (v ∈ ·), prT t P M v f - s0 t M v * Y (T.deg v)

theorem sum_w0 (h : Base T t a b c x y z) : ∑ v, w0 t {x, y, z} v * Y (T.deg v) =
    KeplerHand.B 13 - 0.74 * Y 3 + 3 * 0.46 * Y 5 := by
  have H := marks h
  obtain ⟨⟨m1, m2, m3⟩, -, h4⟩ := h.marked
  have e : ∀ v, w0 t {x, y, z} v * Y (T.deg v) = Y (T.deg v) + ((if v = t then -0.74 * Y 3 else 0)
      + (if v ∈ ({x, y, z} : Finset (Fin 13)) then 0.46 * Y 5 else 0)) := by
    intro v
    unfold w0 lb
    by_cases h0 : v = t
    · subst h0; simp only [H.tM, ite_true, ite_false, h.deg]; ring
    by_cases h2 : v ∈ ({x, y, z} : Finset (Fin 13))
    · have d := (h4 v (by simpa using h2)).2.2.2
      simp only [h0, h2, ite_true, ite_false, d, wt]; ring
    · simp only [h0, h2, ite_false, wt]; ring
  rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_add_distrib, sum_Y, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.card_eq_three.2 ⟨x, y, z, m1, m3, m2, rfl⟩]
  simp; ring

/-- `B₁₃ - .74Y₃ + 3(.46)Y₅ ≤ ∑ M_i u_i` -/
theorem summation (h : Base T t a b c x y z) (hloc : TriangleIneq) (hext : ExteriorFace)
    (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) :
    KeplerHand.B 13 - 0.74 * Y 3 + 3 * 0.46 * Y 5 ≤ ∑ v, Mv T t {a, b, c} {x, y, z} v * lift p v := by
  have hs := sphereSum 13 p T hT (fun v => wT t {x, y, z} v (lift p v))
    (fun v f => prT t {a, b, c} {x, y, z} v f * lift p v + trT p t {a, b, c} {x, y, z} v f)
    (cT p t {a, b, c} {x, y, z}) cT_nonneg cT_symm (fun i j k _ _ _ hf =>
      face_estimate h hloc hext hp hT hU hf)
  have e : ∀ v, wT t {x, y, z} v (lift p v) * (2 * π - T.deg v * Astar)
      + ∑ f ∈ T.faces.filter (v ∈ ·),
        (prT t {a, b, c} {x, y, z} v f * lift p v + trT p t {a, b, c} {x, y, z} v f) =
      Mv T t {a, b, c} {x, y, z} v * lift p v - w0 t {x, y, z} v * Y (T.deg v)
        + trS p T t {a, b, c} {x, y, z} v := by
    intro v
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold trS Mv w0 s0 wT Y W
    split_ifs <;> ring
  have h2 : 0 ≤ ∑ v, (Mv T t {a, b, c} {x, y, z} v * lift p v - w0 t {x, y, z} v * Y (T.deg v)
        + trS p T t {a, b, c} {x, y, z} v) := by
    rw [← Finset.sum_congr rfl fun v _ => e v]
    convert hs
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, transfers h, sum_w0 h] at h2
  linarith

/-- the left side exceeds `.26(5.006)` -/
theorem left_number : 0.26 * 5.006 < KeplerHand.B 13 - 0.74 * Y 3 + 3 * 0.46 * Y 5 := by
  rw [(Y_B 0).2]
  unfold Y; push_cast
  linarith [Astar_gt, Astar_lt, pi_gt, pi_lt]

/-- `M_T = 3(.916) - .87Y₃ < 5.002` -/
theorem M_T (h : Base T t a b c x y z) :
    Mv T t {a, b, c} {x, y, z} t = 3 * 0.916 - 0.87 * Y 3 ∧ (3 * 0.916 - 0.87 * Y 3 : ℝ) < 5.002 := by
  refine ⟨?_, ?_⟩
  · unfold Mv s0; rw [price_T h, h.deg, ite_eq_left rfl]; norm_num
  · unfold Y; push_cast; linarith [Astar_gt, pi_lt]

/-- an ordinary `F L L` face: `.763` at an `L` vertex and `.536` at `F` -/
theorem price_FLL {M : Finset (Fin 13)} {v i j : Fin 13} (h1 : v ≠ i) (h2 : v ≠ j) (h3 : i ≠ j) :
    (v ∉ M → i ∈ M → j ∉ M → facePrice (lb M) v {v, i, j} = 0.763) ∧
    (v ∈ M → i ∉ M → j ∉ M → facePrice (lb M) v {v, i, j} = 0.536) := by
  rw [facePrice_eq _ h1 h2 h3]
  constructor <;> intro a1 a2 a3 <;> simp [lb, a1, a2, a3, price]

/-- at degree six: `2(1.06+.925+.763) - .46Y₆ < 4.99` -/
theorem M_six (h : Base T t a b c x y z) :
    Mv T t {a, b, c} {x, y, z} a = 2 * (1.06 + 0.925 + 0.763) - 0.46 * Y 6 ∧
    (2 * (1.06 + 0.925 + 0.763) - 0.46 * Y 6 : ℝ) < 4.99 := by
  refine ⟨?_, by unfold Y; push_cast; linarith [Astar_gt, pi_lt]⟩
  have H := marks h
  obtain ⟨w, ⟨wt, wa, wb, wc⟩, f5, f6, hs⟩ := sum_a h
  have aM : a ∉ ({x, y, z} : Finset (Fin 13)) := H.dis a (by simp)
  obtain ⟨ya, yb, yc, -⟩ := h.marked.2.2 y (.inr (.inl rfl))
  obtain ⟨za, zb, zc, -⟩ := h.marked.2.2 z (.inr (.inr rfl))
  obtain ⟨ta, ab, tb⟩ := h.ab.ne
  obtain ⟨-, bc, tc⟩ := h.bc.ne
  obtain ⟨-, ca, -⟩ := h.ca.ne
  have atT : ∀ u, prT t {a, b, c} {x, y, z} a {a, t, u} = 1.06 := fun u => by
    unfold prT; rw [ite_eq_left (by simp), ite_eq_right ta.symm]
  have ext : ∀ u v, u ∈ ({a, b, c} : Finset (Fin 13)) → a ≠ u → u ≠ t → v ≠ t →
      prT t {a, b, c} {x, y, z} a {a, u, v} = 0.925 := fun u v hu h1 h2 h3 => by
    have hb : IsBaseF {a, b, c} {a, u, v} := by rw [rot2 a u v]; exact isBase_of (by simp) hu h1
    unfold prT
    rw [ite_eq_right (by simp [ta, h2.symm, h3.symm]), ite_eq_left hb, ite_eq_right aM]
  have ord : ∀ u, u ∈ ({x, y, z} : Finset (Fin 13)) → u ≠ t → u ≠ a → u ≠ b → u ≠ c → T.Tri a u w →
      prT t {a, b, c} {x, y, z} a {a, u, w} = 0.763 := fun u hu h1 h2 h3 h4 h => by
    have hb : ¬ IsBaseF {a, b, c} {a, u, w} := fun hb => by
      have := two_of_base hb
      simp [h2, h3, h4, wa, wb, wc] at this
    unfold prT
    rw [ite_eq_right (by simp [ta, h1.symm, wt.symm]), ite_eq_right hb]
    exact (price_FLL h.ne.1 h.ne.2.2 h.ne.2.1).1 aM hu fun e => H.apart u hu w e h.rot.adj
  unfold Mv s0
  rw [hs, atT, atT, ext b z (by simp) ab tb.symm h.zt, ext c y (by simp) ca.symm tc.symm h.yt,
    ord z (by simp) h.zt za zb zc f5, ord y (by simp) h.yt ya yb yc f6, h.six, ite_eq_right ta.symm]
  unfold lb; rw [ite_eq_right aM]; simp only [sl]; ring

/-- at `F`: `2.50 + 4(.536)` -/
theorem M_F (h : Base T t a b c x y z) :
    Mv T t {a, b, c} {x, y, z} x = 2.50 + 4 * 0.536 ∧ (2.50 + 4 * 0.536 : ℝ) < 5.006 := by
  refine ⟨?_, by norm_num⟩
  have H := marks h
  have hx : T.Tri x b c := h.hx.rot.rot
  have d : T.deg x = 5 := (h.marked.2.2 x (by simp)).2.2.2
  have xM : x ∈ ({x, y, z} : Finset (Fin 13)) := by simp
  have m : ({x, b, c} : Finset (Fin 13)) ∈ T.faces.filter (x ∈ ·) := Finset.mem_filter.2 ⟨hx, by simp⟩
  have e2 : ∀ f ∈ (T.faces.filter (x ∈ ·)).erase {x, b, c}, prT t {a, b, c} {x, y, z} x f = 0.536 := by
    intro f hf
    obtain ⟨hne, hf⟩ := Finset.mem_erase.1 hf
    obtain ⟨hf, hv⟩ := Finset.mem_filter.1 hf
    obtain ⟨i, j, h1, h2, h3, rfl⟩ := face_form T hf hv
    have hf : T.Tri x i j := hf
    unfold prT
    rw [ite_eq_right (no_t h hf), ite_eq_right fun hb => hne (base_x h hf hb)]
    exact (price_FLL h1 h2 h3).2 xM (fun e => H.apart _ xM _ e hf.adj)
      fun e => H.apart _ xM _ e hf.swap.adj
  have e3 : ((T.faces.filter (x ∈ ·)).erase {x, b, c}).card = 4 := by
    rw [Finset.card_erase_of_mem m]
    have : (T.faces.filter (x ∈ ·)).card = 5 := by rw [← d]; unfold SphereTri.deg; congr
    omega
  unfold Mv s0
  rw [← Finset.add_sum_erase _ _ m, Finset.sum_congr rfl e2, Finset.sum_const, e3,
    (table_I1 h).2.2.1, ite_eq_right h.xt]
  unfold lb; rw [ite_eq_left xM]; simp only [sl]; norm_num

/-- on the remaining vertices: at most `5(.763) - .46Y₅` -/
theorem M_rest (h : Base T t a b c x y z) {v : Fin 13} (h1 : v ≠ t)
    (h2 : v ∉ ({a, b, c} : Finset (Fin 13))) (h3 : v ∉ ({x, y, z} : Finset (Fin 13))) :
    Mv T t {a, b, c} {x, y, z} v ≤ 5 * 0.763 - 0.46 * Y 5 ∧ (5 * 0.763 - 0.46 * Y 5 : ℝ) < 5.006 := by
  have H := marks h
  have d : T.deg v = 5 := (h.degs v h1).2 fun e => h2 (H.nbr v e)
  refine ⟨?_, by unfold Y; push_cast; linarith [Astar_gt, pi_lt]⟩
  have := (price_L H h1 h2 h3 d).2
  unfold Mv s0 lb
  rw [ite_eq_right h1, ite_eq_right h3, d]; simp only [sl]; linarith

/-- every `M_i` is below `5.006` -/
theorem M_lt (h : Base T t a b c x y z) (v : Fin 13) : Mv T t {a, b, c} {x, y, z} v < 5.006 := by
  obtain ⟨⟨r1, r2⟩, q1, q2⟩ := base_perm (a := a) (b := b) (c := c) (x := x) (y := y) (z := z)
  by_cases h1 : v = t
  · subst h1; linarith [(M_T h).1, (M_T h).2]
  by_cases h2 : v ∈ ({a, b, c} : Finset (Fin 13))
  · have k1 := M_six h
    have k2 := M_six h.rot
    have k3 := M_six h.rot.rot
    rw [r1, q1] at k2
    rw [r2, q2] at k3
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl | rfl
    exacts [by linarith [k1.1, k1.2], by linarith [k2.1, k2.2], by linarith [k3.1, k3.2]]
  by_cases h3 : v ∈ ({x, y, z} : Finset (Fin 13))
  · have k1 := M_F h
    have k2 := M_F h.rot
    have k3 := M_F h.rot.rot
    rw [r1, q1] at k2
    rw [r2, q2] at k3
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with rfl | rfl | rfl
    exacts [by linarith [k1.1, k1.2], by linarith [k2.1, k2.2], by linarith [k3.1, k3.2]]
  · have k := M_rest h h1 h2 h3
    linarith [k.1, k.2]

/-- "This gives a contradiction." -/
theorem contradiction (h : Base T t a b c x y z) (hloc : TriangleIneq) (hext : ExteriorFace)
    (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) : False := by
  have h1 := summation h hloc hext hp hT hU
  have h2 : ∑ v, Mv T t {a, b, c} {x, y, z} v * lift p v ≤ ∑ v, 5.006 * lift p v :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (M_lt h v).le (lift_nonneg hp v)
  rw [← Finset.mul_sum] at h2
  unfold U at hU
  linarith [left_number]

end KeplerHand.Ins.Printed
