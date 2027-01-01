module

public import KeplerHand.Contracts.ShellRegions

/-! Theorem 24.1, the paragraph "Quadrilaterals".

`quad_sum`, `quad_mul`: (eq:shellquad). `quad_diag`: (eq:shelldiag) for a plane through `a`, `c`, `b`
that supports at `d`; `diag : Shell.Diag` for the triangulation. `quad_dots`: `x, y > -.172` when
neither diagonal is a contact. `quadAdj : Shell.QuadAdj` is (eq:shelladj), with `G(s) = arccos
((4eˢ-5)/3)`, `G_deriv`, `G_deriv2` (the printed second derivative) and `G2_lt` (`G'' < -.05`). -/

@[expose] public section

open Real Set
open scoped RealInnerProductSpace
namespace KeplerHand.Shell

/-! ### (eq:shellquad) and (eq:shelldiag) -/

/-- four successive contacts `ac, cb, bd, da` between distinct unit vectors -/
structure IsQuad (a c b d : V3) : Prop where
  ua : ‖a‖ = 1
  uc : ‖c‖ = 1
  ub : ‖b‖ = 1
  ud : ‖d‖ = 1
  hab : a ≠ b
  hcd : c ≠ d
  ac : ⟪a, c⟫ = 1 / 2
  bc : ⟪b, c⟫ = 1 / 2
  bd : ⟪b, d⟫ = 1 / 2
  ad : ⟪a, d⟫ = 1 / 2

theorem IsQuad.symm {a c b d : V3} (h : IsQuad a c b d) : IsQuad c a d b where
  ua := h.uc
  uc := h.ua
  ub := h.ud
  ud := h.ub
  hab := h.hcd
  hcd := h.hab
  ac := by rw [real_inner_comm]; exact h.ac
  bc := by rw [real_inner_comm]; exact h.ad
  bd := by rw [real_inner_comm]; exact h.bd
  ad := by rw [real_inner_comm]; exact h.bc

section
variable {a c b d : V3} (h : IsQuad a c b d)
include h

theorem IsQuad.dot_range : -(1 / 2) ≤ ⟪a, b⟫ ∧ ⟪a, b⟫ < 1 := by
  constructor
  · -- `c·(a+b) = 1`
    have h1 : ⟪a + b, c⟫ = 1 := by rw [inner_add_left, h.ac, h.bc]; norm_num
    have h2 := real_inner_le_norm (a + b) c
    rw [h1, h.uc, mul_one] at h2
    have h3 : ‖a + b‖ ^ 2 = 2 + 2 * ⟪a, b⟫ := by
      rw [norm_add_sq_real, h.ua, h.ub]; ring
    nlinarith
  · exact (inner_lt_one_iff_real_of_norm_eq_one h.ua h.ub).2 h.hab

/-- the projections of `c` and `d` on the span of `a, b` agree, and the normal parts are opposite -/
theorem quad_sum : c + d = (1 + ⟪a, b⟫)⁻¹ • (a + b) := by
  obtain ⟨x0, x1⟩ := h.dot_range
  have hx : 0 < 1 + ⟪a, b⟫ := by linarith
  have aa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.ua]; norm_num
  have bb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.ub]; norm_num
  have cc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.uc]; norm_num
  have dd : ⟪d, d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.ud]; norm_num
  have ba : ⟪b, a⟫ = ⟪a, b⟫ := real_inner_comm _ _
  set x := ⟪a, b⟫ with hxd
  set q : V3 := (2 * (1 + x))⁻¹ • (a + b) with hq
  have qa : ⟪a, q⟫ = 1 / 2 := by
    rw [hq, inner_smul_right, inner_add_right, aa, ← hxd]; field_simp
  have qb : ⟪b, q⟫ = 1 / 2 := by
    rw [hq, inner_smul_right, inner_add_right, bb, ba]; field_simp; ring
  -- the plane of `a, b` has a one-dimensional orthogonal complement
  have li : LinearIndependent ℝ ![a, b] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have e1 : ⟪a, s • a + t • b⟫ = 0 := by rw [e, inner_zero_right]
    have e2 : ⟪b, s • a + t • b⟫ = 0 := by rw [e, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right] at e1 e2
    rw [aa, ← hxd] at e1
    rw [ba, bb] at e2
    have hx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have s0 : s * (1 - x ^ 2) = 0 := by linear_combination e1 - x * e2
    have t0 : t * (1 - x ^ 2) = 0 := by linear_combination e2 - x * e1
    exact ⟨(mul_eq_zero.1 s0).resolve_right hx2, (mul_eq_zero.1 t0).resolve_right hx2⟩
  have dim : Module.finrank ℝ (Submodule.span ℝ (range ![a, b]))ᗮ = 1 := by
    have h1 := finrank_span_eq_card li
    have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (range ![a, b]))
    have h3 : Module.finrank ℝ V3 = 3 := by simp [V3]
    rw [Fintype.card_fin] at h1
    omega
  obtain ⟨e, -, he⟩ := finrank_eq_one_iff'.1 dim
  have mem (u : V3) (ha : ⟪a, u⟫ = 0) (hb : ⟪b, u⟫ = 0) :
      u ∈ (Submodule.span ℝ (range ![a, b]))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨i, rfl⟩ := hw; fin_cases i <;> simpa
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul r _ _ h1 => rw [inner_smul_left, h1, mul_zero]
  obtain ⟨s, hs⟩ := he ⟨c - q, mem _ (by rw [inner_sub_right, h.ac, qa, sub_self])
    (by rw [inner_sub_right, h.bc, qb, sub_self])⟩
  obtain ⟨t, ht⟩ := he ⟨d - q, mem _ (by rw [inner_sub_right, h.ad, qa, sub_self])
    (by rw [inner_sub_right, h.bd, qb, sub_self])⟩
  have hs : s • (e : V3) = c - q := congrArg Subtype.val hs
  have ht : t • (e : V3) = d - q := congrArg Subtype.val ht
  have qc : ⟪q, c⟫ = ⟪q, d⟫ := by
    rw [hq, inner_smul_left, inner_smul_left, inner_add_left, inner_add_left, h.ac, h.bc, h.ad, h.bd]
  have nn : ⟪c - q, c - q⟫ = ⟪d - q, d - q⟫ := by
    rw [real_inner_sub_sub_self, real_inner_sub_sub_self, cc, dd, real_inner_comm q c,
      real_inner_comm q d, qc]
  have hsum : (c - q) + (d - q) = 0 := by
    rw [← hs, ← ht] at nn
    simp only [real_inner_smul_left, real_inner_smul_right] at nn
    have e0 : ⟪(e : V3), e⟫ ≠ 0 := by
      intro z
      have : (e : V3) = 0 := inner_self_eq_zero.1 z
      rw [this, smul_zero] at hs ht
      exact h.hcd ((sub_eq_zero.1 hs.symm).trans (sub_eq_zero.1 ht.symm).symm)
    have : (s - t) * (s + t) = 0 := by
      have : (s * s - t * t) * ⟪(e : V3), e⟫ = 0 := by linear_combination nn
      linear_combination (mul_eq_zero.1 this).resolve_right e0
    rcases mul_eq_zero.1 this with z | z
    · exfalso; apply h.hcd
      have : s = t := by linarith
      rw [this, ht] at hs
      exact (sub_left_injective hs).symm
    · rw [← hs, ← ht, ← add_smul, z, zero_smul]
  have : c + d = (2:ℝ) • q := by
    rw [two_smul, ← sub_eq_zero, ← hsum]; abel
  rw [this, hq, smul_smul]; congr 1; field_simp

/-- `(1+x)(1+y) = 1` -/
theorem quad_mul : (1 + ⟪a, b⟫) * (1 + ⟪c, d⟫) = 1 := by
  obtain ⟨x0, x1⟩ := h.dot_range
  have hx : 0 < 1 + ⟪a, b⟫ := by linarith
  have e : ⟪a, c + d⟫ = 1 := by rw [inner_add_right, h.ac, h.ad]; norm_num
  have e1 : ⟪b, c + d⟫ = 1 := by rw [inner_add_right, h.bc, h.bd]; norm_num
  have e2 : ⟪c + d, c + d⟫ = (1 + ⟪a, b⟫)⁻¹ * 2 := by
    calc ⟪c + d, c + d⟫ = ⟪(1 + ⟪a, b⟫)⁻¹ • (a + b), c + d⟫ := by rw [← quad_sum h]
      _ = _ := by rw [real_inner_smul_left, inner_add_left, e, e1]; norm_num
  have e3 : ⟪c + d, c + d⟫ = 2 + 2 * ⟪c, d⟫ := by
    rw [real_inner_self_eq_norm_sq, norm_add_sq_real, h.uc, h.ud]; ring
  rw [e3] at e2
  field_simp at e2
  linarith

/-- (eq:shelldiag) -/
theorem quad_diag {n : V3} {t : ℝ} (ht : 0 < t) (na : ⟪n, a⟫ = t) (nb : ⟪n, b⟫ = t)
    (nc : ⟪n, c⟫ = t) (nd : ⟪n, d⟫ ≤ t) : 0 ≤ ⟪a, b⟫ ∧ ⟪c, d⟫ ≤ 0 := by
  obtain ⟨x0, x1⟩ := h.dot_range
  have hx : 0 < 1 + ⟪a, b⟫ := by linarith
  have e : ⟪n, c + d⟫ = (1 + ⟪a, b⟫)⁻¹ * (2 * t) := by
    rw [quad_sum h, inner_smul_right, inner_add_right, na, nb]; ring
  rw [inner_add_right, nc] at e
  have : (1 + ⟪a, b⟫)⁻¹ * (2 * t) ≤ 2 * t := by linarith
  have i1 : (1 + ⟪a, b⟫)⁻¹ ≤ 1 := by
    by_contra k; push Not at k; nlinarith
  have x2 : 0 ≤ ⟪a, b⟫ := by
    by_contra k; push Not at k
    have := (one_lt_inv₀ hx).2 (by linarith); linarith
  have hm := quad_mul h
  exact ⟨x2, by nlinarith⟩

/-- the diagonals when neither is a contact -/
theorem quad_dots (hx : ⟪a, b⟫ ≤ 0.207) (hy : ⟪c, d⟫ ≤ 0.207) :
    -0.172 < ⟪a, b⟫ ∧ -0.172 < ⟪c, d⟫ := by
  have hm := quad_mul h
  have h1 := h.dot_range.1
  have h2 := h.symm.dot_range.1
  constructor <;> norm_num at * <;> nlinarith
end

/-- the twelve points are distinct -/
theorem _root_.KeplerHand.IsShell.ne {v : Fin 12 → V3} (hv : IsShell v) {i j : Fin 12}
    (h : i ≠ j) : v i ≠ v j := by
  intro e
  have u := hv.gap i j h
  rw [e, real_inner_self_eq_norm_sq, hv.unit] at u
  norm_num at u

/-- (eq:shelldiag) for two triangles of the triangulation -/
theorem diag : Diag := by
  intro v T hv hT a b c d hab hcd f1 _ ac bc ad bd
  have Q : IsQuad (v a) (v c) (v b) (v d) := by
    exact ⟨hv.unit _, hv.unit _, hv.unit _, hv.unit _, hv.ne hab, hv.ne hcd, ac.2, bc.2, bd.2, ad.2⟩
  obtain ⟨n, t, -, ht, hf, hn⟩ := hT.support _ f1
  exact (quad_diag Q (by linarith) (hf a (by simp)) (hf b (by simp)) (hf c (by simp)) (hn d)).1

/-! ### (eq:shelladj) -/

theorem g_eq (z : ℝ) : g z = arccos ((4 * z - 1) / 3) := by
  unfold g angX
  rw [show (1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2) ^ 2) = (3 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  congr 1; ring
/-- `g(½) = A_*` -/
theorem g_half : g (1 / 2) = Astar := by rw [g_eq, Astar]; congr 1; norm_num
/-- `g(0) = B` -/
theorem g_zero : g 0 = Bs := by
  rw [g_eq, Bs, Astar, ← arccos_neg]; congr 1; norm_num

/-- `G(s) = arccos ((4eˢ-5)/3)`, that is `g(z)` for `1 + z = eˢ` -/
noncomputable def G (s : ℝ) : ℝ := arccos ((4 * exp s - 5) / 3)
theorem g_eq_G (z : ℝ) (hz : 0 < 1 + z) : g z = G (log (1 + z)) := by
  rw [g_eq, G, exp_log hz]; congr 1; ring

/-- the cosine of `G` -/
theorem G_range {r : ℝ} (h0 : 0.828 < exp r) (h1 : exp r < 1.208) :
    -0.563 < (4 * exp r - 5) / 3 ∧ (4 * exp r - 5) / 3 < -0.056 := by
  constructor <;> norm_num at * <;> linarith
theorem cos_G {r : ℝ} (h0 : 0.828 < exp r) (h1 : exp r < 1.208) :
    cos (G r) = (4 * exp r - 5) / 3 := by
  obtain ⟨a, b⟩ := G_range h0 h1
  exact cos_arccos (by linarith) (by linarith)
theorem sin_G {r : ℝ} (h0 : 0.828 < exp r) (h1 : exp r < 1.208) :
    sin (G r) = √(1 - ((4 * exp r - 5) / 3) ^ 2) ∧ 0 < sin (G r) := by
  obtain ⟨a, b⟩ := G_range h0 h1
  have e : sin (G r) = √(1 - ((4 * exp r - 5) / 3) ^ 2) := sin_arccos _
  exact ⟨e, by rw [e]; exact sqrt_pos.2 (by nlinarith)⟩

theorem G_deriv {r : ℝ} (h0 : 0.828 < exp r) (h1 : exp r < 1.208) :
    HasDerivAt G (-(4 * exp r / 3) / sin (G r)) r := by
  obtain ⟨a, b⟩ := G_range h0 h1
  have d : HasDerivAt (fun s => (4 * exp s - 5) / 3) (4 * exp r / 3) r :=
    (((hasDerivAt_exp r).const_mul 4).sub_const 5).div_const 3
  refine ((hasDerivAt_arccos (by linarith : (4 * exp r - 5) / 3 ≠ -1)
    (by linarith : (4 * exp r - 5) / 3 ≠ 1)).comp r d).congr_deriv ?_
  rw [(sin_G h0 h1).1]; ring

/-- the printed `G''` -/
theorem G_deriv2 {r : ℝ} (h0 : 0.828 < exp r) (h1 : exp r < 1.208) :
    HasDerivAt (fun r => -(4 * exp r / 3) / sin (G r))
      (-(4 * exp r / 3) * ((1 + 5 / 3 * cos (G r)) / sin (G r) ^ 3)) r := by
  have s0 := (sin_G h0 h1).2
  have dn : HasDerivAt (fun r => -(4 * exp r / 3)) (-(4 * exp r / 3)) r :=
    (((hasDerivAt_exp r).const_mul 4).div_const 3).neg
  refine (dn.div (G_deriv h0 h1).sin s0.ne').congr_deriv ?_
  have c := cos_G h0 h1
  have e : 4 * exp r / 3 = cos (G r) + 5 / 3 := by rw [c]; ring
  have p := sin_sq_add_cos_sq (G r)
  rw [e]
  generalize sin (G r) = S at *
  generalize cos (G r) = K at *
  field_simp
  linear_combination (-(3 * K + 5)) * 3 * p

/-- `G'' < -.05` -/
theorem G2_lt {r : ℝ} (h0 : 0.828 < exp r) (h1 : exp r < 1.208) :
    -(4 * exp r / 3) * ((1 + 5 / 3 * cos (G r)) / sin (G r) ^ 3) < -0.05 := by
  have s0 := (sin_G h0 h1).2
  have s1 : sin (G r) ^ 3 ≤ 1 := pow_le_one₀ s0.le (sin_le_one _)
  have c : 0.06 < 1 + 5 / 3 * cos (G r) := by rw [cos_G h0 h1]; norm_num at *; linarith
  have q : 0.06 < (1 + 5 / 3 * cos (G r)) / sin (G r) ^ 3 := by
    rw [lt_div_iff₀ (by positivity)]; norm_num at *; nlinarith
  have : 1.1 < 4 * exp r / 3 := by norm_num at *; linarith
  norm_num at *
  nlinarith

/-- `G(s) + G(-s) ≤ 2B - .05 s²` -/
theorem G_pair {s : ℝ} (h1 : exp s ≤ 1.207) (h2 : exp (-s) ≤ 1.207) :
    G s + G (-s) ≤ 2 * Bs - 0.05 * s ^ 2 := by
  have lo {r : ℝ} (hr : r ∈ Icc (-|s|) |s|) : 0.828 < exp r ∧ exp r < 1.208 := by
    have a : exp |s| ≤ 1.207 := by rcases abs_cases s with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption
    have b : exp r ≤ 1.207 := (exp_le_exp.2 hr.2).trans a
    have c : exp (-r) ≤ 1.207 := (exp_le_exp.2 (by linarith [hr.1])).trans a
    have d : exp r * exp (-r) = 1 := by rw [← exp_add]; simp
    have := exp_pos r
    constructor <;> norm_num at * <;> nlinarith
  have K : ConcaveOn ℝ (Icc (-|s|) |s|) fun r => G r + 0.025 * r ^ 2 := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (f' := fun r => -(4 * exp r / 3) / sin (G r) + 0.05 * r)
      (f'' := fun r => -(4 * exp r / 3) * ((1 + 5 / 3 * cos (G r)) / sin (G r) ^ 3) + 0.05)
      (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_)
    · exact ((G_deriv (lo hr).1 (lo hr).2).continuousAt.add (by fun_prop)).continuousWithinAt
    · have hr := lo (interior_subset hr)
      refine ((G_deriv hr.1 hr.2).add (((hasDerivAt_id r).pow 2).const_mul 0.025)).congr_deriv ?_
        |>.hasDerivWithinAt
      simp; ring
    · have hr := lo (interior_subset hr)
      refine ((G_deriv2 hr.1 hr.2).add ((hasDerivAt_id r).const_mul 0.05)).congr_deriv ?_
        |>.hasDerivWithinAt
      simp
    · have hr := lo (interior_subset hr)
      have := G2_lt hr.1 hr.2
      linarith
  have m1 : s ∈ Icc (-|s|) |s| := ⟨neg_abs_le s, le_abs_self s⟩
  have m2 : -s ∈ Icc (-|s|) |s| := ⟨by linarith [le_abs_self s], by linarith [neg_abs_le s]⟩
  have k := K.2 m1 m2 (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  have G0 : G 0 = Bs := by rw [← g_zero, g_eq_G 0 (by norm_num)]; simp
  simp only [smul_eq_mul] at k
  rw [show 1 / 2 * s + 1 / 2 * -s = 0 by ring, G0] at k
  linarith

/-- `|x| ≤ 1.208 |s|` for `1 + x = eˢ` -/
theorem sq_le_log {s : ℝ} (h1 : exp s ≤ 1.207) : (exp s - 1) ^ 2 ≤ 1.208 ^ 2 * s ^ 2 := by
  have a := add_one_le_exp s
  have b := add_one_le_exp (-s)
  have d : exp s * exp (-s) = 1 := by rw [← exp_add]; simp
  have p := exp_pos s
  have c : exp s - 1 ≤ s * exp s := by nlinarith
  rw [← mul_pow]
  rcases le_total 0 s with hs | hs
  · have : s * exp s ≤ 1.208 * s := by norm_num at *; nlinarith
    exact pow_le_pow_left₀ (by linarith) (c.trans this) 2
  · have : exp s ≤ 1 := exp_le_one_iff.2 hs
    rw [← neg_sq, ← neg_sq (1.208 * s)]
    exact pow_le_pow_left₀ (by linarith) (by norm_num at *; linarith) 2

/-- (eq:shelladj) -/
theorem quadAdj : QuadAdj := by
  intro x y x0 x1 y0 y1 hxy
  have hx : 0 < 1 + x := by norm_num at *; linarith
  have hy : 0 < 1 + y := by norm_num at *; linarith
  have e1 : exp (log (1 + x)) = 1 + x := exp_log hx
  have e2 : exp (-log (1 + x)) = 1 + y := by
    rw [exp_neg, e1]; exact inv_eq_of_mul_eq_one_right hxy
  have ly : log (1 + y) = -log (1 + x) := by rw [← e2, log_exp]
  have k := G_pair (s := log (1 + x)) (by rw [e1]; norm_num at *; linarith)
    (by rw [e2]; norm_num at *; linarith)
  have q := sq_le_log (s := log (1 + x)) (by rw [e1]; norm_num at *; linarith)
  rw [e1] at q
  rw [g_eq_G x hx, g_eq_G y hy, ly]
  norm_num at *
  nlinarith

end KeplerHand.Shell
