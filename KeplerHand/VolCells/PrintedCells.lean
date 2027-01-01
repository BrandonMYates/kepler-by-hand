module

public import KeplerHand.VolCells.Main
public import KeplerHand.VolCells.Paper
public import KeplerHand.VolSigns.Deficit

/-! Section 23.1 in its new wording (cells of the first and second kind): the sentences and formulas that are
not already statements of `VolCells/{Paper,Cover,Disjoint,Triple,Main}.lean`, each as printed. -/

@[expose] public section

open scoped BigOperators
open Real MeasureTheory
namespace KeplerHand.Vol
noncomputable section

/-! ### The cells cover `U` -/

theorem gradient_aux (z q : V3) : HasFDerivAt (fun q : V3 => ‖q - z‖ ^ 2) (2 • innerSL ℝ (q - z)) q := by
  have h := (hasStrictFDerivAt_norm_sq (q - z)).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const z)
  simpa [Function.comp_def] using h

/-- "The terms have gradients `2(q-z)` and `2(v-z)`." -/
theorem terms_gradient (q z v : V3) :
    HasGradientAt (fun q : V3 => ‖q - z‖ ^ 2 - 2) ((2 : ℝ) • (q - z)) q ∧
    HasGradientAt (fun q : V3 => ‖q - z‖ ^ 2 - ‖q - v‖ ^ 2) ((2 : ℝ) • (v - z)) q := by
  constructor
  · rw [hasGradientAt_iff_hasFDerivAt]
    refine ((gradient_aux z q).sub_const 2).congr_fderiv ?_
    ext w
    simp [inner_smul_left, two_smul, add_smul, inner_add_left]
  · rw [hasGradientAt_iff_hasFDerivAt]
    refine ((gradient_aux z q).sub (gradient_aux v q)).congr_fderiv ?_
    ext w
    simp [two_smul, inner_add_left, inner_sub_left]
    ring

/-- "The minimum exists by the first term"; "so `z` is a convex combination of the points `v`, and possibly `q`,
that belong to the largest terms." `M` is the minimal value of the larger of the two terms. -/
theorem cover_minimum (S : Finset V3) (hS : S.Nonempty) (z : V3) : ∃ (q : V3) (M : ℝ),
    ‖q - z‖ ^ 2 - 2 ≤ M ∧ (∀ v ∈ S, ‖q - z‖ ^ 2 - ‖q - v‖ ^ 2 ≤ M) ∧
    z ∈ convexHull ℝ (((S.filter fun v => ‖q - z‖ ^ 2 - ‖q - v‖ ^ 2 = M) ∪
      (if ‖q - z‖ ^ 2 - 2 = M then {q} else ∅) : Finset V3) : Set V3) :=
  Cover.exists_active S hS z

/-- "These sites are the ones nearest to `q`. Let `ρ` be their distance from `q`. If `ρ < √2`, then `q` itself does
not occur." "If `ρ ≥ √2`, then `q ∈ K`, and sites occur only at distance `√2` from `q`": a site `w` with a
largest term is a nearest site; if `|q-w| < √2` the term of `q` is not largest; and if every site is at distance
at least `√2`, a site with a largest term is at distance `√2` exactly. -/
theorem active_sites {S : Finset V3} {q z w : V3} {M : ℝ} (h1 : ‖q - z‖ ^ 2 - 2 ≤ M)
    (h2 : ∀ v ∈ S, ‖q - z‖ ^ 2 - ‖q - v‖ ^ 2 ≤ M) (hw : ‖q - z‖ ^ 2 - ‖q - w‖ ^ 2 = M) :
    (∀ v ∈ S, dist q w ≤ dist q v) ∧ (dist q w < √2 → ‖q - z‖ ^ 2 - 2 ≠ M) ∧
    (√2 ≤ dist q w → q ∈ Kset S ∧ dist q w = √2) := by
  have s2 : √2 ^ 2 = 2 := by norm_num
  have s0 := Real.sqrt_nonneg 2
  have near : ∀ v ∈ S, dist q w ≤ dist q v := by
    intro v hv
    rw [dist_eq_norm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    linarith [h2 v hv]
  refine ⟨near, fun h => ?_, fun h => ⟨fun v hv => h.trans (near v hv), le_antisymm ?_ h⟩⟩
  · rw [dist_eq_norm] at h
    nlinarith [norm_nonneg (q - w)]
  · rw [dist_eq_norm]
    exact le_sqrt_of_sq_le (by linarith)

/-- "Then `#T ≤ 3`": a cell of the first kind has at most three sites. -/
theorem first_kind_card {S T : Finset V3} (h : (joinCell S T).Nonempty) : T.card ≤ 3 := by
  by_contra h4
  rw [joinCell_big S (by omega)] at h
  exact Set.not_nonempty_empty h

/-! ### The interiors are disjoint -/

/-- `g(p) = |p-o|² - r²` for `p ∈ S`; the last argument is `r²` -/
def gS (o : V3) (r : ℝ) (p : V3) : ℝ := ‖p - o‖ ^ 2 - r
/-- `g(p) = |p-o|² + 2 - r²` for `p ∈ K` -/
def gK (o : V3) (r : ℝ) (p : V3) : ℝ := ‖p - o‖ ^ 2 + 2 - r

/-- First kind, `o = y ∈ K`, `r² = 2`: "`g ≥ 0`, by the definition of `K`", "also `g = 0` at the corners",
"on `K` it vanishes only at `y`". -/
theorem g_first {S T : Finset V3} {y : V3} (hy : y ∈ Apex S T) :
    (∀ p ∈ S, 0 ≤ gS y 2 p) ∧ (∀ p, 0 ≤ gK y 2 p) ∧ (∀ p ∈ T, gS y 2 p = 0) ∧
    ∀ p, gK y 2 p = 0 ↔ p = y := by
  have s2 : √2 ^ 2 = 2 := by norm_num
  refine ⟨fun p hp => sub_nonneg.2 (Kset_sq hy.1 hp), fun p => ?_, fun p hp => ?_, fun p => ?_⟩
  · unfold gK; linarith [sq_nonneg ‖p - y‖]
  · unfold gS; rw [← dist_eq_norm, dist_comm, hy.2 p hp, s2, sub_self]
  · unfold gK
    rw [add_sub_cancel_right, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Second kind, `r² < 2`: "`g ≥ 0`, by the estimate for `|w-c|²`", "`g = 0` at the corners", "on `K` it vanishes
nowhere", and "every other site is farther than `√2` from the center". -/
theorem g_second {S T : Finset V3} (hS : Separated (S : Set V3)) (hT : T ⊆ S) (h4 : T.card = 4)
    (hA : AffineIndependent ℝ (fun w : T => (w : V3))) {o : V3} {r : ℝ} (hr : r < 2)
    (ho : ∀ w ∈ T, ‖w - o‖ ^ 2 = r) :
    (∀ p ∈ S, 0 ≤ gS o r p) ∧ (∀ p ∈ T, gS o r p = 0) ∧ (∀ p, 0 < gK o r p) ∧
    ∀ p ∈ S, p ∉ T → 2 < ‖p - o‖ ^ 2 := by
  have far := fun p hp hpT => simp_far (p := p) hS hT h4 hA hr ho hp hpT
  refine ⟨fun p hp => ?_, fun p hp => sub_eq_zero.2 (ho p hp), fun p => ?_, far⟩
  · by_cases h : p ∈ T
    · exact (sub_eq_zero.2 (ho p h)).ge
    · unfold gS; linarith [far p hp h]
  · unfold gK; linarith [sq_nonneg ‖p - o‖]

/-- "For two cells the difference `g - g'` is the restriction of an affine function, because the terms `|p|²` and
`|p|²+2` cancel." One affine function serves on `S` and on `K`. -/
theorem g_difference_affine (o o' : V3) (r r' : ℝ) : ∃ f : V3 →ᵃ[ℝ] ℝ,
    ∀ p, gS o r p - gS o' r' p = f p ∧ gK o r p - gK o' r' p = f p := by
  refine ⟨((2 : ℝ) • (innerSL ℝ (o' - o)).toLinearMap).toAffineMap +
    AffineMap.const ℝ V3 (‖o‖ ^ 2 - ‖o'‖ ^ 2 - r + r'), fun p => ?_⟩
  have h1 := norm_sub_sq_real p o
  have h2 := norm_sub_sq_real p o'
  change gS o r p - gS o' r' p = 2 * inner ℝ (o' - o) p + (‖o‖ ^ 2 - ‖o'‖ ^ 2 - r + r') ∧
    gK o r p - gK o' r' p = 2 * inner ℝ (o' - o) p + (‖o‖ ^ 2 - ‖o'‖ ^ 2 - r + r')
  simp only [gS, gK, inner_sub_right, real_inner_comm p]
  constructor <;> linarith

/-- "At a common interior point its value is `-∑ λ_p g'(p) ≤ 0` by the weights of the first cell": for an affine
`f` that is `g - g'` at the corners, where `g = 0`. (With the two cells exchanged this is the other half.) -/
theorem value_at_common {ι : Type*} (I : Finset ι) (p : ι → V3) (l g g' : ι → ℝ) (f : V3 →ᵃ[ℝ] ℝ)
    (h0 : ∀ i ∈ I, 0 < l i) (h1 : ∑ i ∈ I, l i = 1) (hg : ∀ i ∈ I, g i = 0) (hg' : ∀ i ∈ I, 0 ≤ g' i)
    (hf : ∀ i ∈ I, g i - g' i = f (p i)) :
    f (∑ i ∈ I, l i • p i) = -∑ i ∈ I, l i * g' i ∧ f (∑ i ∈ I, l i • p i) ≤ 0 ∧
    (f (∑ i ∈ I, l i • p i) = 0 → ∀ i ∈ I, g' i = 0) := by
  have e : f (∑ i ∈ I, l i • p i) = ∑ i ∈ I, l i * f (p i) := by
    have := I.map_affineCombination p l h1 f
    rw [I.affineCombination_eq_linear_combination _ _ h1,
      I.affineCombination_eq_linear_combination _ _ h1] at this
    simpa using this
  have e1 : f (∑ i ∈ I, l i • p i) = -∑ i ∈ I, l i * g' i := by
    rw [e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [← hf i hi, hg i hi]; ring
  have hn : ∀ i ∈ I, 0 ≤ l i * g' i := fun i hi => mul_nonneg (h0 i hi).le (hg' i hi)
  refine ⟨e1, by rw [e1]; linarith [Finset.sum_nonneg hn], fun h i hi => ?_⟩
  rw [e1, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg hn] at h
  exact (mul_eq_zero.1 (h i hi)).resolve_left (h0 i hi).ne'

/-- "The vectors `v-y` have length `√2` and scalar products at most `0`, since the sites are at least `2` apart." -/
theorem apex_vectors {S T : Finset V3} (hS : Separated (S : Set V3)) (hT : T ⊆ S) {y : V3} (hy : y ∈ Apex S T) :
    (∀ v ∈ T, ‖v - y‖ = √2) ∧ ∀ v ∈ T, ∀ w ∈ T, v ≠ w → inner ℝ (v - y) (w - y) ≤ 0 := by
  have h1 : ∀ v ∈ T, ‖v - y‖ = √2 := fun v hv => by rw [← dist_eq_norm, dist_comm, hy.2 v hv]
  refine ⟨h1, fun v hv w hw h => ?_⟩
  have := sep_sq hS (hT hv) (hT hw) h
  rw [inner_of_dist, h1 v hv, h1 w hw, sq_sqrt (by norm_num)]; linarith

/-- The point `z` is interior to the cell of the first kind on `T` and `y`. -/
def InFirst (S T : Finset V3) (y z : V3) : Prop :=
  y ∈ Apex S T ∧ LinearIndependent ℝ (fun w : T => (w : V3) - y) ∧
    ∃ c : V3 → ℝ, (∀ w ∈ T, 0 < c w) ∧ ∑ w ∈ T, c w < 1 ∧ z = y + ∑ w ∈ T, c w • (w - y)

/-- "and the two cells agree": the interiors of any two different cells are disjoint. First kind against first kind
(sites and apex agree), first against second, second against second. -/
theorem cells_agree {S : Finset V3} (hS : Separated (S : Set V3)) {T T' : Finset V3} (hT : T ⊆ S)
    (hT' : T' ⊆ S) (hne : T.Nonempty) (hne' : T'.Nonempty) {z : V3} :
    (∀ y y', InFirst S T y z → InFirst S T' y' z → T = T' ∧ y = y') ∧
    (∀ y, InFirst S T y z → z ∉ simpCell T') ∧
    (z ∈ simpCell T → z ∈ simpCell T' → T = T') := by
  classical
  have key : ∀ (T : Finset V3) (y : V3), InFirst S T y z → ∃ c d, 0 < d ∧ Rep S T z y 2 c d := by
    rintro T y ⟨⟨hyK, hyT⟩, li, c, hc, hc1, rfl⟩
    refine ⟨c, 1 - ∑ w ∈ T, c w, by linarith, hc, by ring, ?_, ?_, fun p hp => Kset_sq hyK hp,
      Or.inl ⟨by linarith, rfl, hyK, li⟩⟩
    · simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
      abel
    · intro w hw
      rw [← dist_eq_norm, dist_comm, hyT w hw, sq_sqrt (by norm_num)]
  have mem : ∀ (T : Finset V3) (y : V3), InFirst S T y z → z ∈ joinCell S T := fun T y h => ⟨y, h⟩
  have dis : ∀ {T T' : Finset V3}, T ⊆ S → T' ⊆ S → T.Nonempty → T'.Nonempty →
      z ∈ tile S T → z ∈ tile S T' → T = T' := by
    intro T T' hT hT' hn hn' h h'
    by_contra hh
    exact Set.disjoint_left.1 (tileDisjoint S hS T hT T' hT' hn hn' hh) h h'
  refine ⟨fun y y' h h' => ⟨dis hT hT' hne hne' (Or.inl (mem _ _ h)) (Or.inl (mem _ _ h')), ?_⟩,
    fun y h h' => ?_, fun h h' => dis hT hT' hne hne' (Or.inr h) (Or.inr h')⟩
  · obtain ⟨c, d, hd, R⟩ := key T y h
    obtain ⟨c', d', hd', R'⟩ := key T' y' h'
    have h := (mul_eq_zero.1 (R.vanish hT hT' R').2).resolve_left hd.ne'
    have : ‖y - y'‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · have e := dis hT hT' hne hne' (Or.inl (mem _ _ h)) (Or.inr h')
    subst e
    have h3 := first_kind_card ⟨z, mem _ _ h⟩
    have h4 := h'.1.1
    omega

/-! ### The cells lie in `U` -/

/-- "Four sites with weights `λ_v` satisfy `∑ λ_v|v-z|² = r² - |z-o|² < 2`." -/
theorem second_kind_identity (T : Finset V3) (l : V3 → ℝ) {o : V3} {r : ℝ} (h1 : ∑ v ∈ T, l v = 1)
    (ho : ∀ v ∈ T, ‖v - o‖ ^ 2 = r) (hr : r < 2) :
    let z := ∑ v ∈ T, l v • v
    ∑ v ∈ T, l v * ‖v - z‖ ^ 2 = r - ‖z - o‖ ^ 2 ∧ r - ‖z - o‖ ^ 2 < 2 := by
  intro z
  refine ⟨?_, by linarith [sq_nonneg ‖z - o‖]⟩
  have e : ∀ v ∈ T, l v * ‖v - z‖ ^ 2 =
      l v * (r + ‖z - o‖ ^ 2) - 2 * (l v * inner ℝ (v - o) (z - o)) := by
    intro v hv
    have := norm_sub_sq_real (v - o) (z - o)
    rw [sub_sub_sub_cancel_right] at this
    rw [this, ho v hv]; ring
  have hz : ∑ v ∈ T, l v • (v - o) = z - o := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]; rfl
  have h3 : ∑ v ∈ T, l v * inner ℝ (v - o) (z - o) = ‖z - o‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [← hz]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun v _ => (real_inner_smul_left _ _ _).symm
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, ← Finset.mul_sum, h3]
  ring

/-- "In the first kind, `z` lies strictly between `y` and a point `p = ∑ λ_v v` of `conv T`, with `∑ λ_v = 1`. Then
`∑ λ_v|v-z|² = 2 - |p-y|² + |p-z|² < 2`." -/
theorem first_kind_identity (T : Finset V3) (l : V3 → ℝ) {y : V3} {t : ℝ} (h1 : ∑ v ∈ T, l v = 1)
    (hy : ∀ v ∈ T, ‖v - y‖ ^ 2 = 2) (h0 : 0 < t) (ht : t < 1) (hp : ∑ v ∈ T, l v • v ≠ y) :
    let p := ∑ v ∈ T, l v • v
    let z := y + t • (p - y)
    ∑ v ∈ T, l v * ‖v - z‖ ^ 2 = 2 - ‖p - y‖ ^ 2 + ‖p - z‖ ^ 2 ∧ 2 - ‖p - y‖ ^ 2 + ‖p - z‖ ^ 2 < 2 := by
  intro p z
  have hz : ∑ v ∈ T, l v • (v - y) = p - y := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]; rfl
  have e : ∀ v ∈ T, l v * ‖v - z‖ ^ 2 =
      l v * (2 + t ^ 2 * ‖p - y‖ ^ 2) - 2 * t * (l v * inner ℝ (v - y) (p - y)) := by
    intro v hv
    have h : v - z = (v - y) - t • (p - y) := by simp only [z]; abel
    rw [h, norm_sub_sq_real, hy v hv, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h3 : ∑ v ∈ T, l v * inner ℝ (v - y) (p - y) = ‖p - y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [← hz]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun v _ => (real_inner_smul_left _ _ _).symm
  have h4 : ‖p - z‖ ^ 2 = (1 - t) ^ 2 * ‖p - y‖ ^ 2 := by
    have h : p - z = (1 - t) • (p - y) := by simp only [z]; module
    rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h5 : 0 < ‖p - y‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hp); positivity
  constructor
  · rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, ← Finset.mul_sum, h3, h4]
    ring
  · rw [h4]; nlinarith [mul_pos (mul_pos h0 (by linarith : 0 < 2 - t)) h5]

/-! ### One turn around a bond -/

/-- "Every straight side has the perpendicular foot in its interior, the circumcenter for the two ends and a third
site. Its ray points along the projection of that site, the outward normal to the side." Here `c` is the
circumcenter of `A, B, C`, the foot from the midpoint of the bond `AC` is `c`, and `c` minus the midpoint is a
positive multiple of the part of `B` perpendicular to `AC`. (That `c` is interior to the side is
`center_relInterior`.) -/
theorem foot_ray {S : Finset V3} (hS : Separated (S : Set V3)) {A B C c : V3} {r : ℝ}
    (hT : ({A, B, C} : Finset V3) ⊆ S) (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C)
    (hc : Circ ({A, B, C} : Finset V3) c r) (hr : r < √2) :
    inner ℝ (c - midpoint ℝ A C) (C - A) = 0 ∧
    ∃ t : ℝ, 0 < t ∧ ∃ s : ℝ, inner ℝ (B - midpoint ℝ A C - s • (C - A)) (C - A) = 0 ∧
      c - midpoint ℝ A C = t • (B - midpoint ℝ A C - s • (C - A)) := by
  obtain ⟨l, h0, h1, h2⟩ := exists_pos_weights hS hT hc hr
  have hm : midpoint ℝ A C = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • C := by
    rw [midpoint_eq_smul_add]; simp [smul_add]
  have e1 : inner ℝ (c - midpoint ℝ A C) (C - A) = 0 := by
    have a := hc.dist A (by simp)
    have b := hc.dist C (by simp)
    have h3 : ‖A - c‖ ^ 2 = ‖C - c‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, a, b]
    rw [norm_sub_sq_real, norm_sub_sq_real] at h3
    rw [hm]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm A C]
    rw [real_inner_comm c A, real_inner_comm c C] at *
    linarith
  refine ⟨e1, l B, h0 B (by simp), ?_⟩
  have hlB := h0 B (by simp)
  rw [Finset.sum_insert (by simp [hAB, hAC]), Finset.sum_insert (by simp [hBC]), Finset.sum_singleton] at h1 h2
  have key : c - midpoint ℝ A C =
      l B • (B - midpoint ℝ A C - (-((l C - l A) / (2 * l B))) • (C - A)) := by
    have : l B • (-((l C - l A) / (2 * l B))) • (C - A) = (-((l C - l A) / 2)) • (C - A) := by
      rw [smul_smul]; congr 1; field_simp
    rw [smul_sub, this, ← h2, hm]
    have hA : l A = 1 - l B - l C := by linarith
    rw [hA]; module
  refine ⟨_, ?_, key⟩
  have := e1
  rw [key, real_inner_smul_left] at this
  exact (mul_eq_zero.1 this).resolve_left hlB.ne'

/-! ### The two local signs -/

/-- The regular tetrahedron and octahedron of side `2`: "their respective dihedrals `arccos(1/3)` and
`π - arccos(1/3)`". The second is read off at an outer edge of a quarter of the octahedron (diagonal `2√2`). -/
theorem dihedrals : dih 2 2 2 2 2 2 = arccos (1 / 3) ∧
    dih 2 2 2 2 2 (2 * √2) = π - arccos (1 / 3) := by
  have s2 : √2 ^ 2 = 2 := by norm_num
  constructor
  · unfold dih perp rad2 axial; norm_num
  · rw [← arccos_neg]
    unfold dih perp rad2 axial
    rw [mul_pow, s2]; norm_num

/-- "The three spherical lunes at a corner have areas twice their angles. They cover the spherical triangle three
times and one of each antipodal pair of the six remaining regions once, giving total area `2π + 2Ω`." With
`Ω = solidA` this is the relation of the areas; that `solidA` is the solid angle is `tet_solid`. -/
theorem lune_areas (x p q a b z : ℝ) :
    2 * dih x p q a b z + 2 * dih p x q a z b + 2 * dih a p z x b q = 2 * π + 2 * solidA x p q a b z := by
  unfold solidA; ring

/-- "for outward face normals `n_i` of unit length … The coefficient of `dn_i` in the sum is
`∑_j |e_ij| n_j / sin θ_ij`. Its projection onto face `i` vanishes, since the projected terms are its outward edge
normals weighted by length." `n` is the normal of face `i`, `m j` the other three normals, `n·m_j = -cos θ_j`,
`m_j + cos θ_j n = sin θ_j ν_j` with the outward edge normals `ν_j` of the face; `∑ |e_j| ν_j = 0` for a triangle. -/
theorem schlafli_projection {n : V3} {m ν : Fin 3 → V3} {e θ : Fin 3 → ℝ} (hn : ‖n‖ = 1)
    (hm : ∀ j, inner ℝ n (m j) = -cos (θ j)) (hs : ∀ j, sin (θ j) ≠ 0)
    (hν : ∀ j, m j - (inner ℝ n (m j) : ℝ) • n = sin (θ j) • ν j) (hsum : ∑ j, e j • ν j = 0) :
    let v := ∑ j, (e j / sin (θ j)) • m j
    v - (inner ℝ n v : ℝ) • n = 0 := by
  intro v
  have e1 : ∀ j, (e j / sin (θ j)) • m j = e j • ν j - (e j / sin (θ j) * cos (θ j)) • n := by
    intro j
    have : m j = sin (θ j) • ν j - cos (θ j) • n := by
      rw [← hν j, hm j, neg_smul, sub_neg_eq_add, add_sub_cancel_right]
    rw [this, smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ (hs j)]
  have hv : v = (-∑ j, e j / sin (θ j) * cos (θ j)) • n := by
    simp only [v, e1, Finset.sum_sub_distrib, hsum, zero_sub, ← Finset.sum_smul, neg_smul]
  rw [hv, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  simp

/-- The edge normals of a triangle weighted by length: with a unit normal `n` of the face, `|e| ν_e = e × n`. -/
theorem edge_normals_sum (A B C n : Fin 3 → ℝ) :
    crossProduct (B - A) n + crossProduct (C - B) n + crossProduct (A - C) n = 0 := by
  rw [← LinearMap.map_add₂, ← LinearMap.map_add₂,
    show B - A + (C - B) + (A - C) = 0 by abel, LinearMap.map_zero₂]

/-- The display before (V): "`0 ≤ ∑_X G_X = |U| - 2πk₁ #S + πk₂ ∑_v (12 - D_v)`." -/
theorem sum_of_scores (hA : SignA4) (hG : GapBounds) (hT : TurnSign) {S : Finset V3}
    (hS : Separated (S : Set V3)) (C : Cells S) :
    0 ≤ total C ∧ total C = (volume (⋃ v ∈ S, Metric.ball v √2)).toReal - 2 * π * k₁ * S.card
      + π * k₂ * ∑ v ∈ S, (12 - deficit S v) := by
  refine ⟨total_nonneg C hS hA hG hT, ?_⟩
  rw [total_eq]
  have : ∀ v, ∑ w ∈ S.erase v, K (dist v w) = k₂ * (12 - deficit S v) := by
    intro v
    simp only [K_eq, ← Finset.mul_sum, deficit, dist_comm v]
    ring
  simp only [this, ← Finset.mul_sum]; ring

end
end KeplerHand.Vol
