module

public import KeplerHand.Hull.Fan

/-! Section 2.1 "The signed angle", paragraph "The triangulation", as printed.
A face of the hull of the unit vectors `v i` is the set `tight v 1 m` of the points on a supporting
plane `⟪m, ·⟫ = 1`, when it has at least three points.
* `extreme_eq`: the vertices of the hull are exactly the directions.
* `on_circle`: the vertices of a face lie on a circle; `li_of_face`: no three on a line.
* `faces_meet`, `faces_meet_card`, `faces_meet_side`: two faces of the hull meet in a common edge, vertex or not at all.
* `diagonal_boundary`: a diagonal meets the boundary of its face only at its ends.
The triangles are in `Hull/Triangulation.lean`. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators Topology
open Set Metric
namespace KeplerHand.Hull
variable {n : ℕ} {v : Fin n → V3} {y : Fin n → ℝ}

/-- the points on the supporting plane `⟪m, ·⟫ = 1` -/
noncomputable abbrev onPlane (v : Fin n → V3) (m : V3) : Finset (Fin n) := tight v (fun _ => 1) m
abbrev Supp (v : Fin n → V3) (m : V3) : Prop := Feas v (fun _ => 1) m
/-- the convex hull of the points with index in `f` -/
abbrev hullOf (v : Fin n → V3) (f : Finset (Fin n)) : Set V3 := convexHull ℝ (v '' (f : Set (Fin n)))
/-- `xy` is an edge of the polygon `F`: the plane through it and the origin has the others of `F` on
one side. -/
def Side (v : Fin n → V3) (F : Finset (Fin n)) (x z : Fin n) : Prop :=
  x ∈ F ∧ z ∈ F ∧ x ≠ z ∧
    ∃ d : V3, ⟪d, v x⟫ = 0 ∧ ⟪d, v z⟫ = 0 ∧ ∀ i ∈ F, i ≠ x → i ≠ z → ⟪d, v i⟫ < 0

lemma mem_hullOf {f : Finset (Fin n)} {x : V3} : x ∈ hullOf v f ↔
    ∃ k : Fin n → ℝ, (∀ i, 0 ≤ k i) ∧ ∑ i ∈ f, k i = 1 ∧ x = ∑ i ∈ f, k i • v i := by
  classical
  constructor
  · intro hx
    refine convexHull_min (t := {x | ∃ k : Fin n → ℝ, (∀ i, 0 ≤ k i) ∧ ∑ i ∈ f, k i = 1 ∧
      x = ∑ i ∈ f, k i • v i}) ?_ ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      have hi : i ∈ f := hi
      exact ⟨fun j => if j = i then 1 else 0, fun j => by positivity, by simp [hi], by simp [hi]⟩
    · rintro _ ⟨k, h0, h1, rfl⟩ _ ⟨l, l0, l1, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * k i + b * l i, fun i => ?_, ?_, ?_⟩
      · have := h0 i; have := l0 i; positivity
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, l1]; linarith
      · simp only [add_smul, Finset.sum_add_distrib, mul_smul, Finset.smul_sum]
  · rintro ⟨k, h0, h1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) h1
      fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩

lemma inner_comb (m : V3) (f : Finset (Fin n)) (k : Fin n → ℝ) :
    ⟪m, ∑ i ∈ f, k i • v i⟫ = ∑ i ∈ f, k i * ⟪m, v i⟫ := by
  rw [inner_sum]; exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right]

/-- nonnegative weights with value `Σ k` on a supporting plane sit on that plane -/
lemma weights_on {m : V3} (hm : Supp v m) {f : Finset (Fin n)} {k : Fin n → ℝ} (h0 : ∀ i, 0 ≤ k i)
    (h : ∑ i ∈ f, k i ≤ ⟪m, ∑ i ∈ f, k i • v i⟫) : ∀ i ∈ f, k i ≠ 0 → i ∈ onPlane v m := by
  intro i hi hk
  rw [inner_comb] at h
  have h1 : ∑ i ∈ f, k i * (1 - ⟪m, v i⟫) ≤ 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_one]; linarith
  have h2 := fun j (_ : j ∈ f) => mul_nonneg (h0 j) (sub_nonneg.2 (hm j))
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (le_antisymm h1 (Finset.sum_nonneg h2)) i hi
  rw [mem_tight]
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h hk
  · linarith

/-! ### Points of the sphere -/

section sphere
variable (hv : ∀ i, ‖v i‖ = 1) (hinj : ∀ i j, i ≠ j → v i ≠ v j)
include hv hinj

lemma dot_lt {i j : Fin n} (hij : i ≠ j) : ⟪v i, v j⟫ < 1 := by
  have h := norm_pos_iff.2 (sub_ne_zero.2 (hinj i j hij))
  have h2 := norm_sub_sq_real (v i) (v j)
  rw [hv, hv] at h2
  have := pow_pos h 2
  linarith

omit hv hinj in
/-- A point of the sphere is not a convex combination of other points of the sphere. -/
theorem not_convex_comb {x : V3} (hx : ‖x‖ = 1) {S : Set V3} (hS : S ⊆ sphere 0 1) (h : x ∉ S) :
    x ∉ convexHull ℝ S := by
  intro hc
  have : convexHull ℝ S ⊆ {z | ⟪x, z⟫ < 1} := by
    refine convexHull_min (fun z hz => ?_) (convex_halfSpace_lt (innerₛₗ ℝ x).isLinear 1)
    have hz1 : ‖z‖ = 1 := by simpa using hS hz
    have hne : x ≠ z := fun e => h (e ▸ hz)
    have h1 := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h2 := norm_sub_sq_real x z
    rw [hx, hz1] at h2
    have := pow_pos h1 2
    simp only [Set.mem_ofPred_eq]; linarith
  have := this hc
  simp only [Set.mem_ofPred_eq, real_inner_self_eq_norm_sq, hx] at this
  norm_num at this

omit hinj in
/-- The vertices of the hull are exactly the directions. -/
theorem extreme_eq : (convexHull ℝ (range v)).extremePoints ℝ = range v := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i, rfl⟩
  refine ((convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).2
    ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, fun h => ?_⟩
  have hb : convexHull ℝ (range v) ⊆ closedBall 0 1 :=
    convexHull_min (by rintro _ ⟨j, rfl⟩; simp [hv]) (convex_closedBall _ _)
  have : convexHull ℝ (convexHull ℝ (range v) \ {v i}) ⊆ {z | ⟪v i, z⟫ < 1} := by
    refine convexHull_min (fun z hz => ?_) (convex_halfSpace_lt (innerₛₗ ℝ (v i)).isLinear 1)
    have hz1 : ‖z‖ ≤ 1 := by simpa using hb hz.1
    have h1 := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz.2 : v i ≠ z))
    have h2 := norm_sub_sq_real (v i) z
    rw [hv] at h2
    have := pow_pos h1 2
    have := pow_le_one₀ (n := 2) (norm_nonneg z) hz1
    simp only [Set.mem_ofPred_eq]; linarith
  have := this h
  simp only [Set.mem_ofPred_eq, real_inner_self_eq_norm_sq, hv] at this
  norm_num at this

/-- No three points of the sphere lie on a line. -/
lemma not_collinear {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {β γ : ℝ}
    (h1 : β + γ = 1) : v i ≠ β • v j + γ • v k := by
  intro h
  have hs := dot_lt hv hinj hjk
  have e : ⟪v i, v i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  rw [h] at e
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, hv, real_inner_comm (v j) (v k)] at e
  have e' : β * γ * (1 - ⟪v j, v k⟫) = 0 := by
    have : γ = 1 - β := by linarith
    subst this; linear_combination (-1 / 2 : ℝ) * e
  rcases mul_eq_zero.1 e' with h0 | h0
  · rcases mul_eq_zero.1 h0 with h0 | h0
    · subst h0; rw [zero_add] at h1; subst h1
      exact hinj i k hik (by simpa using h)
    · subst h0; rw [add_zero] at h1; subst h1
      exact hinj i j hij (by simpa using h)
  · linarith

/-- Three points of a face are independent: its plane misses the origin. -/
lemma li_of_face {m : V3} {i j k : Fin n} (hi : i ∈ onPlane v m) (hj : j ∈ onPlane v m)
    (hk : k ∈ onPlane v m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    LinearIndepOn ℝ v (({i, j, k} : Finset (Fin n)) : Set (Fin n)) := by
  classical
  rw [mem_tight] at hi hj hk
  rw [linearIndepOn_finset_iff]
  have key : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → ⟪m, v a⟫ = 1 → ⟪m, v b⟫ = 1 → ⟪m, v c⟫ = 1 →
      ∀ α β γ : ℝ, α • v a + β • v b + γ • v c = 0 → α = 0 := by
    intro a b c hab hac hbc ha hb hc α β γ h
    by_contra h0
    have hm := congrArg (fun z => ⟪m, z⟫) h
    simp only [inner_add_right, inner_smul_right, ha, hb, hc, inner_zero_right, mul_one] at hm
    refine not_collinear hv hinj hab hac hbc (β := -β / α) (γ := -γ / α) (by field_simp; linarith) ?_
    have : α • v a = (-β) • v b + (-γ) • v c := by
      rw [neg_smul, neg_smul, ← sub_eq_zero, ← h]; abel
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← this, smul_smul,
      inv_mul_cancel₀ h0, one_smul]
  intro g hg
  rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton] at hg
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact key _ j k hij hik hjk hi hj hk _ (g j) (g k) (by rw [← hg]; abel)
  · exact key _ i k hij.symm hjk hik hj hi hk _ (g i) (g k) (by rw [← hg]; abel)
  · exact key _ i j hik.symm hjk.symm hij hk hi hj _ (g i) (g j) (by rw [← hg]; abel)

omit hinj in
/-- A supporting plane `⟪m, ·⟫ = 1` meets the sphere in the circle about `m/‖m‖²` of radius
`√(1 - 1/‖m‖²)`. -/
theorem on_circle {m : V3} (hm : m ≠ 0) {i : Fin n} (hi : i ∈ onPlane v m) :
    ⟪m, v i - (‖m‖ ^ 2)⁻¹ • m⟫ = 0 ∧ ‖v i - (‖m‖ ^ 2)⁻¹ • m‖ = √(1 - (‖m‖ ^ 2)⁻¹) := by
  rw [mem_tight] at hi
  have h0 : ‖m‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hm)
  constructor
  · rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hi, inv_mul_cancel₀ h0,
      sub_self]
  · rw [← Real.sqrt_sq (norm_nonneg (v i - _)), norm_sub_sq_real, hv, inner_smul_right,
      real_inner_comm, hi, norm_smul, mul_pow, norm_inv, norm_pow, norm_norm]
    congr 1; field_simp; ring

/-! ### Two faces of the hull -/

omit hv hinj in
/-- Two faces of the hull meet in the hull of their common vertices. -/
theorem faces_meet {m m' : V3} (hm : Supp v m) :
    hullOf v (onPlane v m) ∩ hullOf v (onPlane v m') = hullOf v (onPlane v m ∩ onPlane v m') := by
  classical
  refine Subset.antisymm ?_ (subset_inter
    (convexHull_mono (image_mono (by simp))) (convexHull_mono (image_mono (by simp))))
  rintro x ⟨h1, h2⟩
  obtain ⟨k, k0, k1, hk⟩ := mem_hullOf.1 h1
  obtain ⟨l, l0, l1, hl⟩ := mem_hullOf.1 h2
  have hx : ⟪m, x⟫ = 1 := by
    rw [hk, inner_comb, ← k1]
    exact Finset.sum_congr rfl fun i hi => by rw [mem_tight.1 hi, mul_one]
  have hw := weights_on hm l0 (f := onPlane v m') (by rw [← hl, hx, l1])
  have hs : ∀ i ∈ onPlane v m', i ∉ onPlane v m ∩ onPlane v m' → l i = 0 := fun i hi h => by
    by_contra h0; exact h (Finset.mem_inter.2 ⟨hw i hi h0, hi⟩)
  refine mem_hullOf.2 ⟨l, l0, ?_, ?_⟩
  · rw [← l1]; exact Finset.sum_subset Finset.inter_subset_right hs
  · rw [hl]; exact (Finset.sum_subset Finset.inter_subset_right fun i hi h => by
      rw [hs i hi h, zero_smul]).symm

/-- Two different faces have at most two common vertices. -/
theorem faces_meet_card {m m' : V3} (hne : m ≠ m') : (onPlane v m ∩ onPlane v m').card ≤ 2 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.1 h
  simp only [Finset.mem_inter] at hi hj hk
  have hL := li_of_face hv hinj hi.1 hj.1 hk.1 hij hik hjk
  have h3 : ({i, j, k} : Finset (Fin n)).card = 3 := Finset.card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩
  obtain ⟨c, hc⟩ := exists_comb hL h3 (m - m')
  refine hne (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_))
  nth_rw 2 [hc]
  rw [inner_comb]
  refine Finset.sum_eq_zero fun t ht => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rw [inner_sub_left]
  rcases ht with rfl | rfl | rfl
  · rw [mem_tight.1 hi.1, mem_tight.1 hi.2, sub_self, mul_zero]
  · rw [mem_tight.1 hj.1, mem_tight.1 hj.2, sub_self, mul_zero]
  · rw [mem_tight.1 hk.1, mem_tight.1 hk.2, sub_self, mul_zero]

omit hv hinj in
/-- Two common vertices of two different faces are the ends of a common edge of their polygons. -/
theorem faces_meet_side {m m' : V3} (hm : Supp v m) {x z : Fin n} (hxz : x ≠ z)
    (hx : x ∈ onPlane v m ∩ onPlane v m') (hz : z ∈ onPlane v m ∩ onPlane v m')
    (h2 : (onPlane v m ∩ onPlane v m').card ≤ 2) : Side v (onPlane v m') x z := by
  classical
  have e : ({x, z} : Finset (Fin n)) = onPlane v m ∩ onPlane v m' := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by rwa [Finset.card_pair hxz])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  simp only [Finset.mem_inter, mem_tight] at hx hz
  refine ⟨mem_tight.2 hx.2, mem_tight.2 hz.2, hxz, m - m', by rw [inner_sub_left, hx.1, hx.2, sub_self],
    by rw [inner_sub_left, hz.1, hz.2, sub_self], fun i hi h3 h4 => ?_⟩
  have h5 : ⟪m, v i⟫ ≠ 1 := fun h => by
    have : i ∈ onPlane v m ∩ onPlane v m' := Finset.mem_inter.2 ⟨mem_tight.2 h, hi⟩
    rw [← e] at this; simp [h3, h4] at this
  have := lt_of_le_of_ne (hm i) h5
  rw [inner_sub_left, mem_tight.1 hi]; linarith

omit hv hinj in
/-- A diagonal (or side) `ab` of a face meets a side `xz` of its polygon only at its ends, unless
it is that side. -/
theorem diagonal_boundary {m : V3} {a b x z : Fin n} (ha : a ∈ onPlane v m) (hb : b ∈ onPlane v m)
    (hs : Side v (onPlane v m) x z) (hne : ({a, b} : Finset (Fin n)) ≠ {x, z}) (hab : a ≠ b) :
    segment ℝ (v a) (v b) ∩ segment ℝ (v x) (v z) ⊆ {v a, v b} := by
  classical
  rintro q ⟨⟨α, β, h0, h1, h2, rfl⟩, ⟨γ, δ, -, -, -, h⟩⟩
  obtain ⟨hx, hz, hxz, d, d1, d2, d3⟩ := hs
  have hd := congrArg (fun w => ⟪d, w⟫) h
  simp only [inner_add_right, inner_smul_right, d1, d2, mul_zero, add_zero] at hd
  have hle : ∀ i ∈ onPlane v m, ⟪d, v i⟫ ≤ 0 := fun i hi => by
    by_cases h1 : i = x
    · rw [h1, d1]
    by_cases h2 : i = z
    · rw [h2, d2]
    exact (d3 i hi h1 h2).le
  have ea : α * ⟪d, v a⟫ = 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos h0 (hle a ha)
    have := mul_nonpos_of_nonneg_of_nonpos h1 (hle b hb)
    linarith
  have eb : β * ⟪d, v b⟫ = 0 := by linarith
  have hon : ∀ i ∈ onPlane v m, ⟪d, v i⟫ = 0 → i = x ∨ i = z := fun i hi h0 => by
    by_contra hc; push Not at hc
    have := d3 i hi hc.1 hc.2; linarith
  rcases mul_eq_zero.1 ea with h3 | h3
  · subst h3; rw [zero_add] at h2; subst h2; simp
  rcases mul_eq_zero.1 eb with h4 | h4
  · subst h4; rw [add_zero] at h2; subst h2; simp
  refine absurd ?_ hne
  rcases hon a ha h3 with rfl | rfl <;> rcases hon b hb h4 with rfl | rfl
  · exact absurd rfl hab
  · rfl
  · exact Finset.pair_comm _ _
  · exact absurd rfl hab

end sphere
end KeplerHand.Hull
