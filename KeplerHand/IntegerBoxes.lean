module

public import KeplerHand.Statements

/-! The step from the finite union theorem to a statement about natural numbers: a set `S` of points of
`{0, …, mn}³` with mutual distances at least `2m` has at most `(n+2)³/(4√2)` points.

Divide by `m` and place `k³` translates of `S` by multiples of `n+2` side by side. They are the centers of
disjoint unit balls, and the balls of radius `√2` about them lie in a cube of side `k(n+2)+4`. The finite
union theorem gives `4√2 · k³ · #S ≤ (k(n+2)+4)³`; divide by `k³` and let `k → ∞`. -/

@[expose] public section

open MeasureTheory Filter Topology
namespace KeplerHand

/-- a cube of side `L + 4` with lower corner `(-2,-2,-2)` -/
def bigCube (L : ℝ) : Set V3 := {x | ∀ i, x i ∈ Set.Icc (-2 : ℝ) (L + 2)}

lemma volume_bigCube {L : ℝ} (hL : 0 ≤ L) : volume (bigCube L) = ENNReal.ofReal ((L + 4) ^ 3) := by
  have h : bigCube L = (WithLp.ofLp : V3 → Fin 3 → ℝ) ⁻¹'
      Set.Icc (fun _ => (-2 : ℝ)) (fun _ => L + 2) := by
    ext x; simp [bigCube, Pi.le_def, forall_and]
  rw [h, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by linarith)]
  congr 2; ring

/-- the finite union theorem for centers in a cube -/
lemma card_le_of_cube (h : FiniteUnion) {S : Finset V3} (hS : Separated (S : Set V3)) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ v ∈ S, ∀ i, v i ∈ Set.Icc 0 L) : 4 * √2 * S.card ≤ (L + 4) ^ 3 := by
  refine (h S hS).trans ?_
  have hsub : (⋃ v ∈ S, Metric.ball v √2) ⊆ bigCube L := by
    intro x hx i
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hx
    obtain ⟨v, hv, hd⟩ := hx
    have h1 : |x i - v i| ≤ dist x v := by
      rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (x - v) i
    have h2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h3 := abs_le.1 (h1.trans (hd.le.trans h2.le))
    have h4 := hc v hv i
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have h5 := measure_mono (μ := volume) hsub
  rw [volume_bigCube hL] at h5
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h5
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

/-- the translate by `T·a` of the point `x/m` -/
noncomputable def cellPt (m T : ℕ) {k : ℕ} (q : (Fin 3 → Fin k) × (Fin 3 → ℕ)) : V3 :=
  !₂[(q.2 0 : ℝ) / m + T * (q.1 0 : ℕ), (q.2 1 : ℝ) / m + T * (q.1 1 : ℕ),
    (q.2 2 : ℝ) / m + T * (q.1 2 : ℕ)]

lemma cellPt_apply (m T : ℕ) {k : ℕ} (q : (Fin 3 → Fin k) × (Fin 3 → ℕ)) (i : Fin 3) :
    cellPt m T q i = (q.2 i : ℝ) / m + T * (q.1 i : ℕ) := by
  fin_cases i <;> simp [cellPt]

/-- two such points are at distance at least two -/
lemma cellPt_sep {m n k : ℕ} (hm : 1 ≤ m) {S : Finset (Fin 3 → ℕ)} (hb : ∀ x ∈ S, ∀ i, x i ≤ m * n)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (4 : ℝ) * m ^ 2 ≤ ∑ i, ((x i : ℝ) - y i) ^ 2)
    {p q : (Fin 3 → Fin k) × (Fin 3 → ℕ)} (hp : p.2 ∈ S) (hq : q.2 ∈ S) (hpq : p ≠ q) :
    2 ≤ dist (cellPt m (n + 2) p) (cellPt m (n + 2) q) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [EuclideanSpace.dist_eq, Real.le_sqrt (by norm_num) (by positivity)]
  by_cases h : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun e => hpq (Prod.ext h e)
    have h3 := hs _ hp _ hq h2
    have h4 : ∀ i, dist (cellPt m (n + 2) p i) (cellPt m (n + 2) q i) ^ 2
        = ((p.2 i : ℝ) - q.2 i) ^ 2 / (m : ℝ) ^ 2 := by
      intro i
      rw [Real.dist_eq, sq_abs, cellPt_apply, cellPt_apply, h, ← div_pow]; congr 1; ring
    rw [Finset.sum_congr rfl fun i _ => h4 i, ← Finset.sum_div, le_div_iff₀ (by positivity)]
    linarith
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => dist (cellPt m (n + 2) p i) (cellPt m (n + 2) q i) ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
    have key : ∀ (u v : (Fin 3 → Fin k) × (Fin 3 → ℕ)), u.2 ∈ S → v.2 ∈ S → (u.1 i : ℕ) < v.1 i →
        2 ≤ cellPt m (n + 2) v i - cellPt m (n + 2) u i := by
      intro u v hu hv huv
      have h1 : ((u.1 i : ℕ) : ℝ) + 1 ≤ (v.1 i : ℕ) := by exact_mod_cast huv
      have h2 : (u.2 i : ℝ) / m ≤ n := by
        rw [div_le_iff₀ hm0, mul_comm]; exact_mod_cast hb _ hu i
      have h3 : (0 : ℝ) ≤ (v.2 i : ℝ) / m := by positivity
      rw [cellPt_apply, cellPt_apply]
      have h4 : (0 : ℝ) ≤ n + 2 := by positivity
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 h4]
    rw [Real.dist_eq, sq_abs]
    rcases lt_or_gt_of_ne (fun e => hi (Fin.ext e) : (p.1 i : ℕ) ≠ q.1 i) with h1 | h1
    · nlinarith [key p q hp hq h1]
    · nlinarith [key q p hq hp h1]

/-- the count for `k³` cells -/
lemma cells_count (h : FiniteUnion) {m n : ℕ} (hm : 1 ≤ m) {S : Finset (Fin 3 → ℕ)}
    (hb : ∀ x ∈ S, ∀ i, x i ≤ m * n)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (4 : ℝ) * m ^ 2 ≤ ∑ i, ((x i : ℝ) - y i) ^ 2) (k : ℕ) :
    4 * √2 * ((k : ℝ) ^ 3 * S.card) ≤ (((n : ℝ) + 2) * k + 4) ^ 3 := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set P : Finset ((Fin 3 → Fin k) × (Fin 3 → ℕ)) := Finset.univ ×ˢ S with hP
  have hmem : ∀ p ∈ P, p.2 ∈ S := fun p hp => (Finset.mem_product.1 hp).2
  have hinj : Set.InjOn (cellPt m (n + 2)) (P : Set ((Fin 3 → Fin k) × (Fin 3 → ℕ))) := by
    intro p hp q hq e
    by_contra hne
    have := cellPt_sep hm hb hs (hmem p hp) (hmem q hq) hne
    rw [e, dist_self] at this; norm_num at this
  have hcard : (P.image (cellPt m (n + 2))).card = k ^ 3 * S.card := by
    rw [Finset.card_image_of_injOn hinj, hP, Finset.card_product]; simp
  have hsep : Separated ((P.image (cellPt m (n + 2)) : Finset V3) : Set V3) := by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    exact cellPt_sep hm hb hs (hmem p hp) (hmem q hq) fun e => hxy (by rw [e])
  have := card_le_of_cube h hsep (L := ((n : ℝ) + 2) * k) (by positivity) (by
    intro v hv i
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
    have h2 : (p.2 i : ℝ) / m ≤ n := by
      rw [div_le_iff₀ hm0, mul_comm]; exact_mod_cast hb _ (hmem p hp) i
    have h1 : ((p.1 i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast (p.1 i).2
    have h3 : (0 : ℝ) ≤ (p.2 i : ℝ) / m := by positivity
    have h4 : (0 : ℝ) ≤ n + 2 := by positivity
    rw [cellPt_apply]; push_cast
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left h1 h4]⟩)
  rw [hcard] at this
  exact_mod_cast this

/-- `#S ≤ (n+2)³/(4√2)` -/
theorem box_count (h : FiniteUnion) {m n : ℕ} (hm : 1 ≤ m) {S : Finset (Fin 3 → ℕ)}
    (hb : ∀ x ∈ S, ∀ i, x i ≤ m * n)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (4 : ℝ) * m ^ 2 ≤ ∑ i, ((x i : ℝ) - y i) ^ 2) :
    4 * √2 * S.card ≤ ((n : ℝ) + 2) ^ 3 := by
  have hl : Tendsto (fun k : ℕ => (((n : ℝ) + 2) + 4 / (k : ℝ)) ^ 3) atTop (𝓝 ((((n : ℝ) + 2) + 0) ^ 3)) :=
    (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 4)).pow 3
  rw [add_zero] at hl
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := cells_count h hm hb hs k
  have h2 : (((n : ℝ) + 2) + 4 / (k : ℝ)) ^ 3 = (((n : ℝ) + 2) * k + 4) ^ 3 / (k : ℝ) ^ 3 := by
    rw [← div_pow]; congr 1; field_simp
  rw [h2, le_div_iff₀ (by positivity)]
  linarith

/-- The same without roots. -/
theorem box_count_sq (h : FiniteUnion) {m n : ℕ} (hm : 1 ≤ m) {S : Finset (Fin 3 → ℕ)}
    (hb : ∀ x ∈ S, ∀ i, x i ≤ m * n)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (4 : ℝ) * m ^ 2 ≤ ∑ i, ((x i : ℝ) - y i) ^ 2) :
    32 * S.card ^ 2 ≤ (n + 2) ^ 6 := by
  have h1 := box_count h hm hb hs
  have h2 : (4 * √2 * S.card) ^ 2 ≤ (((n : ℝ) + 2) ^ 3) ^ 2 := by gcongr
  have h3 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : (32 * (S.card : ℝ) ^ 2) ≤ ((n : ℝ) + 2) ^ 6 := by nlinarith [h2, h3]
  exact_mod_cast h4

end KeplerHand
