module

public import KeplerHand.VolCells.ArcGeoA

/-! Chapter 23, Section 1, "One turn around a bond": the geometry of the circle of points at distance `√2`
from both ends `A`, `C` of a bond (`arcGeo : ArcGeo`).

The third sites `B` for which `A B C` has circumradius `< √2` cover open arcs of this circle, of half-width
`ψ B < π/2` (the angle of the type 3 cell at the bond). It is proved that no arc contains another, that the
centre of a third arc is never between the centres of two overlapping ones, that two arcs overlap exactly when
`A B C D` is a type 4 cell (whose angle at `A C` is then the distance of the centres), and that the apexes of
the type 3 cells over `A B C` are the ends of the arc of `B` covered by no arc. No general position is needed.
-/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Vol
noncomputable section

/-- The key lemma for a triangle `A B C`; `(t u₁, t v₁)` is its circumcentre. -/
theorem ag_tri_empty {h x₁ u₁ v₁ x₂ u₂ v₂ t : ℝ} (hh : 1 ≤ h) (hR : h ^ 2 + t ^ 2 * (u₁ ^ 2 + v₁ ^ 2) < 2)
    (hk : 2 * (t * (u₁ ^ 2 + v₁ ^ 2)) = x₁ ^ 2 + u₁ ^ 2 + v₁ ^ 2 - h ^ 2)
    (a1 : 4 ≤ (x₁ + h) ^ 2 + u₁ ^ 2 + v₁ ^ 2) (c1 : 4 ≤ (x₁ - h) ^ 2 + u₁ ^ 2 + v₁ ^ 2)
    (a2 : 4 ≤ (x₂ + h) ^ 2 + u₂ ^ 2 + v₂ ^ 2) (c2 : 4 ≤ (x₂ - h) ^ 2 + u₂ ^ 2 + v₂ ^ 2)
    (b2 : 4 ≤ (x₂ - x₁) ^ 2 + (u₂ - u₁) ^ 2 + (v₂ - v₁) ^ 2) :
    2 * (t * (u₁ * u₂ + v₁ * v₂)) < x₂ ^ 2 + u₂ ^ 2 + v₂ ^ 2 - h ^ 2 := by
  have h0 : h ≠ 0 := by linarith
  have h4 : 4 ≤ 4 * h ^ 2 := by nlinarith
  have := ag_sphere_empty (ι := Fin 3)
    ![(1 - t) / 2 + t * x₁ / (2 * h), (1 - t) / 2 - t * x₁ / (2 * h), t]
    ![-h, h, x₁] ![0, 0, u₁] ![0, 0, v₁] 0 (t * u₁) (t * v₁) x₂ u₂ v₂
    (h ^ 2 + t ^ 2 * (u₁ ^ 2 + v₁ ^ 2)) hR
    (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three]; field_simp; ring)
    (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three])
    (by
      intro i; fin_cases i <;> simp <;> linarith)
    (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith)
    (by intro i; fin_cases i <;> simp <;> linarith)
  linarith

/-- The key lemma for a tetrahedron `A B C D` with circumcentre `α W_B + β W_D`. -/
theorem ag_tet_empty {h x₁ u₁ v₁ x₂ u₂ v₂ x₃ u₃ v₃ α β q₁ q₂ : ℝ} (hh : 1 ≤ h)
    (e1 : q₁ = α * u₁ + β * u₂) (e2 : q₂ = α * v₁ + β * v₂)
    (hR : h ^ 2 + (q₁ ^ 2 + q₂ ^ 2) < 2)
    (k1 : 2 * (q₁ * u₁ + q₂ * v₁) = x₁ ^ 2 + u₁ ^ 2 + v₁ ^ 2 - h ^ 2)
    (k2 : 2 * (q₁ * u₂ + q₂ * v₂) = x₂ ^ 2 + u₂ ^ 2 + v₂ ^ 2 - h ^ 2)
    (a1 : 4 ≤ (x₁ + h) ^ 2 + u₁ ^ 2 + v₁ ^ 2) (c1 : 4 ≤ (x₁ - h) ^ 2 + u₁ ^ 2 + v₁ ^ 2)
    (a2 : 4 ≤ (x₂ + h) ^ 2 + u₂ ^ 2 + v₂ ^ 2) (c2 : 4 ≤ (x₂ - h) ^ 2 + u₂ ^ 2 + v₂ ^ 2)
    (b2 : 4 ≤ (x₂ - x₁) ^ 2 + (u₂ - u₁) ^ 2 + (v₂ - v₁) ^ 2)
    (a3 : 4 ≤ (x₃ + h) ^ 2 + u₃ ^ 2 + v₃ ^ 2) (c3 : 4 ≤ (x₃ - h) ^ 2 + u₃ ^ 2 + v₃ ^ 2)
    (b3 : 4 ≤ (x₃ - x₁) ^ 2 + (u₃ - u₁) ^ 2 + (v₃ - v₁) ^ 2)
    (d3 : 4 ≤ (x₃ - x₂) ^ 2 + (u₃ - u₂) ^ 2 + (v₃ - v₂) ^ 2) :
    2 * (q₁ * u₃ + q₂ * v₃) < x₃ ^ 2 + u₃ ^ 2 + v₃ ^ 2 - h ^ 2 := by
  have h0 : h ≠ 0 := by linarith
  have h4 : 4 ≤ 4 * h ^ 2 := by nlinarith
  have := ag_sphere_empty (ι := Fin 4)
    ![(1 - α - β) / 2 + (α * x₁ + β * x₂) / (2 * h), (1 - α - β) / 2 - (α * x₁ + β * x₂) / (2 * h), α, β]
    ![-h, h, x₁, x₂] ![0, 0, u₁, u₂] ![0, 0, v₁, v₂] 0 q₁ q₂ x₃ u₃ v₃
    (h ^ 2 + (q₁ ^ 2 + q₂ ^ 2)) hR
    (by simp [Fin.sum_univ_four]; ring) (by simp [Fin.sum_univ_four]; field_simp; ring)
    (by simp [Fin.sum_univ_four, e1]) (by simp [Fin.sum_univ_four, e2])
    (by
      intro i; fin_cases i <;> simp <;> linarith)
    (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith)
    (by intro i; fin_cases i <;> simp <;> linarith)
  linarith

theorem ag_axial_coord {x h p q X r2 : ℝ} (hx : x = 2 * h) (hh : 0 < h) (hp : p ^ 2 = (X + h) ^ 2 + r2)
    (hq : q ^ 2 = (X - h) ^ 2 + r2) : axial x p q = X + h := by
  unfold axial
  rw [hx, hp, hq]; field_simp; ring

theorem ag_affInd_coord (f : V3 ≃ᵃⁱ[ℝ] V3) {A B C D : V3} {h : ℝ} (hh : 0 < h)
    (hA : f A 0 = -h ∧ f A 1 = 0 ∧ f A 2 = 0) (hC : f C 0 = h ∧ f C 1 = 0 ∧ f C 2 = 0)
    (hdet : f B 1 * f D 2 - f D 1 * f B 2 ≠ 0) : AffineIndependent ℝ ![A, B, C, D] := by
  classical
  rw [← f.toAffineEquiv.affineIndependent_iff, affineIndependent_iff]
  intro s w h0 h1
  have e0 : ∑ i, (if i ∈ s then w i else 0) = 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, h0]
  have e1 : ∀ j : Fin 3, ∑ i, (if i ∈ s then w i else 0) * f (![A, B, C, D] i) j = 0 := by
    intro j
    have := congrArg (fun z : V3 => z j) h1
    simp only [Function.comp, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at this
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact this
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℝ, c = fun i => if i ∈ s then w i else 0 := ⟨_, rfl⟩
  replace e0 : ∑ i, c i = 0 := by rw [hc]; exact e0
  replace e1 : ∀ j : Fin 3, ∑ i, c i * f (![A, B, C, D] i) j = 0 := by rw [hc]; exact e1
  have t0 := e1 0
  have t1 := e1 1
  have t2 := e1 2
  simp only [Fin.sum_univ_four, Matrix.cons_val, hA, hC] at e0 t0 t1 t2
  have hB : c 1 = 0 := by
    have : c 1 * (f B 1 * f D 2 - f D 1 * f B 2) = 0 := by
      linear_combination f D 2 * t1 - f D 1 * t2
    exact (mul_eq_zero.1 this).resolve_right hdet
  have hD : c 3 = 0 := by
    have : c 3 * (f B 1 * f D 2 - f D 1 * f B 2) = 0 := by
      linear_combination f B 1 * t2 - f B 2 * t1
    exact (mul_eq_zero.1 this).resolve_right hdet
  rw [hB, hD] at e0 t0
  have h5 : c 0 = 0 := by
    have : c 0 * h = 0 := by linear_combination (h / 2) * e0 - t0 / 2
    exact (mul_eq_zero.1 this).resolve_right hh.ne'
  have h6 : c 2 = 0 := by linarith
  intro i hi
  have : c i = 0 := by fin_cases i <;> assumption
  simpa [hc, hi] using this

set_option maxHeartbeats 2000000 in
theorem arcGeo : ArcGeo := by
  intro S hS A hA C hC hAC hlt
  obtain ⟨f, fA, fC⟩ := ag_exists_frame A C hAC
  have h2 : 2 ≤ dist A C := hS hA hC hAC
  set h : ℝ := dist A C / 2 with hh
  have hAC2 : dist A C = 2 * h := by rw [hh]; ring
  have h1 : 1 ≤ h := by rw [hh]; linarith
  have hh0 : 0 < h := by linarith
  have hhs : h ^ 2 < 2 := by
    have : h < √2 := by rw [hh]; linarith
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  set ρ : ℝ := √(2 - h ^ 2) with hρ
  have ρ2 : ρ ^ 2 = 2 - h ^ 2 := Real.sq_sqrt (by linarith)
  have ρ0 : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  set X : V3 → ℝ := fun w => f w 0 with hX
  set U : V3 → ℝ := fun w => f w 1 with hU
  set V : V3 → ℝ := fun w => f w 2 with hV
  set k : V3 → ℝ := fun w => (X w ^ 2 + U w ^ 2 + V w ^ 2 - h ^ 2) / 2 with hk
  set z : V3 → ℂ := fun w => ⟨U w, V w⟩ with hz
  set r : V3 → ℝ := fun w => ‖z w‖ with hr
  set ar : V3 → ℝ := fun w => (z w).arg with har
  set ψ : V3 → ℝ := fun w => at3 pyrDih A w C with hψ
  have k2 : ∀ w, 2 * k w = X w ^ 2 + U w ^ 2 + V w ^ 2 - h ^ 2 := fun w => by simp only [hk]; ring
  have Ue : ∀ w, U w = r w * Real.cos (ar w) := fun w => (Complex.norm_mul_cos_arg (z w)).symm
  have Ve : ∀ w, V w = r w * Real.sin (ar w) := fun w => (Complex.norm_mul_sin_arg (z w)).symm
  have r0 : ∀ w, 0 ≤ r w := fun w => norm_nonneg _
  have r2 : ∀ w, r w ^ 2 = U w ^ 2 + V w ^ 2 := fun w => by
    rw [Ue, Ve]; linear_combination -(r w ^ 2) * Real.sin_sq_add_cos_sq (ar w)
  have WW : ∀ w w', U w * U w' + V w * V w' = r w * r w' * Real.cos (ar w - ar w') := fun w w' => by
    rw [Ue w, Ue w', Ve w, Ve w', Real.cos_sub]; ring
  have dd : ∀ w w', dist w w' ^ 2 = (X w - X w') ^ 2 + (U w - U w') ^ 2 + (V w - V w') ^ 2 :=
    fun w w' => ag_dist_sq_coord f w w'
  have dA : ∀ w, dist A w ^ 2 = (X w + h) ^ 2 + r w ^ 2 := fun w => by
    rw [dd, r2]; simp only [hX, hU, hV, fA]; ring
  have dC : ∀ w, dist w C ^ 2 = (X w - h) ^ 2 + r w ^ 2 := fun w => by
    rw [dd, r2]; simp only [hX, hU, hV, fC]; ring
  have dC' : ∀ w, dist C w ^ 2 = (X w - h) ^ 2 + r w ^ 2 := fun w => by rw [dist_comm]; exact dC w
  have four : ∀ {x y : V3}, 2 ≤ dist x y → 4 ≤ dist x y ^ 2 := fun h => by nlinarith
  -- `rad2`, `perp`
  have ax : ∀ w, axial (dist A C) (dist A w) (dist w C) = X w + h := fun w =>
    ag_axial_coord hAC2 hh0 (dA w) (dC w)
  have rad : ∀ w, rad2 (dist A C) (dist A w) (dist w C) = r w ^ 2 := fun w => by
    unfold rad2; rw [ax, dA]; ring
  have ax0 : axial (dist A C) √2 √2 = h := by
    unfold axial; rw [hAC2]; field_simp; ring
  have rad0 : rad2 (dist A C) √2 √2 = ρ ^ 2 := by
    unfold rad2; rw [ax0, ρ2, Real.sq_sqrt (by norm_num)]
  have pe : ∀ w w', perp (dist A C) (dist A w) (dist w C) (dist A w') (dist C w') (dist w w') =
      r w * r w' * Real.cos (ar w - ar w') := fun w w' => by
    unfold perp
    rw [dist_comm C w', ax, ax, dA, dA, dd, ← WW, r2, r2]; ring
  have pe0 : ∀ w, perp (dist A C) (dist A w) (dist w C) √2 √2 √2 = k w := fun w => by
    unfold perp; rw [ax, ax0, dA, r2]; simp only [hk]; ring
  -- positivity of `k`
  have kpos : ∀ w, 2 ≤ dist A w → 2 ≤ dist w C → ρ ^ 2 ≤ k w := fun w a c => by
    have a' := four a; have c' := four c
    rw [dA, r2] at a'; rw [dC, r2] at c'
    have := k2 w
    nlinarith
  -- the triangles of circumradius below `√2`
  have tri : ∀ w, 2 ≤ dist A w → 2 ≤ dist w C → (TriCell A w C ↔ k w < ρ * r w) := fun w a c => by
    have kp : 0 < k w := lt_of_lt_of_le (by positivity) (kpos w a c)
    have e : dist A w ^ 2 * dist w C ^ 2 = 4 * k w ^ 2 + 4 * h ^ 2 * r w ^ 2 := by
      rw [dA, dC, r2]; simp only [hk]; ring
    unfold TriCell TriOK Corner
    rw [rad, e]
    constructor
    · rintro ⟨-, -, -, h3, h4⟩
      refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg ρ0.le (r0 w)) ?_
      rw [mul_pow, ρ2]; linarith
    · intro h3
      have h4 : k w ^ 2 < (ρ * r w) ^ 2 := pow_lt_pow_left₀ h3 kp.le two_ne_zero
      rw [mul_pow, ρ2] at h4
      have h5 : 0 < r w := by
        rcases (r0 w).eq_or_lt with h6 | h6
        · rw [← h6] at h3; linarith
        · exact h6
      exact ⟨h2, a, c, by positivity, by linarith⟩
  have triD : ∀ w, TriCell A w C → 2 ≤ dist A w ∧ 2 ≤ dist w C ∧ 0 < r w ∧ k w < ρ * r w := by
    intro w t
    have t' := t
    obtain ⟨-, a, c, h3, -⟩ := t'
    rw [rad] at h3
    exact ⟨a, c, lt_of_le_of_ne (r0 w) fun h => by rw [← h] at h3; simp at h3, (tri w a c).1 t⟩
  have ψe : ∀ w, TriCell A w C → 0 < ψ w ∧ ψ w < Real.pi / 2 ∧ k w = ρ * r w * Real.cos (ψ w) := by
    intro w t
    obtain ⟨a, c, h3, h4⟩ := triD w t
    have kp : 0 < k w := lt_of_lt_of_le (by positivity) (kpos w a c)
    have e : ψ w = Real.arccos (k w / (ρ * r w)) := by
      simp only [hψ, at3, pyrDih, dih]
      rw [pe0, rad, rad0, ← mul_pow, Real.sqrt_sq (mul_nonneg (r0 w) ρ0.le), mul_comm (r w)]
    have hm : 0 < ρ * r w := mul_pos ρ0 h3
    have h5 : k w / (ρ * r w) < 1 := (div_lt_one hm).2 h4
    have h6 : 0 < k w / (ρ * r w) := div_pos kp hm
    refine ⟨by rw [e]; exact Real.arccos_pos.2 h5, by rw [e]; exact Real.arccos_lt_pi_div_two.2 h6, ?_⟩
    rw [e, Real.cos_arccos (by linarith) h5.le]; field_simp
  have mem : ∀ {w}, w ∈ link S A C ↔ w ∈ S ∧ TriCell A w C := by
    intro w; simp [link]
  have neAC : ∀ w, TriCell A w C → w ≠ A ∧ w ≠ C := by
    intro w t
    obtain ⟨a, c, -, -⟩ := triD w t
    constructor <;> rintro rfl
    · rw [dist_self] at a; linarith
    · rw [dist_self] at c; linarith
  have sA : ∀ w ∈ S, w ≠ A → 2 ≤ dist A w := fun w hw n => hS hA hw n.symm
  have sC : ∀ w ∈ S, w ≠ C → 2 ≤ dist w C := fun w hw n => hS hw hC n
  -- key lemma for triangles
  have N : ∀ B ∈ link S A C, ∀ D ∈ link S A C, B ≠ D →
      Real.cos (ψ B) * Real.cos (ar B - ar D) < Real.cos (ψ D) := by
    intro B hB D hD hne
    obtain ⟨sB, tB⟩ := mem.1 hB
    obtain ⟨sD, tD⟩ := mem.1 hD
    obtain ⟨aB, cB, rB, lB⟩ := triD B tB
    obtain ⟨aD, cD, rD, lD⟩ := triD D tD
    obtain ⟨-, -, eB⟩ := ψe B tB
    obtain ⟨p0, p1, eD⟩ := ψe D tD
    have kB : 0 < k B := lt_of_lt_of_le (by positivity) (kpos B aB cB)
    have aB' := four aB; have cB' := four cB; have aD' := four aD; have cD' := four cD
    have bd := four (hS sD sB hne.symm)
    rw [dA, r2, ← add_assoc] at aB' aD'
    rw [dC, r2, ← add_assoc] at cB' cD'
    rw [dd] at bd
    have tr : (k B / r B ^ 2) * r B ^ 2 = k B := by field_simp
    have := ag_tri_empty (t := k B / r B ^ 2) h1
      (by
        rw [← r2]
        have h3 : k B ^ 2 < (ρ * r B) ^ 2 := pow_lt_pow_left₀ lB kB.le two_ne_zero
        have h4 : (k B / r B ^ 2) ^ 2 * r B ^ 2 = k B ^ 2 / r B ^ 2 := by field_simp
        have h5 : k B ^ 2 / r B ^ 2 < ρ ^ 2 := by
          rw [div_lt_iff₀ (by positivity)]; rwa [mul_pow] at h3
        rw [h4]; linarith)
      (by rw [← r2, tr]; exact k2 B) aB' cB' aD' cD' bd
    rw [WW, ← k2] at this
    have h3 : k B / r B ^ 2 * (r B * r D * Real.cos (ar B - ar D)) =
        (ρ * r D) * (Real.cos (ψ B) * Real.cos (ar B - ar D)) := by rw [eB]; field_simp
    rw [h3, eD] at this
    exact lt_of_mul_lt_mul_left (by linarith) (mul_pos ρ0 rD).le
  have N' : ∀ B ∈ link S A C, ∀ D ∈ link S A C, B ≠ D →
      Real.cos (ψ D) * Real.cos (ar B - ar D) < Real.cos (ψ B) := by
    intro B hB D hD hne
    have := N D hD B hB hne.symm
    rwa [← Real.cos_neg (ar D - ar B), neg_sub] at this
  have nest : ∀ B ∈ link S A C, ∀ D ∈ link S A C, B ≠ D → |ψ B - ψ D| < adist (ar B) (ar D) := by
    intro B hB D hD hne
    obtain ⟨p0, p1, -⟩ := ψe B (mem.1 hB).2
    obtain ⟨q0, q1, -⟩ := ψe D (mem.1 hD).2
    exact ag_nest_of_cos p0 p1 q0 q1 (N B hB D hD hne) (N' B hB D hD hne)
  -- the circumcentre of an overlapping pair
  have cen : ∀ B ∈ link S A C, ∀ D ∈ link S A C, B ≠ D → adist (ar B) (ar D) < ψ B + ψ D →
      Real.sin (ar B - ar D) ≠ 0 ∧ ∃ α β q₁ q₂ : ℝ, q₁ = α * U B + β * U D ∧ q₂ = α * V B + β * V D ∧
        h ^ 2 + (q₁ ^ 2 + q₂ ^ 2) < 2 ∧ q₁ * U B + q₂ * V B = k B ∧ q₁ * U D + q₂ * V D = k D := by
    intro B hB D hD hne hlt
    obtain ⟨-, -, rB, -⟩ := triD B (mem.1 hB).2
    obtain ⟨-, -, rD, -⟩ := triD D (mem.1 hD).2
    obtain ⟨p0, p1, eB⟩ := ψe B (mem.1 hB).2
    obtain ⟨q0, q1, eD⟩ := ψe D (mem.1 hD).2
    obtain ⟨hs, α, β, e1, e2, e3⟩ := ag_cramer_lt p0 p1 q0 q1 (nest B hB D hD hne) hlt
    have BB : U B * U B + V B * V B = r B ^ 2 := by rw [r2]; ring
    have DD : U D * U D + V D * V D = r D ^ 2 := by rw [r2]; ring
    have BD := WW B D
    refine ⟨hs, ρ * α / r B, ρ * β / r D, _, _, rfl, rfl, ?_, ?_, ?_⟩
    · have : (ρ * α / r B * U B + ρ * β / r D * U D) ^ 2 + (ρ * α / r B * V B + ρ * β / r D * V D) ^ 2
          = ρ ^ 2 * (α ^ 2 + β ^ 2 + 2 * α * β * Real.cos (ar B - ar D)) := by
        have : (ρ * α / r B * U B + ρ * β / r D * U D) ^ 2 + (ρ * α / r B * V B + ρ * β / r D * V D) ^ 2
          = (ρ * α / r B) ^ 2 * (U B * U B + V B * V B) + (ρ * β / r D) ^ 2 * (U D * U D + V D * V D)
            + 2 * (ρ * α / r B) * (ρ * β / r D) * (U B * U D + V B * V D) := by ring
        rw [this, BB, DD, BD]; field_simp
      rw [this]
      have := mul_lt_mul_of_pos_left e3 (pow_pos ρ0 2)
      linarith
    · have : (ρ * α / r B * U B + ρ * β / r D * U D) * U B + (ρ * α / r B * V B + ρ * β / r D * V D) * V B
          = (ρ * α / r B) * (U B * U B + V B * V B) + (ρ * β / r D) * (U B * U D + V B * V D) := by ring
      rw [this, BB, BD, eB, ← e1]; field_simp
    · have : (ρ * α / r B * U B + ρ * β / r D * U D) * U D + (ρ * α / r B * V B + ρ * β / r D * V D) * V D
          = (ρ * α / r B) * (U B * U D + V B * V D) + (ρ * β / r D) * (U D * U D + V D * V D) := by ring
      rw [this, DD, BD, eD, ← e2]; field_simp
  have sys : ArcSys (link S A C) ar ψ := by
    refine ⟨fun B hB => (ψe B (mem.1 hB).2).1, fun B hB => (ψe B (mem.1 hB).2).2.1, nest, ?_⟩
    intro B hB D hD hne hlt E hE hEB hED
    obtain ⟨sB, tB⟩ := mem.1 hB
    obtain ⟨sD, tD⟩ := mem.1 hD
    obtain ⟨sE, tE⟩ := mem.1 hE
    obtain ⟨aB, cB, rB, -⟩ := triD B tB
    obtain ⟨aD, cD, rD, -⟩ := triD D tD
    obtain ⟨aE, cE, rE, -⟩ := triD E tE
    obtain ⟨-, -, eB⟩ := ψe B tB
    obtain ⟨-, -, eD⟩ := ψe D tD
    obtain ⟨-, -, eE⟩ := ψe E tE
    obtain ⟨hs, α, β, q₁, q₂, w1, w2, w3, w4, w5⟩ := cen B hB D hD hne hlt
    have aB' := four aB; have cB' := four cB; have aD' := four aD; have cD' := four cD
    have aE' := four aE; have cE' := four cE
    have bd := four (hS sD sB hne.symm)
    have eb := four (hS sE sB hEB)
    have ed := four (hS sE sD hED)
    rw [dA, r2, ← add_assoc] at aB' aD' aE'
    rw [dC, r2, ← add_assoc] at cB' cD' cE'
    rw [dd] at bd eb ed
    have key := ag_tet_empty h1 w1 w2 w3 (by rw [w4]; exact k2 B) (by rw [w5]; exact k2 D)
      aB' cB' aD' cD' bd aE' cE' eb ed
    rw [← k2] at key
    have key' : q₁ * U E + q₂ * V E < k E := by linarith
    have cv : ∀ w, 0 < r w → q₁ / ρ * Real.cos (ar w) + q₂ / ρ * Real.sin (ar w) =
        (q₁ * U w + q₂ * V w) / (ρ * r w) := fun w hw => by
      rw [Ue w, Ve w]; field_simp
    refine ag_btw_of_cos (r := ar E) (cr := Real.cos (ψ E)) (cs := Real.cos (ψ B)) (ct := Real.cos (ψ D))
      (q₁ := q₁ / ρ) (q₂ := q₂ / ρ) hs ?_ ?_ ?_ (N' B hB E hE hEB.symm) (N E hE D hD hED)
    · rw [cv B rB, w4, eB]; field_simp
    · rw [cv D rD, w5, eD]; field_simp
    · rw [cv E rE, div_lt_iff₀ (mul_pos ρ0 rE)]; linarith
  -- facts read off a cell
  have cellq : ∀ B D, IsCell4 A B C D → ∃ q₁ q₂ : ℝ, q₁ ^ 2 + q₂ ^ 2 < ρ ^ 2 ∧
      q₁ * U B + q₂ * V B = k B ∧ q₁ * U D + q₂ * V D = k D := by
    rintro B D ⟨-, -, o, c, hc, oA, oB, oC, oD⟩
    have c0 : 0 ≤ c := oA ▸ dist_nonneg
    have c2 : c ^ 2 < 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have o1 := dA o
    have o2 := dC' o
    have o3 := dd B o
    have o4 := dd D o
    rw [oA] at o1; rw [oC] at o2; rw [oB] at o3; rw [oD] at o4
    have hX0 : X o = 0 := by
      have : X o * h = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hh0.ne'
    rw [r2, hX0] at o1
    rw [hX0] at o3 o4
    have := k2 B
    have := k2 D
    exact ⟨U o, V o, by rw [ρ2]; nlinarith, by nlinarith, by nlinarith⟩
  have qtri : ∀ w q₁ q₂, 2 ≤ dist A w → 2 ≤ dist w C → q₁ ^ 2 + q₂ ^ 2 < ρ ^ 2 →
      q₁ * U w + q₂ * V w = k w → TriCell A w C := by
    intro w q₁ q₂ a c hq hw
    have kp : 0 < k w := lt_of_lt_of_le (by positivity) (kpos w a c)
    have h5 : 0 < r w ^ 2 := by
      rcases (sq_nonneg (r w)).eq_or_lt with h6 | h6
      · rw [r2] at h6
        have u0 : U w = 0 := by nlinarith [sq_nonneg (U w), sq_nonneg (V w)]
        have v0 : V w = 0 := by nlinarith [sq_nonneg (U w), sq_nonneg (V w)]
        rw [u0, v0] at hw; linarith
      · exact h6
    refine (tri w a c).2 (lt_of_pow_lt_pow_left₀ 2 (mul_nonneg ρ0.le (r0 w)) ?_)
    have h7 := mul_lt_mul_of_pos_right hq h5
    rw [mul_pow]
    refine lt_of_le_of_lt ?_ h7
    rw [← hw, r2]; nlinarith [sq_nonneg (q₁ * V w - q₂ * U w)]
  have celltri : ∀ B D, IsCell4 A B C D → TriCell A B C ∧ TriCell A D C := by
    intro B D hcell
    obtain ⟨q₁, q₂, a1, a2, a3⟩ := cellq B D hcell
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hcell.sep
    exact ⟨qtri B q₁ q₂ s1 s4 a1 a2, qtri D q₁ q₂ s3 (by rwa [dist_comm]) a1 a3⟩
  have cos_e : ∀ B D, TriCell A B C → TriCell A D C → Real.cos (ar B - ar D) =
      perp (dist A C) (dist A B) (dist B C) (dist A D) (dist C D) (dist B D) /
        Real.sqrt (rad2 (dist A C) (dist A B) (dist B C) * rad2 (dist A C) (dist A D) (dist C D)) := by
    intro B D tB tD
    obtain ⟨-, -, rB, -⟩ := triD B tB
    obtain ⟨-, -, rD, -⟩ := triD D tD
    rw [pe, dist_comm C D, rad, rad, ← mul_pow, Real.sqrt_sq (mul_pos rB rD).le]
    field_simp
  -- points of the circle
  have circ : ∀ y, (dist y A = √2 ∧ dist y C = √2) ↔ (X y = 0 ∧ U y ^ 2 + V y ^ 2 = ρ ^ 2) := by
    intro y
    have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have a := dA y
    have c := dC y
    rw [dist_comm A y, r2] at a
    rw [r2] at c
    constructor
    · rintro ⟨h3, h4⟩
      rw [h3, s2] at a; rw [h4, s2] at c
      have hX0 : X y = 0 := by
        have : X y * h = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hh0.ne'
      rw [hX0] at a
      exact ⟨hX0, by rw [ρ2]; linarith⟩
    · rintro ⟨h3, h4⟩
      rw [h3] at a c
      constructor <;> refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).1 ?_ <;> rw [s2] <;> linarith
  set Y : ℝ → V3 := fun η => f.symm !₂[0, ρ * Real.cos η, ρ * Real.sin η] with hY
  have YX : ∀ η, X (Y η) = 0 := fun η => by simp [hX, hY]
  have YU : ∀ η, U (Y η) = ρ * Real.cos η := fun η => by simp [hU, hY]
  have YV : ∀ η, V (Y η) = ρ * Real.sin η := fun η => by simp [hV, hY]
  have Yc : ∀ η, dist (Y η) A = √2 ∧ dist (Y η) C = √2 := fun η => (circ _).2
    ⟨YX η, by rw [YU, YV]; linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq η⟩
  have Yd : ∀ η w, dist (Y η) w ^ 2 = 2 + 2 * (k w - ρ * r w * Real.cos (η - ar w)) := fun η w => by
    rw [dd, YX, YU, YV, k2 w |> fun e => (by linarith : 2 * (k w - ρ * r w * Real.cos (η - ar w)) =
      X w ^ 2 + U w ^ 2 + V w ^ 2 - h ^ 2 - 2 * (ρ * r w * Real.cos (η - ar w)))]
    have : ρ * r w * Real.cos (η - ar w) = ρ * Real.cos η * U w + ρ * Real.sin η * V w := by
      rw [Ue w, Ve w, Real.cos_sub]; ring
    rw [this]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq η + ρ2
  have sqle : ∀ d : ℝ, 0 ≤ d → (√2 ≤ d ↔ 2 ≤ d ^ 2) := fun d hd => by
    rw [Real.sqrt_le_left hd]
  have cover : ∀ η, (∀ w ∈ S, √2 ≤ dist (Y η) w) ↔
      ∀ E ∈ link S A C, ψ E ≤ adist η (ar E) := by
    intro η
    have L : ∀ E, TriCell A E C → (√2 ≤ dist (Y η) E ↔ ψ E ≤ adist η (ar E)) := by
      intro E tE
      obtain ⟨-, -, rE, -⟩ := triD E tE
      obtain ⟨p0, p1, eE⟩ := ψe E tE
      rw [sqle _ dist_nonneg, Yd, eE, ag_le_adist_iff p0.le (by linarith [Real.pi_pos]), ← mul_sub]
      have := mul_pos ρ0 rE
      constructor
      · intro h3
        have : 0 ≤ Real.cos (ψ E) - Real.cos (η - ar E) := by
          by_contra h4
          push Not at h4
          have := mul_neg_of_pos_of_neg this h4
          linarith
        linarith
      · intro h3
        have := mul_nonneg this.le (sub_nonneg.2 h3)
        linarith
    constructor
    · intro H E hE
      exact (L E (mem.1 hE).2).1 (H E (mem.1 hE).1)
    · intro H w hw
      by_cases wA : w = A
      · rw [wA, (Yc η).1]
      by_cases wC : w = C
      · rw [wC, (Yc η).2]
      by_cases tw : TriCell A w C
      · exact (L w tw).2 (H w (mem.2 ⟨hw, tw⟩))
      · rw [tri w (sA w hw wA) (sC w hw wC), not_lt] at tw
        rw [sqle _ dist_nonneg, Yd]
        have h3 : ρ * r w * Real.cos (η - ar w) ≤ ρ * r w * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) (mul_nonneg ρ0.le (r0 w))
        linarith
  have apex : ∀ B ∈ link S A C, (apexSet S A B C).ncard = endCnt (link S A C) ar ψ B := by
    intro B hB
    obtain ⟨sB, tB⟩ := mem.1 hB
    obtain ⟨-, -, rB, -⟩ := triD B tB
    obtain ⟨p0, p1, eB⟩ := ψe B tB
    have on : ∀ η, Real.cos (η - ar B) = Real.cos (ψ B) → dist (Y η) B = √2 := by
      intro η h3
      refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).1 ?_
      rw [Yd, h3, ← eB, Real.sq_sqrt (by norm_num)]; ring
    have onp : dist (Y (ar B + ψ B)) B = √2 := on _ (by congr 1; ring)
    have onm : dist (Y (ar B - ψ B)) B = √2 := on _ (by rw [← Real.cos_neg]; congr 1; ring)
    have ne : Y (ar B + ψ B) ≠ Y (ar B - ψ B) := by
      intro h3
      have e1 := congrArg U h3
      have e2 := congrArg V h3
      rw [YU, YU] at e1
      rw [YV, YV] at e2
      have e1' := mul_left_cancel₀ ρ0.ne' e1
      have e2' := mul_left_cancel₀ ρ0.ne' e2
      rw [Real.cos_add, Real.cos_sub] at e1'
      rw [Real.sin_add, Real.sin_sub] at e2'
      have s0 : 0 < Real.sin (ψ B) := Real.sin_pos_of_pos_of_lt_pi p0 (by linarith)
      have c1 : Real.sin (ar B) = 0 := by
        have : Real.sin (ar B) * Real.sin (ψ B) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right s0.ne'
      have c2 : Real.cos (ar B) = 0 := by
        have : Real.cos (ar B) * Real.sin (ψ B) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right s0.ne'
      have := Real.sin_sq_add_cos_sq (ar B)
      rw [c1, c2] at this; norm_num at this
    have all : ∀ y ∈ apexSet S A B C, y = Y (ar B + ψ B) ∨ y = Y (ar B - ψ B) := by
      rintro y ⟨yA, yB, yC, -⟩
      obtain ⟨y0, y1⟩ := (circ y).1 ⟨yA, yC⟩
      have ry : r y = ρ := (sq_eq_sq₀ (r0 y) ρ0.le).1 (by rw [r2, y1])
      have yY : ∀ η, Real.cos (ar y) = Real.cos η → Real.sin (ar y) = Real.sin η → y = Y η := by
        intro η c s
        apply f.injective
        ext i
        fin_cases i
        · exact y0.trans (YX η).symm
        · exact (by rw [Ue, ry, c, YU] : U y = U (Y η))
        · exact (by rw [Ve, ry, s, YV] : V y = V (Y η))
      have hc : Real.cos (ar y - ar B) = Real.cos (ψ B) := by
        have h3 := Yd (ar y) B
        rw [← yY (ar y) rfl rfl, yB, Real.sq_sqrt (by norm_num), eB] at h3
        exact (mul_left_cancel₀ (mul_pos ρ0 rB).ne' (by linarith)).symm
      obtain ⟨n, hn | hn⟩ := Real.cos_eq_cos_iff.1 hc
      · left
        have : ar y = ar B + ψ B - n * (2 * Real.pi) := by linarith
        exact yY _ (by rw [this, Real.cos_sub_int_mul_two_pi]) (by rw [this, Real.sin_sub_int_mul_two_pi])
      · right
        have : ar y = ar B - ψ B + n * (2 * Real.pi) := by linarith
        exact yY _ (by rw [this, Real.cos_add_int_mul_two_pi]) (by rw [this, Real.sin_add_int_mul_two_pi])
    have mp : Y (ar B + ψ B) ∈ apexSet S A B C ↔
        ∀ E ∈ link S A C, ψ E ≤ adist (ar B + ψ B) (ar E) :=
      ⟨fun h3 => (cover _).1 h3.2.2.2, fun h3 => ⟨(Yc _).1, onp, (Yc _).2, (cover _).2 h3⟩⟩
    have mm : Y (ar B - ψ B) ∈ apexSet S A B C ↔
        ∀ E ∈ link S A C, ψ E ≤ adist (ar B - ψ B) (ar E) :=
      ⟨fun h3 => (cover _).1 h3.2.2.2, fun h3 => ⟨(Yc _).1, onm, (Yc _).2, (cover _).2 h3⟩⟩
    unfold endCnt
    by_cases hp : ∀ E ∈ link S A C, ψ E ≤ adist (ar B + ψ B) (ar E) <;>
    by_cases hm : ∀ E ∈ link S A C, ψ E ≤ adist (ar B - ψ B) (ar E)
    · rw [ite_eq_left hp, ite_eq_left hm]
      have : apexSet S A B C = {Y (ar B + ψ B), Y (ar B - ψ B)} := by
        ext y; constructor
        · exact all y
        · rintro (rfl | rfl)
          exacts [mp.2 hp, mm.2 hm]
      rw [this, Set.ncard_pair ne]
    · rw [ite_eq_left hp, ite_eq_right hm]
      have : apexSet S A B C = {Y (ar B + ψ B)} := by
        ext y; constructor
        · intro hy
          rcases all y hy with rfl | rfl
          exacts [rfl, absurd (mm.1 hy) hm]
        · rintro rfl
          exact mp.2 hp
      rw [this, Set.ncard_singleton]
    · rw [ite_eq_right hp, ite_eq_left hm]
      have : apexSet S A B C = {Y (ar B - ψ B)} := by
        ext y; constructor
        · intro hy
          rcases all y hy with rfl | rfl
          exacts [absurd (mp.1 hy) hp, rfl]
        · rintro rfl
          exact mm.2 hm
      rw [this, Set.ncard_singleton]
    · rw [ite_eq_right hp, ite_eq_right hm]
      have : apexSet S A B C = ∅ := by
        ext y; constructor
        · intro hy
          rcases all y hy with rfl | rfl
          exacts [absurd (mp.1 hy) hp, absurd (mm.1 hy) hm]
        · exact fun h3 => h3.elim
      rw [this, Set.ncard_empty]
  refine ⟨ar, ψ, sys, fun B hB => ⟨rfl, apex B hB⟩, ?_, ?_⟩
  · intro B hB D hD
    obtain ⟨sB, tB⟩ := mem.1 hB
    obtain ⟨sD, tD⟩ := mem.1 hD
    refine ⟨?_, cos_e B D tB tD, ?_, ?_⟩
    · rw [ag_adist_eq_arccos, cos_e B D tB tD]; rfl
    · intro hcell
      have hne : B ≠ D := fun e => by
        have := hcell.indep.injective.ne (show (1 : Fin 4) ≠ 3 by decide)
        exact this (by simpa using e)
      refine ⟨hne, ?_⟩
      obtain ⟨q₁, q₂, a1, a2, a3⟩ := cellq B D hcell
      -- the angle between the circumcentre and a corner is less than `ψ`
      have ang : ∀ w, TriCell A w C → q₁ * U w + q₂ * V w = k w →
          adist (Complex.arg ⟨q₁, q₂⟩) (ar w) < ψ w := by
        intro w tw hw
        obtain ⟨a, c, rw0, -⟩ := triD w tw
        obtain ⟨p0, p1, ew⟩ := ψe w tw
        have kp : 0 < k w := lt_of_lt_of_le (by positivity) (kpos w a c)
        rw [ag_adist_lt_iff p0.le (by linarith [Real.pi_pos])]
        set n := ‖(⟨q₁, q₂⟩ : ℂ)‖ with hn
        set θ := Complex.arg ⟨q₁, q₂⟩ with hθ
        have e1 : q₁ = n * Real.cos θ := (Complex.norm_mul_cos_arg (⟨q₁, q₂⟩ : ℂ)).symm
        have e2 : q₂ = n * Real.sin θ := (Complex.norm_mul_sin_arg (⟨q₁, q₂⟩ : ℂ)).symm
        have n0 : 0 ≤ n := norm_nonneg _
        have n2 : n ^ 2 = q₁ ^ 2 + q₂ ^ 2 := by
          rw [e1, e2]; linear_combination -(n ^ 2) * Real.sin_sq_add_cos_sq θ
        have nρ : n < ρ := lt_of_pow_lt_pow_left₀ 2 ρ0.le (by rw [n2]; exact a1)
        have e3 : n * r w * Real.cos (θ - ar w) = ρ * r w * Real.cos (ψ w) := by
          rw [← ew, ← hw, Real.cos_sub]
          conv_rhs => rw [Ue w, Ve w, e1, e2]
          ring
        have c0 : 0 < Real.cos (θ - ar w) := by
          by_contra h3
          push Not at h3
          have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg n0 rw0.le) h3
          rw [e3, ← ew] at this
          linarith
        have h3 : n * r w * Real.cos (θ - ar w) < ρ * r w * Real.cos (θ - ar w) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right nρ rw0) c0
        rw [e3] at h3
        exact lt_of_mul_lt_mul_left h3 (mul_pos ρ0 rw0).le
      have t1 := ang B tB a2
      have t2 := ang D tD a3
      rw [ag_adist_comm] at t1
      linarith [ag_adist_triangle (ar B) (Complex.arg ⟨q₁, q₂⟩) (ar D)]
    · rintro ⟨hne, hlt⟩
      obtain ⟨hs, α, β, q₁, q₂, w1, w2, w3, w4, w5⟩ := cen B hB D hD hne hlt
      obtain ⟨aB, cB, rB, -⟩ := triD B tB
      obtain ⟨aD, cD, rD, -⟩ := triD D tD
      refine ⟨ag_affInd_coord f hh0 fA fC ?_, ⟨aB, h2, aD, cB, hS sB sD hne, by rwa [dist_comm]⟩, ?_⟩
      · have : f B 1 * f D 2 - f D 1 * f B 2 = -(r B * r D * Real.sin (ar B - ar D)) := by
          change U B * V D - U D * V B = _
          rw [Ue B, Ue D, Ve B, Ve D, Real.sin_sub]; ring
        rw [this]
        exact neg_ne_zero.2 (mul_ne_zero (mul_pos rB rD).ne' hs)
      · refine ⟨f.symm !₂[0, q₁, q₂], √(h ^ 2 + (q₁ ^ 2 + q₂ ^ 2)),
          Real.sqrt_lt_sqrt (by positivity) w3, ?_⟩
        have o0 : X (f.symm !₂[0, q₁, q₂]) = 0 := by simp [hX]
        have o1 : U (f.symm !₂[0, q₁, q₂]) = q₁ := by simp [hU]
        have o2 : V (f.symm !₂[0, q₁, q₂]) = q₂ := by simp [hV]
        have fin : ∀ w, dist w (f.symm !₂[0, q₁, q₂]) ^ 2 = h ^ 2 + (q₁ ^ 2 + q₂ ^ 2) →
            dist w (f.symm !₂[0, q₁, q₂]) = √(h ^ 2 + (q₁ ^ 2 + q₂ ^ 2)) := fun w e => by
          rw [← e, Real.sqrt_sq dist_nonneg]
        have := k2 B
        have := k2 D
        refine ⟨fin A ?_, fin B ?_, fin C ?_, fin D ?_⟩
        · rw [dA, r2, o0, o1, o2]; ring
        · rw [dd, o0, o1, o2]; linarith
        · rw [dC', r2, o0, o1, o2]; ring
        · rw [dd, o0, o1, o2]; linarith
  · intro B hB D hD hcell
    exact ⟨mem.2 ⟨hB, (celltri B D hcell).1⟩, mem.2 ⟨hD, (celltri B D hcell).2⟩⟩

end
end KeplerHand.Vol
