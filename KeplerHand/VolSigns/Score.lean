module

public import KeplerHand.Contracts.VolSigns
public import KeplerHand.Numerics

/-! Chapter 23, Section 1, "The two local signs": facts about the score stated in the text.
* `tetG_eq`: formula (tetra-score), from the solid angles and `k₁ - cc i = k₂ L(i/2)` (`cc_eq`)
* `score_tetrahedron`, `score_octahedron`: the regular solids of side 2 have score zero. The octahedron is cut
  along a diagonal into four congruent tetrahedra with spokes 2; each has score zero.
* `k₁_bounds`, `k₂_bounds`: the printed digits. -/

@[expose] public section

open Real
namespace KeplerHand
namespace Vol

/-- `cc i = k₁ - k₂ L(i/2)` -/
theorem cc_eq (i : ℝ) : cc i = k₁ - k₂ * Lfun (i / 2) := by
  have h : max (2.52 - i) 0 = 0.52 * Lfun (i / 2) := by
    unfold Lfun
    rw [mul_max_of_nonneg _ _ (by norm_num), mul_zero]
    congr 1; ring
  unfold cc mm
  rw [h]; ring

/-- Formula (tetra-score): `V - k₁/2 ∑ Ω + k₂ ∑ L θ = V + 2π k₁ - ∑ (k₁ - k₂ L) θ`. -/
theorem tetG_eq (x p q a b z : ℝ) : tetG x p q a b z = tetW x p q a b z / 6
    - k₁ / 2 * ((dih x p q a b z + dih p x q a z b + dih a p z x b q - π)
      + (dih x p q a b z + dih q x p b z a + dih b q z x a p - π)
      + (dih p x q a z b + dih q x p b z a + dih z p a q b x - π)
      + (dih a p z x b q + dih b q z x a p + dih z p a q b x - π))
    + k₂ * (Lfun (x / 2) * dih x p q a b z + Lfun (p / 2) * dih p x q a z b
      + Lfun (q / 2) * dih q x p b z a + Lfun (a / 2) * dih a p z x b q
      + Lfun (b / 2) * dih b q z x a p + Lfun (z / 2) * dih z p a q b x) := by
  unfold tetG; simp only [cc_eq]; ring

theorem score_tau_pos : 0 < 4 * π - 20 * (3 * arccos (1 / 3) - π) := by
  have h1 := Astar_lt; have h2 := pi_gt
  unfold Astar at h1; linarith

theorem Lfun_one : Lfun (2 / 2) = 1 := by unfold Lfun; norm_num
theorem Lfun_long {i : ℝ} (h : 2.52 ≤ i) : Lfun (i / 2) = 0 := by
  unfold Lfun; exact max_eq_right (by rw [div_nonpos_iff]; right; constructor <;> linarith)

theorem score_tetrahedron : tetG 2 2 2 2 2 2 = 0 := by
  have h : dih 2 2 2 2 2 2 = arccos (1 / 3) := by
    unfold dih perp rad2 axial
    norm_num
  have w : tetW 2 2 2 2 2 2 = 4 * √2 := by
    unfold tetW perp rad2 axial
    norm_num
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]; ring
  have t := score_tau_pos.ne'
  unfold tetG
  rw [h, w, cc_eq, Lfun_one]
  unfold k₁ k₂
  simp only
  generalize arccos (1 / 3) = A at *
  obtain ⟨T, hT⟩ : ∃ T, T = 4 * π - 20 * (3 * A - π) := ⟨_, rfl⟩
  rw [← hT] at t ⊢
  have hA : A = (24 * π - T) / 60 := by linarith
  rw [hA]
  have hp := pi_pos.ne'
  field_simp
  ring

theorem score_octahedron : tetG (2 * √2) 2 2 2 2 2 = 0 := by
  have s2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have s0 : 0 < √2 := by positivity
  have s3 : (√3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, sq_sqrt (by norm_num)]; norm_num
  -- the angle at a spoke is half the dihedral angle of the octahedron
  have half : arccos (√3)⁻¹ = (π - arccos (1 / 3)) / 2 := by
    have h1 : arccos (-(1 / 3)) = 2 * arccos (√3)⁻¹ := by
      have p : (0 : ℝ) ≤ (√3)⁻¹ := by positivity
      have q : (√3)⁻¹ ≤ 1 := by nlinarith
      rw [← arccos_cos (mul_nonneg (by norm_num) (arccos_nonneg (√3)⁻¹))
        (by linarith [arccos_le_pi_div_two.2 p]), cos_two_mul, cos_arccos (by linarith) q, s3]
      norm_num
    rw [arccos_neg] at h1; linarith
  have ax : axial (2 * √2) 2 2 = √2 := by unfold axial; field_simp; linarith
  have ax' : axial 2 (2 * √2) 2 = 2 := by unfold axial; rw [mul_pow, s2]; norm_num
  have a1 : axial 2 2 2 = 1 := by unfold axial; norm_num
  have a2 : axial 2 2 (2 * √2) = 0 := by unfold axial; rw [mul_pow, s2]; norm_num
  have dx : dih (2 * √2) 2 2 2 2 2 = π / 2 := by
    unfold dih perp; rw [ax, ← pow_two, s2]; norm_num
  have dz : dih 2 2 2 2 2 (2 * √2) = π - arccos (1 / 3) := by
    unfold dih perp rad2; rw [a1, mul_pow, s2, ← arccos_neg]; congr 1
    norm_num
  have v : (2 : ℝ) / √12 = (√3)⁻¹ := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
    field_simp
  have dp : dih 2 (2 * √2) 2 2 2 2 = (π - arccos (1 / 3)) / 2 := by
    rw [← half, ← v]; unfold dih perp rad2; rw [ax', a1, mul_pow, s2]; norm_num
  have da : dih 2 2 2 (2 * √2) 2 2 = (π - arccos (1 / 3)) / 2 := by
    rw [← half, ← v]; unfold dih perp rad2; rw [ax', a1, mul_pow, s2]; norm_num
  have w : tetW (2 * √2) 2 2 2 2 2 = 4 * √2 := by
    unfold tetW perp rad2; rw [ax, ← pow_two, s2]; norm_num
    ring
  have t := score_tau_pos.ne'
  have l : Lfun (2 * √2 / 2) = 0 := Lfun_long (by nlinarith [sqrt_two_gt])
  unfold tetG
  rw [dx, dz, dp, da, w, cc_eq, cc_eq, Lfun_one, l]
  unfold k₁ k₂
  simp only
  generalize arccos (1 / 3) = A at *
  obtain ⟨T, hT⟩ : ∃ T, T = 4 * π - 20 * (3 * A - π) := ⟨_, rfl⟩
  rw [← hT] at t ⊢
  have hA : A = (24 * π - T) / 60 := by linarith
  rw [hA]
  have hp := pi_pos.ne'
  field_simp
  ring

/-- `1.28862138 < k₁ < 1.28862139` -/
theorem k₁_bounds : 1.28862138 < k₁ ∧ k₁ < 1.28862139 := by
  have a1 := Astar_gt; have a2 := Astar_lt; have p1 := pi_gt; have p2 := pi_lt
  have r1 := sqrt_two_gt; have r2 := sqrt_two_lt
  have t := score_tau_pos
  unfold Astar at a1 a2
  unfold k₁; simp only
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 3 * arccos (1 / 3) - π := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 4 * π - 20 * σ := ⟨_, rfl⟩
  rw [← hσ, ← hτ] at t ⊢
  have s1 : 0.55128559843251 < σ := by linarith
  have s2 : σ < 0.55128559843255 := by linarith
  have t1 : 1.54065864570816 < τ := by linarith
  have t2 : τ < 1.54065864570900 := by linarith
  have p0 := pi_pos
  have s0 : 0 < σ := by linarith
  rw [lt_div_iff₀ (mul_pos p0 t), div_lt_iff₀ (mul_pos p0 t)]
  constructor
  · calc 1.28862138 * (π * τ) ≤ 1.28862138 * (3.14159265358980 * 1.54065864570900) := by gcongr
      _ < 8 * 1.41421356237309 * 0.55128559843251 := by norm_num
      _ ≤ 8 * √2 * σ := by gcongr
  · calc 8 * √2 * σ ≤ 8 * 1.41421356237310 * 0.55128559843255 := by gcongr
      _ < 1.28862139 * (3.14159265358979 * 1.54065864570816) := by norm_num
      _ ≤ 1.28862139 * (π * τ) := by gcongr

/-- `.06471751 < k₂ < .06471752` -/
theorem k₂_bounds : 0.06471751 < k₂ ∧ k₂ < 0.06471752 := by
  have a1 := Astar_gt; have a2 := Astar_lt; have p1 := pi_gt; have p2 := pi_lt
  have r1 := sqrt_two_gt; have r2 := sqrt_two_lt
  have t := score_tau_pos
  unfold Astar at a1 a2
  unfold k₂; simp only
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 3 * arccos (1 / 3) - π := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 4 * π - 20 * σ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = 6 * σ - π := ⟨_, rfl⟩
  rw [← hσ, ← hτ] at t ⊢
  rw [← hν]
  have s1 : 0.16612093700520 < ν := by linarith
  have s2 : ν < 0.16612093700560 := by linarith
  have t1 : 1.54065864570816 < τ := by linarith
  have t2 : τ < 1.54065864570900 := by linarith
  have p0 := pi_pos
  have s0 : 0 < ν := by linarith
  have q0 : 0 < 3 * π := by positivity
  rw [lt_div_iff₀ (mul_pos q0 t), div_lt_iff₀ (mul_pos q0 t)]
  constructor
  · calc 0.06471751 * (3 * π * τ) ≤ 0.06471751 * (3 * 3.14159265358980 * 1.54065864570900) := by gcongr
      _ < 4 * 1.41421356237309 * 0.16612093700520 := by norm_num
      _ ≤ 4 * √2 * ν := by gcongr
  · calc 4 * √2 * ν ≤ 4 * 1.41421356237310 * 0.16612093700560 := by gcongr
      _ < 0.06471752 * (3 * 3.14159265358979 * 1.54065864570816) := by norm_num
      _ ≤ 0.06471752 * (3 * π * τ) := by gcongr

end Vol
end KeplerHand
