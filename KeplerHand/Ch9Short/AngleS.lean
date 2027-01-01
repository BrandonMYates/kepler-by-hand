module

public import KeplerHand.Contracts.Trig
public import KeplerHand.Ch9Short.Mix
public import KeplerHand.Ch9Short.AngleChain

/-! `angle-bound.tex`: the quadratic lower bound (S) for three short sides -/

@[expose] public section

namespace KeplerHand.Short
open Real

theorem root_bound {y z s w : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hy' : y ≤ 13/100) (hz' : z ≤ 13/100)
    (hsd : s = y + z) (hwd : w = (y - z)^2) (hw' : w ≤ 169/10000) :
    0 < 1 - (0.5 + y)^2 ∧ 0 < 1 - (0.5 + z)^2 ∧
    3/4*(1 - 2/3*s - 1/3*s^2 - 4/3*(47/100*(1+s))*w) ≤
      √(1 - (0.5 + y)^2) * √(1 - (0.5 + z)^2) := by
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 13/50 := by linarith
  have hw0 : 0 ≤ w := by rw [hwd]; positivity
  have sq : ∀ v : ℝ, 0 ≤ v → v ≤ 13/100 → 0 < 1 - (0.5 + v)^2 := by
    intro v h0 h1
    have : (0.5 + v)^2 ≤ (63/100)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hAp := sq y hy hy'
  have hCp := sq z hz hz'
  refine ⟨hAp, hCp, ?_⟩
  rw [← sqrt_mul hAp.le]
  apply le_sqrt_of_sq_le
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = (3/2 - s - (s^2+w)/2)/2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = 47/100*(1+s) - 1/4 := ⟨_, rfl⟩
  have eAC : (1 - (0.5 + y)^2) * (1 - (0.5 + z)^2) = S0^2 - (1+s)^2*w/4 := by
    rw [hS0, hsd, hwd]; ring
  have e : 3/4*(1 - 2/3*s - 1/3*s^2 - 4/3*(47/100*(1+s))*w) = S0 - β*w := by
    rw [hS0, hβ]; ring
  rw [eAC, e]
  have hkey := root_poly hs0 hs1 hw0 hw'
  rw [← hS0, ← hβ] at hkey
  have := mul_le_mul_of_nonneg_right hkey hw0
  linarith

set_option maxHeartbeats 1000000 in
/-- (S): the angle opposite `.5 + x`. -/
theorem angle_S (ha : AngleRatio) (hm : RratMono) (hc : RratConcave) {x y z : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 0.13) (hy : 0 ≤ y) (hy' : y ≤ 0.13) (hz : 0 ≤ z) (hz' : z ≤ 0.13)
    (hs : x + y + z ≤ 0.26) :
    √2 * LQ x y z ≤ ang (0.5 + x) (0.5 + y) (0.5 + z) - Astar := by
  norm_num at hx' hy' hz' hs
  have hw' : (y - z)^2 ≤ 169/10000 := by
    have : |y - z| ≤ 13/100 := abs_le.2 ⟨by linarith, by linarith⟩
    calc (y - z)^2 = |y - z|^2 := (sq_abs _).symm
      _ ≤ (13/100)^2 := by gcongr
      _ = _ := by norm_num
  obtain ⟨hM, hN, hNM, hR⟩ := Rrat_chain hc (x := x) (s := y + z) (w := (y-z)^2) hx (by linarith)
    (by linarith) hx' (by linarith) (sq_nonneg _) hw' hm
  set s := y + z with hsd
  set w := (y - z)^2 with hwd
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 13/50 := by linarith
  have hw0 : 0 ≤ w := sq_nonneg _
  set M := 1 - 2/3*s - 1/3*s^2 - 4/3*(47/100*(1+s))*w with hMd
  set N := -x + s/3 + s^2/6 - (1/4 + 47/100*(1+s)/3)*w with hNd
  have hyz : y*z = (s^2 - w)/4 := by rw [hsd, hwd]; ring
  set A := 1 - (0.5 + y)^2 with hA
  set C := 1 - (0.5 + z)^2 with hC
  obtain ⟨hAp, hCp, hroot⟩ : 0 < A ∧ 0 < C ∧ 3/4*M ≤ √A * √C :=
    root_bound hy hz hy' hz' hsd hwd hw'
  set T := (0.5 + x) - (0.5 + y)*(0.5 + z) with hT
  have eT : T = 1/4*M - N := by
    have : T = 1/4 + x - s/2 - y*z := by rw [hT, hsd]; ring
    rw [this, hyz, hMd, hNd]; ring
  have hTp : 0 ≤ T := by
    have : (0.5 + y)*(0.5 + z) ≤ 63/100*(63/100) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    rw [hT]; linarith
  have hMp : 0 < M := by linarith
  have hrp : 0 < √A * √C := by positivity
  have hcos1 : T / (√A * √C) ≤ T/(3/4*M) :=
    div_le_div_of_nonneg_left hTp (by positivity) hroot
  have hTM : T/(3/4*M) ≤ 1 := by rw [div_le_one (by positivity), eT]; linarith
  have hcos : cos (ang (0.5 + x) (0.5 + y) (0.5 + z)) = T/(√A * √C) := by
    unfold ang
    exact cos_arccos (le_trans (by norm_num) (show 0 ≤ T/(√A * √C) by positivity)) (hcos1.trans hTM)
  have hr0 : 0 ≤ T/(√A * √C) := by positivity
  have hq : N/M ≤ (1 - 3*cos (ang (0.5 + x) (0.5 + y) (0.5 + z)))/4 := by
    rw [hcos]
    have : N/M = (1 - 3*(T/(3/4*M)))/4 := by rw [eT]; field_simp; ring
    rw [this]; linarith
  have h1 : N/M ∈ Set.Icc (-(1/2) : ℝ) 1 :=
    ⟨by rw [le_div_iff₀ hMp]; linarith, by rw [div_le_one hMp]; exact hNM⟩
  have h2 : (1 - 3*cos (ang (0.5 + x) (0.5 + y) (0.5 + z)))/4 ∈ Set.Icc (-(1/2) : ℝ) 1 := by
    refine ⟨h1.1.trans hq, ?_⟩
    rw [hcos]; linarith
  have h3 := hm.monotoneOn h1 h2 hq
  have h4 := ha _ (arccos_nonneg _) (arccos_le_pi _) |> h3.trans
  have h5 : LQ x y z ≤ (ang (0.5 + x) (0.5 + y) (0.5 + z) - Astar)/√2 := by
    refine le_trans (le_of_eq ?_) (hR.trans h4)
    unfold LQ; rw [hsd, hwd]; ring
  rw [le_div_iff₀ (by positivity)] at h5
  linarith

end KeplerHand.Short
