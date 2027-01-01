module

public import KeplerHand.Contracts.Trig
public import KeplerHand.Ch9Short.Mix
public import KeplerHand.Ch9Short.AngleEnds

/-! `angle-bound.tex`: the lower bound for `Rrat (N/M)` -/

@[expose] public section

namespace KeplerHand.Short
open Real

/-- `Rrat q ≥ v` from the polynomial inequality -/
theorem Rrat_ge {N M v : ℝ} (hM : 0 < M) (hD : 0 < M + 11*N/6)
    (h : 0 ≤ N*M + 19/12*N^2 - M*(M+11*N/6)*v) : v ≤ Rrat (N/M) := by
  have h1 : 1 + 11*(N/M)/6 = (M + 11*N/6)/M := by field_simp
  have : Rrat (N/M) - v = (N*M + 19/12*N^2 - M*(M+11*N/6)*v) / (M*(M+11*N/6)) := by
    unfold Rrat; rw [h1]
    have h3 := hM.ne'
    have h2 := hD.ne'
    obtain ⟨K, hK⟩ : ∃ K, K = M + 11*N/6 := ⟨_, rfl⟩
    rw [← hK] at h2 ⊢
    have : N*M + 19/12*N^2 - M*K*v = N*K - N^2/4 - M*K*v := by rw [hK]; ring
    rw [this]
    field_simp
  have : 0 ≤ Rrat (N/M) - v := by rw [this]; positivity
  linarith

/-- a Möbius function with this sign of the determinant is concave -/
theorem mobius {N0 M0 a b W θ : ℝ} (h0 : 0 < M0) (h1 : 0 < M0 - b*W) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hb : 0 ≤ b) (hd : 0 ≤ a*M0 - b*N0) (hW : 0 ≤ W) :
    (1-θ)*(N0/M0) + θ*((N0 - a*W)/(M0 - b*W)) ≤ (N0 - a*(θ*W))/(M0 - b*(θ*W)) := by
  have h2 : 0 < M0 - b*(θ*W) := by nlinarith [mul_nonneg hb hW, mul_nonneg (mul_nonneg hb hW) (sub_nonneg.2 hθ1)]
  have key : (N0 - a*(θ*W))/(M0 - b*(θ*W)) - ((1-θ)*(N0/M0) + θ*((N0 - a*W)/(M0 - b*W))) =
      θ*(1-θ)*W^2*b*(a*M0 - b*N0) / ((M0 - b*(θ*W))*M0*(M0 - b*W)) := by
    have k0 := h0.ne'
    have k1 := h1.ne'
    have k2 := h2.ne'
    obtain ⟨D, hD⟩ : ∃ D, D = M0 - b*(θ*W) := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E, E = M0 - b*W := ⟨_, rfl⟩
    rw [← hD] at k2 ⊢
    rw [← hE] at k1 ⊢
    field_simp
    rw [hD, hE]
    ring
  have : 0 ≤ (N0 - a*(θ*W))/(M0 - b*(θ*W)) - ((1-θ)*(N0/M0) + θ*((N0 - a*W)/(M0 - b*W))) := by
    rw [key]
    have := sub_nonneg.2 hθ1
    positivity
  linarith

theorem root_poly {s w : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 13/50) (hw0 : 0 ≤ w) (hw' : w ≤ 169/10000) :
    (1+s)^2/4 + (47/100*(1+s) - 1/4)^2*w ≤
      2*((3/2 - s - (s^2+w)/2)/2)*(47/100*(1+s) - 1/4) := by
  have hb : 0 ≤ 47/100*(1+s) - 1/4 := by linarith
  have h1 : (47/100*(1+s) - 1/4)^2*w ≤ (12/100)*(169/10000) := by
    apply mul_le_mul _ hw' hw0 (by norm_num)
    nlinarith
  have h2 := mul_le_mul_of_nonneg_right
    (by linarith : 2*(7457/10000 - s/2 - s^2/4) ≤ 2*((3/2 - s - (s^2+w)/2)/2)) hb
  have h3 : 0 ≤ 2*(7457/10000 - s/2 - s^2/4)*(47/100*(1+s) - 1/4) - (1+s)^2/4
      - 12/100*(169/10000) := by
    nlinarith [mul_nonneg hs (sub_nonneg.2 hs'), mul_nonneg (mul_nonneg hs hs) (sub_nonneg.2 hs')]
  linarith

set_option maxHeartbeats 1000000 in
theorem Rrat_chain (hc : RratConcave) {x s w : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 13/50)
    (hx' : x ≤ 13/100) (hxs : x + s ≤ 13/50) (hw : 0 ≤ w) (hw' : w ≤ 169/10000) (hm : RratMono) :
    let c := 47/100*(1+s)
    let M := 1 - 2/3*s - 1/3*s^2 - 4/3*c*w
    let N := -x + s/3 + s^2/6 - (1/4 + c/3)*w
    79/100 < M ∧ -(14/100) ≤ N ∧ N ≤ M ∧
    -x + s/3 - 43/100*x^2 - x*s/2 + 13/36*s^2 - (7/18+143/1000)*w ≤ Rrat (N/M) := by
  intro c M N
  have hcw : (1+s)*w ≤ 126/100*(169/10000) := mul_le_mul (by linarith) hw' hw (by norm_num)
  have hcw0 : 0 ≤ (1+s)*w := by positivity
  have hs2 : s^2 ≤ 13/50*s := by nlinarith
  have hM : 79/100 < M := by simp only [M, c]; nlinarith
  have hN : -(14/100) ≤ N := by simp only [N, c]; nlinarith
  have hNM : N ≤ M := by simp only [N, M, c]; nlinarith
  refine ⟨hM, hN, hNM, ?_⟩
  set W : ℝ := 169/10000 with hW
  set M0 := 1 - 2/3*s - 1/3*s^2 with hM0
  set M1 := M0 - 4/3*c*W with hM1
  set N0 := -x + s/3 + s^2/6 with hN0
  set N1 := N0 - (1/4 + c/3)*W with hN1
  have hc0 : 0 < c := by simp only [c]; positivity
  have hM1p : 79/100 < M1 := by simp only [hM1, hM0, c, hW]; nlinarith
  have hM0p : 79/100 < M0 := by have : 0 ≤ c*W := by positivity
                                linarith
  have hN0l : -(14/100) ≤ N0 := by simp only [hN0]; nlinarith
  have hN1l : -(14/100) ≤ N1 := by simp only [hN1, hN0, c, hW]; nlinarith
  have hN0u : N0 ≤ M0 := by simp only [hN0, hM0]; nlinarith
  have hN1u : N1 ≤ M1 := by simp only [hN1, hM1, hN0, hM0, c, hW]; nlinarith
  have r0 : -x + s/3 - 43/100*x^2 - x*s/2 + 13/36*s^2 ≤ Rrat (N0/M0) := by
    have := ends0 hx hs hs' (by linarith)
    refine Rrat_ge (by linarith) (by linarith) (le_of_le_of_eq this ?_)
    simp only [hN0, hM0]; ring
  have r1 : -x + s/3 - 43/100*x^2 - x*s/2 + 13/36*s^2 - (7/18+143/1000)*W ≤ Rrat (N1/M1) := by
    have := ends1 hx hs hs' (by linarith)
    refine Rrat_ge (by linarith) (by linarith) (le_of_le_of_eq this ?_)
    simp only [hN0, hM0, hN1, hM1, c, hW]
  have mem : ∀ {n m : ℝ}, 79/100 < m → -(14/100) ≤ n → n ≤ m → n/m ∈ Set.Icc (-(1/2) : ℝ) 1 := by
    intro n m h1 h2 h3
    have hm : 0 < m := by linarith
    exact ⟨by rw [le_div_iff₀ hm]; linarith, by rw [div_le_one hm]; exact h3⟩
  have m0 := mem hM0p hN0l hN0u
  have m1 := mem hM1p hN1l hN1u
  set θ := w / W with hθ
  have hWp : 0 < W := by rw [hW]; norm_num
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hWp]; exact hw'
  have hwθ : w = θ*W := by rw [hθ]; field_simp
  have cc := hc.2 m0 m1 (sub_nonneg.2 hθ1) hθ0 (by ring)
  simp only [smul_eq_mul] at cc
  have mc := hc.1 m0 m1 (sub_nonneg.2 hθ1) hθ0 (by ring)
  simp only [smul_eq_mul] at mc
  have hchord : (1-θ)*(N0/M0) + θ*(N1/M1) ≤ N/M := by
    -- `N/M` is a concave Möbius function of `w`
    have eM : M = M0 - 4/3*c*(θ*W) := by simp only [M]; rw [hwθ]
    have eN : N = N0 - (1/4 + c/3)*(θ*W) := by simp only [N]; rw [hwθ]
    have hMp : 0 < M := by linarith
    have pos : 0 ≤ (1/4 + c/3)*M0 - 4/3*c*N0 := by
      have : (1/4 + c/3)*M0 - 4/3*c*N0 = 1/4*M0 + c*(1/3*M0 - 4/3*N0) := by ring
      rw [this]
      have : 0 ≤ 1/3*M0 - 4/3*N0 := by simp only [hM0, hN0]; nlinarith
      have := mul_nonneg hc0.le this
      linarith
    rw [eN, eM]
    exact mobius (by linarith) (by linarith) hθ0 hθ1 (by positivity) pos hWp.le
  have mono := hm.monotoneOn mc (mem hM hN hNM) hchord
  refine le_trans ?_ (cc.trans mono)
  have t0 := mul_le_mul_of_nonneg_left r0 (sub_nonneg.2 hθ1)
  have t1 := mul_le_mul_of_nonneg_left r1 hθ0
  rw [hwθ]
  linarith

end KeplerHand.Short
