module

public import KeplerHand.Contracts.Trig
public import KeplerHand.Ch9Short.Mix

/-! `angle-bound.tex`: the polynomial inequality behind (S) at `w = 0` and `w = r²`, by the printed table of
lower bounds for `4 a₀ B - a₁²`. The coefficients are expanded by a script and checked by `ring`. -/

@[expose] public section

namespace KeplerHand.Short
open Real

/-- The second printed row is positive: after removing the constant and dividing by `s` the quartic is
convex, and its tangent at `.15` is positive at both ends of `[0,.26]`. -/
theorem row_two {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 13/50) :
    0 ≤ (8/100000)*s^0 + (2/1000)*s^1 + (-2/100)*s^2 + (26/1000)*s^3 + (11/100)*s^4 + (33/100)*s^5 := by
  have c0 : 0 ≤ (s - 3/20)^2*(33/100*(s^2 + 3/10*s + 3*(3/20)^2) + 11/100*(s + 3/10) + 26/1000) := by
    positivity
  have c1 : 0 ≤ 2/1000 - 2/100*(3/20) + 26/1000*(3/20)^2 + 11/100*(3/20)^3 + 33/100*(3/20)^4
      + (-2/100 + 2*(26/1000)*(3/20) + 3*(11/100)*(3/20)^2 + 4*(33/100)*(3/20)^3)*(s - 3/20) := by
    norm_num; linarith
  have c2 := mul_nonneg hs (add_nonneg c0 c1)
  linarith

set_option maxHeartbeats 1000000 in
theorem ends0 {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 13/50) (h : 3*x + s ≤ 13/25) :
    let c := 47/100*(1+s)
    let M := 1 - 2/3*s - 1/3*s^2 - 4/3*c*(0)
    let N := -x + s/3 + s^2/6 - (1/4 + c/3)*(0)
    0 ≤ N*M + 19/12*N^2 - M*(M+11*N/6)*
      (-x + s/3 - 43/100*x^2 - x*s/2 + 13/36*s^2 - (7/18+143/1000)*(0)) := by
  intro c M N
  have hh : 0 ≤ 13/50 - s := by linarith
  set a₀ : ℝ := (209/648)*s^3 + (181/1944)*s^4 + (-4/243)*s^5 + (-13/3888)*s^6 with h0
  set a₁ : ℝ := (-5/8)*s^2 + (-499/648)*s^3 + (-125/648)*s^4 + (1/216)*s^5 with h1
  set B : ℝ := (1951/45000)*s^0 + (23549/67500)*s^1 + (28597/30000)*s^2 + (421/1800)*s^3 + (43/10800)*s^4 with hB
  have hM : 0 ≤ (473/600)*s^0 + (-473/900)*s^1 + (-473/1800)*s^2 := by nlinarith
  have hBp : 0 < B := by rw [hB]; positivity
  have hd : 0 ≤ 4*a₀*B - a₁^2 := by
    have e : 4*a₀*B - a₁^2 = (0)*s^0 + (0)*s^1 + (0)*s^2 + (407759/7290000)*s^3 + (734953/9720000)*s^4 + (2586919/6561000)*s^5 + (-5858719/29160000)*s^6 + (-2331269/8748000)*s^7 + (-7446337/131220000)*s^8 + (-421/262440)*s^9 + (-49/656100)*s^10 := by
      rw [h0, h1, hB]; ring
    rw [e]
    have p0 : 0 ≤ s^0 := by positivity
    have p1 : 0 ≤ s^1 := by positivity
    have p2 : 0 ≤ s^2 := by positivity
    have p3 : 0 ≤ s^3 := by positivity
    have p4 : 0 ≤ s^4 := by positivity
    have p5 : 0 ≤ s^5 := by positivity
    have t6 : s^6 ≤ (13/50)^1*s^5 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 1) p5
      calc s^6 = s^1*s^5 := by ring
        _ ≤ _ := this
    have t7 : s^7 ≤ (13/50)^2*s^5 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 2) p5
      calc s^7 = s^2*s^5 := by ring
        _ ≤ _ := this
    have t8 : s^8 ≤ (13/50)^3*s^5 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 3) p5
      calc s^8 = s^3*s^5 := by ring
        _ ≤ _ := this
    have t9 : s^9 ≤ (13/50)^4*s^5 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 4) p5
      calc s^9 = s^4*s^5 := by ring
        _ ≤ _ := this
    have t10 : s^10 ≤ (13/50)^5*s^5 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 5) p5
      calc s^10 = s^5*s^5 := by ring
        _ ≤ _ := this
    -- the printed row of lower bounds
    have low : (0)*s^0 + (0)*s^1 + (0)*s^2 + (55/1000)*s^3 + (75/1000)*s^4 + (32/100)*s^5 ≤ (0)*s^0 + (0)*s^1 + (0)*s^2 + (407759/7290000)*s^3 + (734953/9720000)*s^4 + (2586919/6561000)*s^5 + (-5858719/29160000)*s^6 + (-2331269/8748000)*s^7 + (-7446337/131220000)*s^8 + (-421/262440)*s^9 + (-49/656100)*s^10 := by
      norm_num at t6 t7 t8 t9 t10 p0 ⊢
      linarith
    refine le_trans ?_ low
    positivity
  have hq : 0 ≤ a₀ + a₁*x + B*x^2 := by
    have : 0 ≤ 4*B*(a₀ + a₁*x + B*x^2) := by nlinarith [sq_nonneg (2*B*x + a₁)]
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have e : N*M + 19/12*N^2 - M*(M+11*N/6)*
      (-x + s/3 - 43/100*x^2 - x*s/2 + 13/36*s^2 - (7/18+143/1000)*(0))
      = a₀ + a₁*x + B*x^2 + ((473/600)*s^0 + (-473/900)*s^1 + (-473/1800)*s^2)*x^2*((13/25 - s)/3 - x) := by
    simp only [N, M, c, h0, h1, hB]; ring
  rw [e]
  have : 0 ≤ ((473/600)*s^0 + (-473/900)*s^1 + (-473/1800)*s^2)*x^2*((13/25 - s)/3 - x) :=
    mul_nonneg (mul_nonneg hM (sq_nonneg x)) (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
theorem ends1 {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 13/50) (h : 3*x + s ≤ 13/25) :
    let c := 47/100*(1+s)
    let M := 1 - 2/3*s - 1/3*s^2 - 4/3*c*(169/10000)
    let N := -x + s/3 + s^2/6 - (1/4 + c/3)*(169/10000)
    0 ≤ N*M + 19/12*N^2 - M*(M+11*N/6)*
      (-x + s/3 - 43/100*x^2 - x*s/2 + 13/36*s^2 - (7/18+143/1000)*(169/10000)) := by
  intro c M N
  have hh : 0 ≤ 13/50 - s := by linarith
  set a₀ : ℝ := (238429055553284947/121500000000000000000)*s^0 + (-994281772061376877/243000000000000000000)*s^1 + (44448749692757527/9000000000000000000)*s^2 + (514728608242741/1620000000000000)*s^3 + (912477825149/10800000000000)*s^4 + (-35820583/1944000000)*s^5 + (-13/3888)*s^6 with h0
  set a₁ : ℝ := (-7082100336181/405000000000000)*s^0 + (-1085976077381/405000000000000)*s^1 + (-3341013494473/5400000000000)*s^2 + (-12345927983771/16200000000000)*s^3 + (-61618327/324000000)*s^4 + (1/216)*s^5 with h1
  set B : ℝ := (2240937785969/45000000000000)*s^0 + (33528983143921/90000000000000)*s^1 + (261457133365949/270000000000000)*s^2 + (1275637313/5400000000)*s^3 + (43/10800)*s^4 with hB
  have hM : 0 ≤ (350992961/450000000)*s^0 + (-240257039/450000000)*s^1 + (-473/1800)*s^2 := by nlinarith
  have hBp : 0 < B := by rw [hB]; positivity
  have hd : 0 ≤ 4*a₀*B - a₁^2 := by
    have e : 4*a₀*B - a₁^2 = (349010410293398389863847500929/4100625000000000000000000000000000)*s^0 + (8264690710496583111220630277561/4100625000000000000000000000000000)*s^1 + (-104745442287814836085586920947113/5467500000000000000000000000000000)*s^2 + (218848382104859292706139214975727/8201250000000000000000000000000000)*s^3 + (1838202827539809474832467311599321/16402500000000000000000000000000000)*s^4 + (22617594612293169591414758159/54675000000000000000000000000)*s^5 + (-177676920800532090370391177/820125000000000000000000000)*s^6 + (-188356712025052942877/683437500000000000000)*s^7 + (-9534610873986059/164025000000000000)*s^8 + (-92508553/54675000000)*s^9 + (-49/656100)*s^10 := by
      rw [h0, h1, hB]; ring
    rw [e]
    have p0 : 0 ≤ s^0 := by positivity
    have p1 : 0 ≤ s^1 := by positivity
    have p2 : 0 ≤ s^2 := by positivity
    have p3 : 0 ≤ s^3 := by positivity
    have p4 : 0 ≤ s^4 := by positivity
    have p5 : 0 ≤ s^5 := by positivity
    have t6 : s^6 ≤ (13/50)^1*s^5 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 1) p5
      calc s^6 = s^1*s^5 := by ring
        _ ≤ _ := this
    have t7 : s^7 ≤ (13/50)^2*s^5 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 2) p5
      calc s^7 = s^2*s^5 := by ring
        _ ≤ _ := this
    have t8 : s^8 ≤ (13/50)^3*s^5 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 3) p5
      calc s^8 = s^3*s^5 := by ring
        _ ≤ _ := this
    have t9 : s^9 ≤ (13/50)^4*s^5 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 4) p5
      calc s^9 = s^4*s^5 := by ring
        _ ≤ _ := this
    have t10 : s^10 ≤ (13/50)^5*s^5 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 5) p5
      calc s^10 = s^5*s^5 := by ring
        _ ≤ _ := this
    -- the printed row of lower bounds
    have low : (8/100000)*s^0 + (2/1000)*s^1 + (-2/100)*s^2 + (26/1000)*s^3 + (11/100)*s^4 + (33/100)*s^5 ≤ (349010410293398389863847500929/4100625000000000000000000000000000)*s^0 + (8264690710496583111220630277561/4100625000000000000000000000000000)*s^1 + (-104745442287814836085586920947113/5467500000000000000000000000000000)*s^2 + (218848382104859292706139214975727/8201250000000000000000000000000000)*s^3 + (1838202827539809474832467311599321/16402500000000000000000000000000000)*s^4 + (22617594612293169591414758159/54675000000000000000000000000)*s^5 + (-177676920800532090370391177/820125000000000000000000000)*s^6 + (-188356712025052942877/683437500000000000000)*s^7 + (-9534610873986059/164025000000000000)*s^8 + (-92508553/54675000000)*s^9 + (-49/656100)*s^10 := by
      norm_num at t6 t7 t8 t9 t10 p0 ⊢
      linarith
    refine le_trans ?_ low
    exact row_two hs hs'
  have hq : 0 ≤ a₀ + a₁*x + B*x^2 := by
    have : 0 ≤ 4*B*(a₀ + a₁*x + B*x^2) := by nlinarith [sq_nonneg (2*B*x + a₁)]
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have e : N*M + 19/12*N^2 - M*(M+11*N/6)*
      (-x + s/3 - 43/100*x^2 - x*s/2 + 13/36*s^2 - (7/18+143/1000)*(169/10000))
      = a₀ + a₁*x + B*x^2 + ((350992961/450000000)*s^0 + (-240257039/450000000)*s^1 + (-473/1800)*s^2)*x^2*((13/25 - s)/3 - x) := by
    simp only [N, M, c, h0, h1, hB]; ring
  rw [e]
  have : 0 ≤ ((350992961/450000000)*s^0 + (-240257039/450000000)*s^1 + (-473/1800)*s^2)*x^2*((13/25 - s)/3 - x) :=
    mul_nonneg (mul_nonneg hM (sq_nonneg x)) (by linarith)
  linarith

end KeplerHand.Short
