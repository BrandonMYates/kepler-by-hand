module

public import KeplerHand.Defs

/-! Bernstein form of the six columns of Chapter 10, Section 2 (generated). -/

@[expose] public section

namespace KeplerHand.ThreeRows

/-- Bernstein weights times the coefficients of `2 - p`. -/
noncomputable def om0 (z : ℝ) : ℝ := (38/27) * (1*z^0*(1-z)^5)
noncomputable def om1 (z : ℝ) : ℝ := (173411/135000) * (5*z^1*(1-z)^4)
noncomputable def om2 (z : ℝ) : ℝ := (26137/22500) * (10*z^2*(1-z)^3)
noncomputable def om3 (z : ℝ) : ℝ := (140233/135000) * (10*z^3*(1-z)^2)
noncomputable def om4 (z : ℝ) : ℝ := (30911/33750) * (5*z^4*(1-z)^1)
noncomputable def om5 (z : ℝ) : ℝ := (793/1000) * (1*z^5*(1-z)^0)
theorem col_v (z p : ℝ) (hp : p = 16/27 + z*(1.207-16/27)) :
    (2-p) * (p - 1/2) = om0 z * (5/54) + om1 z * (709273/3121398) + om2 z * (1010147693/2822796000) + om3 z * (3657872237/7572582000) + om4 z * (74261231/123644000) + om5 z * (707/1000) := by
  subst hp; simp only [om0, om1, om2, om3, om4, om5]; ring

theorem col_b (z p : ℝ) (hp : p = 16/27 + z*(1.207-16/27)) :
    (p*(1-p)/2) = om0 z * (44/513) + om1 z * (37955/445914) + om2 z * (384341693/5645592000) + om3 z * (436745237/15145164000) + om4 z * (-10272769/247288000) + om5 z * (-249849/1586000) := by
  subst hp; simp only [om0, om1, om2, om3, om4, om5]; ring

theorem col_t (z p : ℝ) (hp : p = 16/27 + z*(1.207-16/27)) :
    (2-p) * ((p-16/27)*(2*p-(p-16/27)/2)*((2.35-1.35*p)*(p-1))) = om0 z * (0/1) + om1 z * (-1719682096/17066243565) + om2 z * (-5268731744071/41156365680000) + om3 z * (-9137871681049921/220816491120000000) + om4 z * (296684241876433/3520956093750000) + om5 z * (625544870738639/3240000000000000) := by
  subst hp; simp only [om0, om1, om2, om3, om4, om5]; ring

theorem col_u (z p : ℝ) (hp : p = 16/27 + z*(1.207-16/27)) :
    (p*(2.714-2*p)/2) = om0 z * (20639/64125) + om1 z * (82289351/222957000) + om2 z * (1111623521/2822796000) + om3 z * (2938393463/7572582000) + om4 z * (41976323/123644000) + om5 z * (3621/15860) := by
  subst hp; simp only [om0, om1, om2, om3, om4, om5]; ring

theorem col_r (z p : ℝ) (hp : p = 16/27 + z*(1.207-16/27)) :
    (2-p) * ((p-16/27)*(2*p-(p-16/27)/2)*((2.25-1.19*p)*(2*p-2.714))) = om0 z * (0/1) + om1 z * (-108533208085516/287992860159375) + om2 z * (-5320727759774139349/8334164050200000000) + om3 z * (-119944637703715952507/184013742600000000000) + om4 z * (-4602420175844181412267/9013647600000000000000) + om5 z * (-153562373843021/486000000000000) := by
  subst hp; simp only [om0, om1, om2, om3, om4, om5]; ring

theorem col_H (z p : ℝ) (hp : p = 16/27 + z*(1.207-16/27)) :
    (2-p) * (2*p*(p-16/27)) = om0 z * (0/1) + om1 z * (20172224/126416619) + om2 z * (23199368131/57161619000) + om3 z * (655879010987/904689000000) + om4 z * (101598550817/92733000000) + om5 z * (20022923/13500000) := by
  subst hp; simp only [om0, om1, om2, om3, om4, om5]; ring

theorem col_one (z p : ℝ) (hp : p = 16/27 + z*(1.207-16/27)) :
    2 - p = om0 z + om1 z + om2 z + om3 z + om4 z + om5 z := by
  subst hp; simp only [om0, om1, om2, om3, om4, om5]; ring

end KeplerHand.ThreeRows
