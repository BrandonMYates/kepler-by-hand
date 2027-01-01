module

public import KeplerHand.VolSpoke.Geom
public import KeplerHand.VolSpoke.Force
public import KeplerHand.Numerics

/-! The constants, the symmetries of the score, and the score with four spokes equal to `2`. -/

@[expose] public section

namespace KeplerHand
namespace VolSpoke
open Vol

theorem constants : Constants := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [al, ph₁, ph₂, mm, k₁, k₂] <;> num_bound

/-! ### Symmetries -/

lemma dih_swap (x p q a b z : ℝ) : dih x p q a b z = dih x a b p q z := by
  have h : perp x p q a b z = perp x a b p q z := by unfold perp; ring
  unfold dih; rw [h, mul_comm (rad2 x p q)]

lemma tetW_swap {x : ℝ} (hx : 0 < x) (p q a b z : ℝ) : tetW x p q a b z = tetW x a b p q z := by
  rw [tetWEq _ _ _ _ _ _ hx, tetWEq _ _ _ _ _ _ hx]; congr 1; unfold wSq; ring

lemma tetW_flip {x : ℝ} (hx : 0 < x) (p q a b z : ℝ) : tetW x p q a b z = tetW x q p b a z := by
  rw [tetWEq _ _ _ _ _ _ hx, tetWEq _ _ _ _ _ _ hx]; congr 1; unfold wSq; ring

lemma tetW_opp {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (p a b z : ℝ) :
    tetW x p q a b z = tetW q z b p x a := by
  rw [tetWEq _ _ _ _ _ _ hx, tetWEq _ _ _ _ _ _ hq]; congr 1; unfold wSq; ring

/-- exchange of `B` and `D` -/
lemma tetG_swap {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (p q a b : ℝ) :
    tetG x p q a b z = tetG x a b p q z := by
  unfold tetG
  rw [tetW_swap hx, dih_swap x p q a b z, dih_flip z p a q b x hz.ne', dih_swap p x q a z b,
    dih_swap q x p b z a, dih_swap a p z x b q, dih_swap b q z x a p]
  ring

/-- exchange of `A` and `C` -/
lemma tetG_flip {x p q a b z : ℝ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    tetG x p q a b z = tetG x q p b a z := by
  unfold tetG
  rw [tetW_flip hx, dih_flip x p q a b z hx.ne', dih_swap z p a q b x]
  ring

/-- `(A,B,C,D) → (B,D,C,A)` -/
lemma tetG_opp {x p q a b z : ℝ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < z) : tetG x p q a b z = tetG q z b p x a := by
  unfold tetG
  have e1 : dih q z b p x a = dih q x p b z a := by rw [dih_flip _ _ _ _ _ _ hq.ne', dih_swap]
  have e2 : dih a z p b x q = dih a p z x b q := dih_flip _ _ _ _ _ _ ha.ne'
  have e3 : dih z q b p a x = dih z p a q b x := dih_swap _ _ _ _ _ _
  have e4 : dih p z a q x b = dih p x q a z b := by rw [dih_flip _ _ _ _ _ _ hp.ne', dih_swap]
  have e5 : dih x b a q p z = dih x p q a b z := by rw [dih_flip _ _ _ _ _ _ hx.ne', dih_swap]
  rw [tetW_opp hx hq, e1, e2, e3, e4, e5]
  ring

/-! ### Four spokes equal to `2` -/

lemma arccos_eq_two_arctan {c u : ℝ} (hu : 0 ≤ u) (h : c = (1 - u ^ 2) / (1 + u ^ 2)) :
    Real.arccos c = 2 * Real.arctan u := by
  have h1 : Real.cos (2 * Real.arctan u) = c := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan, h]; field_simp; ring
  rw [← h1, Real.arccos_cos]
  · have := Real.arctan_nonneg.2 hu; linarith
  · have := Real.arctan_lt_pi_div_two u; linarith

lemma arccos_eq_arctan {c u : ℝ} (hu : 0 ≤ u) (h : c = 1 / Real.sqrt (1 + u ^ 2)) :
    Real.arccos c = Real.arctan u := by
  rw [h, ← Real.cos_arctan, Real.arccos_cos (Real.arctan_nonneg.2 hu)]
  have := Real.arctan_lt_pi_div_two u; have := Real.pi_pos; linarith

lemma dih_axis {x z : ℝ} (hx : 2 ≤ x) (hx8 : x ^ 2 < 8) (hz : 2 ≤ z) (hz8 : z ^ 2 < 8) :
    dih x 2 2 2 2 z = tt x z := by
  have hh0 : 0 < 16 - x ^ 2 - z ^ 2 := by linarith
  have hs := Real.sq_sqrt hh0.le
  have hsp := Real.sqrt_pos.2 hh0
  have hr : rad2 x 2 2 = 4 - x ^ 2 / 4 := by unfold rad2 axial; field_simp; ring
  have hp : perp x 2 2 2 2 z = 4 - z ^ 2 / 2 - x ^ 2 / 4 := by unfold perp axial; field_simp; ring
  have hR : 0 < 4 - x ^ 2 / 4 := by linarith
  unfold dih tt Vol.hh
  rw [hr, hp, Real.sqrt_mul_self hR.le]
  apply arccos_eq_two_arctan (by positivity)
  rw [div_pow, hs]
  have : 0 < 16 - x ^ 2 := by linarith
  rw [div_eq_div_iff hR.ne' (by positivity)]
  field_simp
  ring

lemma dih_spoke {x z : ℝ} (hx : 2 ≤ x) (hx8 : x ^ 2 < 8) (hz : 2 ≤ z) (hz8 : z ^ 2 < 8) :
    dih 2 x 2 2 z 2 = Real.arctan (4 * Vol.hh x z / (x * z)) := by
  have hh0 : 0 < 16 - x ^ 2 - z ^ 2 := by linarith
  have hs := Real.sq_sqrt hh0.le
  have hxz : 0 < x * z := by positivity
  have hq : rad2 2 x 2 * rad2 2 2 z = (x * z) ^ 2 * ((16 - x ^ 2) * (16 - z ^ 2)) / 16 ^ 2 := by
    unfold rad2 axial; ring
  have hp : perp 2 x 2 2 z 2 = (x * z) ^ 2 / 16 := by unfold perp axial; ring
  have hR : 0 < (16 - x ^ 2) * (16 - z ^ 2) := mul_pos (by linarith) (by linarith)
  unfold dih Vol.hh
  apply arccos_eq_arctan (by positivity)
  have e1 : Real.sqrt (rad2 2 x 2 * rad2 2 2 z)
      = x * z * Real.sqrt ((16 - x ^ 2) * (16 - z ^ 2)) / 16 := by
    rw [hq, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hxz.le, Real.sqrt_sq (by norm_num)]
  have e2 : (1 : ℝ) + (4 * Real.sqrt (16 - x ^ 2 - z ^ 2) / (x * z)) ^ 2
      = ((16 - x ^ 2) * (16 - z ^ 2)) / (x * z) ^ 2 := by
    rw [div_pow, mul_pow, hs]; field_simp; ring
  have hq0 := Real.sqrt_pos.2 hR
  rw [e1, e2, hp, Real.sqrt_div hR.le, Real.sqrt_sq hxz.le]
  field_simp

lemma tetW_flat {x z : ℝ} (hx : 2 ≤ x) (hx8 : x ^ 2 < 8) (hz : 2 ≤ z) (hz8 : z ^ 2 < 8) :
    tetW x 2 2 2 2 z = x * z * Vol.hh x z / 2 := by
  have hh0 : 0 < 16 - x ^ 2 - z ^ 2 := by linarith
  have h1 : rad2 x 2 2 * rad2 x 2 2 - perp x 2 2 2 2 z ^ 2
      = (z / 2) ^ 2 * (16 - x ^ 2 - z ^ 2) := by
    unfold rad2 perp axial; field_simp; ring
  unfold tetW Vol.hh
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  ring

theorem tetG_flat {x z : ℝ} (hx : 2 ≤ x) (hx8 : x ^ 2 < 8) (hz : 2 ≤ z) (hz8 : z ^ 2 < 8) :
    tetG x 2 2 2 2 z = G₀ x z := by
  have h1 := dih_axis hx hx8 hz hz8
  have h2 := dih_axis hz hz8 hx hx8
  have h3 := dih_spoke hx hx8 hz hz8
  have h4 : dih 2 2 z x 2 2 = dih 2 x 2 2 z 2 := dih_swap _ _ _ _ _ _
  unfold tetG G₀
  rw [tetW_flat hx hx8 hz hz8, h1, h2, h4, h3]
  ring

end VolSpoke
end KeplerHand
