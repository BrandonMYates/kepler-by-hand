module

public import KeplerHand.Trig.Angles
public import KeplerHand.Ch9Long.Bern

/-! Chapter 9, section 9: the first derivatives along the long side, needed at the midpoint. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck
open KeplerHand.Long

theorem lt_deriv (a b f : ℝ) :
    HasDerivAt (fun f => lt a b f) (-(0.6 * (1 - 0.13 * (a + 2 * b)))) f := by
  have h := (((hasDerivAt_id f).const_mul (0.6 : ℝ)).mul_const (1 - 0.13 * (a + 2 * b))).const_sub (11 / 27)
  exact h.congr_deriv (by ring)

theorem dev0_deriv {a b f : ℝ} (h : TriDots (lt a b f) (lX a b) (lY b)) :
    HasDerivAt (dev 0 a b) (0.6 * (1 - 0.13 * (a + 2 * b)) / √(gramD (lt a b f) (lX a b) (lY b))) f := by
  have := (angDeriv _ _ _ _ _ _ _ (lt_deriv a b f) (hasDerivAt_const f (lX a b))
    (hasDerivAt_const f (lY b)) h).sub_const Astar
  exact this.congr_deriv (by ring)
theorem dev1_deriv {a b f : ℝ} (h : TriDots (lt a b f) (lX a b) (lY b)) :
    HasDerivAt (dev 1 a b) (-(0.6 * (1 - 0.13 * (a + 2 * b))) * (lY b - lX a b * lt a b f) /
      (1 - lt a b f ^ 2) / √(gramD (lt a b f) (lX a b) (lY b))) f := by
  have := (angDeriv _ _ _ _ _ _ _ (hasDerivAt_const f (lX a b)) (hasDerivAt_const f (lY b))
    (lt_deriv a b f) h.rot).sub_const Astar
  exact this.congr_deriv (by rw [gramD_rot]; ring)
theorem dev2_deriv {a b f : ℝ} (h : TriDots (lt a b f) (lX a b) (lY b)) :
    HasDerivAt (dev 2 a b) (-(0.6 * (1 - 0.13 * (a + 2 * b))) * (lX a b - lY b * lt a b f) /
      (1 - lt a b f ^ 2) / √(gramD (lt a b f) (lX a b) (lY b))) f := by
  have := (angDeriv _ _ _ _ _ _ _ (hasDerivAt_const f (lY b)) (lt_deriv a b f)
    (hasDerivAt_const f (lX a b)) h.rot.rot).sub_const Astar
  exact this.congr_deriv (by rw [gramD_rot, gramD_rot]; ring)

/-- quotient by a square root -/
theorem div_sqrt_deriv {N R : ℝ → ℝ} {n r f : ℝ} (hN : HasDerivAt N n f) (hR : HasDerivAt R r f)
    (h : 0 < R f) : HasDerivAt (fun x => N x / √(R x)) ((n - N f * r / (2 * R f)) / √(R f)) f := by
  have hs := Real.sqrt_pos.2 h
  refine (hN.div (hR.sqrt h.ne') hs.ne').congr_deriv ?_
  have e : √(R f) ^ 2 = R f := Real.sq_sqrt h.le
  rw [e]
  field_simp
  rw [e]
  ring

theorem gram0_deriv (f : ℝ) : HasDerivAt (fun f => gramD (lt 0 0 f) (1 / 2) (1 / 2))
    ((1 / 2 - 2 * lt 0 0 f) * (-0.6)) f := by
  have h := lt_deriv 0 0 f
  have := (((h.const_mul (1 / 2 : ℝ)).sub (h.pow 2)).const_add (1 / 2 : ℝ))
  have e : (fun f => gramD (lt 0 0 f) (1 / 2) (1 / 2)) =
      fun f => 1 / 2 + (1 / 2 * lt 0 0 f - lt 0 0 f ^ 2) := by funext x; unfold gramD; ring
  rw [e]
  exact this.congr_deriv (by norm_num; ring)

theorem mix0_deriv (β u v f : ℝ) (h : 0 < gramD (lt 0 0 f) (1 / 2) (1 / 2)) :
    HasDerivAt (mixInc 0 β u v) ((β * (-0.2) - β * ((2 * (16 / 27) - 0.6 * f) / 3) *
      ((1 / 2 - 2 * lt 0 0 f) * (-0.6)) / (2 * gramD (lt 0 0 f) (1 / 2) (1 / 2))) /
        √(gramD (lt 0 0 f) (1 / 2) (1 / 2))) f := by
  have hN : HasDerivAt (fun f : ℝ => β * ((2 * (16 / 27) - 0.6 * f) / 3)) (β * (-0.2)) f :=
    ((((hasDerivAt_id f).const_mul (0.6 : ℝ)).const_sub (2 * (16 / 27))).div_const 3 |>.const_mul β).congr_deriv
      (by ring)
  have := div_sqrt_deriv hN (gram0_deriv f) h
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  show β / √(gramD (lt 0 0 x) (1 / 2) (1 / 2)) * ((2 * (16 / 27) - 0.6 * x) / 3) = _
  ring

theorem mix1_deriv (β u v f : ℝ) (h : 0 < gramD (lt 0 0 f) (1 / 2) (1 / 2)) (h1 : 0 < 1 + lt 0 0 f) :
    HasDerivAt (mixInc 1 β u v) ((β * ((1 + 11 / 27) / 2 * 0.6 / (1 + lt 0 0 f) ^ 2 - v * 0.8)
      - β * ((1 + 11 / 27) / 2 / (1 + lt 0 0 f) - (u + v * (4 * (1 - lt 0 0 f) / 3))) *
      ((1 / 2 - 2 * lt 0 0 f) * (-0.6)) / (2 * gramD (lt 0 0 f) (1 / 2) (1 / 2))) /
        √(gramD (lt 0 0 f) (1 / 2) (1 / 2))) f := by
  have ht := lt_deriv 0 0 f
  have hN : HasDerivAt (fun f : ℝ => β * ((1 + 11 / 27) / 2 / (1 + lt 0 0 f)
      - (u + v * (4 * (1 - lt 0 0 f) / 3))))
      (β * ((1 + 11 / 27) / 2 * 0.6 / (1 + lt 0 0 f) ^ 2 - v * 0.8)) f := by
    have k1 := ((hasDerivAt_const f ((1 + 11 / 27 : ℝ) / 2)).div (ht.const_add 1) h1.ne')
    have k2 := ((((ht.const_sub 1).const_mul (4 : ℝ)).div_const 3).const_mul v).const_add u
    exact ((k1.sub k2).const_mul β).congr_deriv (by ring)
  have := div_sqrt_deriv hN (gram0_deriv f) h
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  show β / √(gramD (lt 0 0 x) (1 / 2) (1 / 2)) * ((1 + 11 / 27) / 2 / (1 + lt 0 0 x)
    - (u + v * (4 * (1 - lt 0 0 x) / 3))) = _
  ring

theorem edgeU_deriv (a b f : ℝ) (h : 0 < 2 * (1 - lt a b f) * (1 - lX a b) * (1 - lY b)) :
    HasDerivAt (edgeU a b) (((2 * (11 / 27 - lt a b f) * (0.6 * (1 - 0.13 * (a + 2 * b))) *
        (lX a b + lY b - 1 - lt a b f) + (11 / 27 - lt a b f) ^ 2 * (0.6 * (1 - 0.13 * (a + 2 * b))))
      - (11 / 27 - lt a b f) ^ 2 * (lX a b + lY b - 1 - lt a b f) *
        (2 * (0.6 * (1 - 0.13 * (a + 2 * b))) * (1 - lX a b) * (1 - lY b)) /
        (2 * (2 * (1 - lt a b f) * (1 - lX a b) * (1 - lY b)))) /
      √(2 * (1 - lt a b f) * (1 - lX a b) * (1 - lY b))) f := by
  have ht := lt_deriv a b f
  refine div_sqrt_deriv (N := fun f => (11 / 27 - lt a b f) ^ 2 * (lX a b + lY b - 1 - lt a b f))
    (R := fun f => 2 * (1 - lt a b f) * (1 - lX a b) * (1 - lY b)) ?_ ?_ h
  · exact (((ht.const_sub (11 / 27)).pow 2).mul (ht.const_sub (lX a b + lY b - 1))).congr_deriv
      (by norm_num)
  · exact ((((ht.const_sub 1).const_mul (2 : ℝ)).mul_const (1 - lX a b)).mul_const
      (1 - lY b)).congr_deriv (by ring)

theorem edgeMix_deriv (β f : ℝ) (h : 0 < 16 / 27 + 0.6 * f) :
    HasDerivAt (edgeMix β) ((√2 * (0.72 * f * ((1 - 1.5 * β) * (16 / 27 + 0.6 * f)
        + (-1 + β * (3 + 16 / 27) / 2) + (16 / 27 * β / 2) / (16 / 27 + 0.6 * f))
        + (0.6 * f) ^ 2 * ((1 - 1.5 * β) * 0.6 - (16 / 27 * β / 2) * 0.6 / (16 / 27 + 0.6 * f) ^ 2))
      - √2 * (0.6 * f) ^ 2 * ((1 - 1.5 * β) * (16 / 27 + 0.6 * f)
        + (-1 + β * (3 + 16 / 27) / 2) + (16 / 27 * β / 2) / (16 / 27 + 0.6 * f)) * 0.6 /
        (2 * (16 / 27 + 0.6 * f))) / √(16 / 27 + 0.6 * f)) f := by
  have hp : HasDerivAt (fun f : ℝ => 16 / 27 + 0.6 * f) 0.6 f :=
    (((hasDerivAt_id f).const_mul (0.6 : ℝ)).const_add (16 / 27)).congr_deriv (by ring)
  have hq : HasDerivAt (fun f : ℝ => (0.6 * f) ^ 2) (0.72 * f) f :=
    (((hasDerivAt_id f).const_mul (0.6 : ℝ)).pow 2).congr_deriv (by norm_num; ring)
  refine div_sqrt_deriv (R := fun f => 16 / 27 + 0.6 * f) ?_ hp h
  have k := ((hp.const_mul (1 - 1.5 * β)).add_const (-1 + β * (3 + 16 / 27) / 2)).add
    ((hasDerivAt_const f (16 / 27 * β / 2)).div hp h.ne')
  exact ((hq.const_mul √2).mul k).congr_deriv (by simp only [Pi.add_apply, Pi.div_apply]; ring)

end KeplerHand.Ch9.LongCheck
