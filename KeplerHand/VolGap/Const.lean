module

public import KeplerHand.VolGap.Concave
public import KeplerHand.Numerics.Tactic

/-! Chapter 23, Section 2: the constants, and cells of types 1 and 2. -/

@[expose] public section

namespace KeplerHand.Vol
open Real

theorem kb : KB := by
  constructor <;> num_bound

theorem gapOne : GapOne := by unfold GapOne; num_bound

theorem gapTwo : GapTwo := by
  have hk := kb
  have hw := sqrt_nonneg 2
  have hw2 : √2 ^ 2 = 2 := by norm_num
  have hwl : 1.41421356 < √2 := by num_bound
  have hwu : √2 < 1.41421357 := by num_bound
  -- both pieces are concave polynomials: `x(2-x²)/3` lies above its chords
  have key : ∀ a b x : ℝ, 1 ≤ a → a ≤ x → x ≤ b → 
      (b - a) * (x * (2 - x ^ 2)) ≥ (b - x) * (a * (2 - a ^ 2)) + (x - a) * (b * (2 - b ^ 2)) := by
    intro a b x ha h1 h2
    have : (b - a) * (x * (2 - x ^ 2)) - ((b - x) * (a * (2 - a ^ 2)) + (x - a) * (b * (2 - b ^ 2)))
        = (b - a) * (x - a) * (b - x) * (a + b + x) := by ring
    have h3 : 0 ≤ (b - a) * (x - a) * (b - x) * (a + b + x) := by
      have := sub_nonneg.2 h1; have := sub_nonneg.2 h2; have : 0 ≤ b - a := by linarith
      have : 0 ≤ a + b + x := by linarith
      positivity
    linarith
  have e1 : ∀ x : ℝ, x / √2 = x * √2 / 2 := fun x => by
    rw [div_eq_div_iff (by positivity) (by norm_num)]; linear_combination (-x) * hw2
  -- chord estimate for `scoreTwo`, `L` being affine on `[a,b]`
  have chord : ∀ a b x c : ℝ, 1 ≤ a → a ≤ x → x ≤ b → a < b →
      (∃ s t : ℝ, Lfun a = s * a + t ∧ Lfun b = s * b + t ∧ Lfun x = s * x + t) →
      c ≤ scoreTwo a → c ≤ scoreTwo b → c ≤ scoreTwo x := by
    rintro a b x c ha h1 h2 hab ⟨s, t, La, Lb, Lx⟩ hca hcb
    have hk := key a b x ha h1 h2
    unfold scoreTwo at *
    rw [La] at hca; rw [Lb] at hcb; rw [Lx]
    rw [e1] at *
    have h3 := mul_le_mul_of_nonneg_left hca (sub_nonneg.2 h2)
    have h4 := mul_le_mul_of_nonneg_left hcb (sub_nonneg.2 h1)
    have hb : 0 < b - a := sub_pos.2 hab
    refine le_of_mul_le_mul_left ?_ hb
    nlinarith
  have L1 : ∀ x : ℝ, x ≤ 1.26 → Lfun x = (-1 / 0.26) * x + 1.26 / 0.26 := fun x hx => by
    unfold Lfun; rw [max_eq_left (div_nonneg (by linarith) (by norm_num))]; ring
  have L2 : ∀ x : ℝ, 1.26 ≤ x → Lfun x = 0 * x + 0 := fun x hx => by
    unfold Lfun; rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]; ring
  have v1 : 0 ≤ scoreTwo 1 := by num_bound
  have v2 : 0.011 ≤ scoreTwo 1.26 := by num_bound
  have vw : 0 ≤ scoreTwo √2 := by
    unfold scoreTwo
    rw [L2 _ (by linarith), hw2, div_self (by positivity)]; norm_num
  have vl : 0.011 ≤ scoreTwo 1.2315 := by num_bound
  have vu : 0.011 ≤ scoreTwo 1.3254 := by num_bound
  intro x hx1 hx2
  refine ⟨?_, ?_⟩
  · rcases le_total x 1.26 with h | h
    · exact chord 1 1.26 x 0 le_rfl hx1 h (by norm_num)
        ⟨_, _, L1 _ (by norm_num), L1 _ le_rfl, L1 _ h⟩ v1 (by linarith)
    · exact chord 1.26 √2 x 0 (by norm_num) h hx2 (by linarith)
        ⟨_, _, L2 _ le_rfl, L2 _ (by linarith), L2 _ h⟩ (by linarith) vw
  · rintro ⟨h1, h2⟩
    rcases le_total x 1.26 with h | h
    · have := chord 1.2315 1.26 x 0.011 (by norm_num) (by linarith) h (by norm_num)
        ⟨_, _, L1 _ (by norm_num), L1 _ le_rfl, L1 _ h⟩ vl v2
      linarith
    · have := chord 1.26 1.3254 x 0.011 (by norm_num) h h2 (by norm_num)
        ⟨_, _, L2 _ le_rfl, L2 _ (by norm_num), L2 _ h⟩ v2 vu
      linarith

end KeplerHand.Vol
