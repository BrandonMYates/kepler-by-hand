module

public import KeplerHand.CircleCube
public import KeplerHand.Ch2Switch

/-! Chapter 2, Section 3: two contacts suffice. -/

@[expose] public section

open Real
namespace KeplerHand.Ch2A
open Ch2
open Lab

private theorem ct_comm (b c : ℝ) : ct b c = ct c b := by
  unfold ct contact
  rw [show (1 + c) ^ 2 + (1 + b) ^ 2 = (1 + b) ^ 2 + (1 + c) ^ 2 by ring,
    show 2 * (1 + c) * (1 + b) = 2 * (1 + b) * (1 + c) by ring]

/-- the elementary bounds of Section 1 -/
private theorem ct_le {b c : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    ct b c ≤ 0.63 + 0.216 * b ∧ ct b c ≤ 0.5 + 0.5 * (b + c) ∧ 0.5 ≤ ct b c := by
  have d : 0 < 2 * (1 + b) * (1 + c) := by positivity
  have e : ct b c = ((1 + b) ^ 2 + (1 + c) ^ 2 - 1) / (2 * (1 + b) * (1 + c)) := rfl
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ d]
    norm_num at b1 c1 ⊢
    nlinarith [mul_nonneg b0 c0, mul_nonneg b0 (sub_nonneg.2 b1), mul_nonneg c0 (sub_nonneg.2 c1),
      mul_nonneg b0 (sub_nonneg.2 c1), mul_nonneg (mul_nonneg b0 (sub_nonneg.2 b1)) c0,
      mul_nonneg (mul_nonneg b0 (sub_nonneg.2 b1)) (sub_nonneg.2 c1)]
  · rw [div_le_iff₀ d]
    nlinarith [mul_nonneg b0 c0, mul_nonneg (mul_nonneg b0 c0) b0, mul_nonneg (mul_nonneg b0 c0) c0]
  · rw [le_div_iff₀ d]; nlinarith [mul_nonneg b0 c0, sq_nonneg (b - c)]

/-- the two labels of one edge -/
def EdgeOK (l m : Lab) : Prop :=
  (l ≠ F ∧ m ≠ F) ∨ (l = F ∧ m = L) ∨ (l = L ∧ m = F)

private theorem lam_comm {l m : Lab} (h : EdgeOK l m) (b c : ℝ) : lam l m b c = lam m l c b := by
  cases l <;> cases m <;> simp [EdgeOK] at h <;> simp only [lam, W] <;>
    ring_nf

/-- what the reduction needs to know about one edge -/
theorem edge_facts {l m : Lab} (h : EdgeOK l m) {b c : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.26)
    (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    2 ≤ W l b + W m c ∧ 1.77 ≤ lam l m b c ∧ lam l m b c ≤ 2.251 ∧
      lam l m b c * (1 + 0.34) ^ (1/3 : ℝ) ≤ W l b + W m c ∧
      W l b + W m c ≤ lam l m b c * (1 + ct b c) ^ (1/3 : ℝ) := by
  have main {l m : Lab} {b c : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26)
      (o : (l = L ∧ m = L) ∨ (l = H ∧ m = L) ∨ (l = H ∧ m = H) ∨ (l = F ∧ m = L)) :
      2 ≤ W l b + W m c ∧ 1.77 ≤ lam l m b c ∧ lam l m b c ≤ 2.251 ∧
      lam l m b c * (1 + 0.34) ^ (1/3 : ℝ) ≤ W l b + W m c ∧
      W l b + W m c ≤ lam l m b c * (1 + ct b c) ^ (1/3 : ℝ) := by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := switchBounds l m b c o b0 b1 c0 c1
    have l0 : 0 < lam l m b c := by linarith
    have ct0 := (ct_le b0 b1 c0 c1).2.2
    refine ⟨h1, h2, h3, le_of_cube (by linarith) ?_, le_of_cube (by positivity) ?_⟩
    · rw [mul_pow, cube_root_cube (by norm_num)]
      rw [TE, lt_sub_iff_add_lt, div_pow, lt_div_iff₀ (by positivity)] at h4
      linarith
    · rw [mul_pow, cube_root_cube (by linarith)]
      rw [TE, sub_lt_iff_lt_add, div_pow, div_lt_iff₀ (by positivity)] at h5
      linarith
  by_cases o : (l = L ∧ m = L) ∨ (l = H ∧ m = L) ∨ (l = H ∧ m = H) ∨ (l = F ∧ m = L)
  · exact main b0 b1 c0 c1 o
  · have o' : (m = L ∧ l = L) ∨ (m = H ∧ l = L) ∨ (m = H ∧ l = H) ∨ (m = F ∧ l = L) := by
      revert h o; unfold EdgeOK; cases l <;> cases m <;> simp
    rw [lam_comm h, ct_comm b c, add_comm (W l b)]
    exact main c0 c1 b0 b1 o'

/-- the edge coefficient vanishes at contact -/
theorem Cedge_contact {l m : Lab} (h : EdgeOK l m) {b c : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.26)
    (c0 : 0 ≤ c) (c1 : c ≤ 0.26) : Cedge l m b c (ct b c) = 0 :=
  max_eq_right (by linarith [(edge_facts h b0 b1 c0 c1).2.2.2.2])

theorem allowed_edges {l₁ l₂ l₃ : Lab} (h : Allowed l₁ l₂ l₃) :
    EdgeOK l₂ l₃ ∧ EdgeOK l₃ l₁ ∧ EdgeOK l₁ l₂ := by
  revert h; unfold Allowed EdgeOK; cases l₁ <;> cases l₂ <;> cases l₃ <;> simp

private theorem R_eq (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) : R l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ =
    ((cubeEdge (W l₂ u₂ + W l₃ u₃) (lam l₂ l₃ u₂ u₃) t₁ * sgnAng t₁ t₂ t₃ + 0) +
     (cubeEdge (W l₃ u₃ + W l₁ u₁) (lam l₃ l₁ u₃ u₁) t₂ * sgnAng t₂ t₃ t₁ + 0) +
     (cubeEdge (W l₁ u₁ + W l₂ u₂) (lam l₁ l₂ u₁ u₂) t₃ * sgnAng t₃ t₁ t₂ + 0)) +
    (price l₁ l₂ l₃ * u₁ + price l₂ l₃ l₁ * u₂ + price l₃ l₁ l₂ * u₃
      - (W l₁ u₁ + W l₂ u₂ + W l₃ u₃) * Astar) := by
  have := sum_weights (W l₁ u₁) (W l₂ u₂) (W l₃ u₃) t₁ t₂ t₃
  unfold R term Cedge cubeEdge
  linear_combination this

theorem _root_.KeplerHand.Ch2.twoContacts : TwoContacts := by
  intro l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ A ⟨a0, a1, b0, b1, c0, c1, s⟩ _ _ _ T1 T2 T3 HG
  obtain ⟨e1, e2, e3⟩ := allowed_edges A
  obtain ⟨p1, p2, p3, p4, -⟩ := edge_facts e1 b0 b1 c0 c1
  obtain ⟨q1, q2, q3, q4, -⟩ := edge_facts e2 c0 c1 a0 a1
  obtain ⟨r1, r2, r3, r4, -⟩ := edge_facts e3 a0 a1 b0 b1
  obtain ⟨x1, x2, x3⟩ := ct_le b0 b1 c0 c1
  obtain ⟨y1, y2, y3⟩ := ct_le c0 c1 a0 a1
  obtain ⟨z1, z2, z3⟩ := ct_le a0 a1 b0 b1
  have x1' := (ct_le c0 c1 b0 b1).1
  have y1' := (ct_le a0 a1 c0 c1).1
  have z1' := (ct_le b0 b1 a0 a1).1
  rw [ct_comm] at x1' y1' z1'
  norm_num at a1 b1 c1 s x1 x2 x3 y1 y2 y3 z1 z2 z3 x1' y1' z1'
  have m1 : ct u₂ u₃ ≤ 0.6862 := by norm_num; linarith
  have g1 : ct u₃ u₁ + ct u₁ u₂ - 1 ≤ 0.34 := by norm_num; linarith
  have g2 : ct u₁ u₂ + ct u₂ u₃ - 1 ≤ 0.34 := by norm_num; linarith
  have g3 : ct u₂ u₃ + ct u₃ u₁ - 1 ≤ 0.34 := by norm_num; linarith
  have cap {b c : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 13/50) (c0 : 0 ≤ c) (c1 : c ≤ 13/50) :
      ct b c ≤ 0.686 := by
    have d : 0 < 2 * (1 + b) * (1 + c) := by positivity
    rw [show ct b c = ((1 + b) ^ 2 + (1 + c) ^ 2 - 1) / (2 * (1 + b) * (1 + c)) from rfl,
      div_le_iff₀ d]
    norm_num
    nlinarith [mul_nonneg b0 c0, mul_nonneg b0 (sub_nonneg.2 b1), mul_nonneg c0 (sub_nonneg.2 c1),
      mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c1)]
  have M1 := cap b0 b1 c0 c1
  have M2 := cap c0 c1 a0 a1
  have M3 := cap a0 a1 b0 b1
  norm_num at M1 M2 M3 g1 g2 g3
  obtain ⟨s₁, s₂, s₃, d1, d2, d3, S1, S2, S3, SG, two, le⟩ :=
    two_contacts_exists 0.63 (ct u₂ u₃) (ct u₃ u₁) (ct u₁ u₂) _ _ _
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (by norm_num) (by norm_num)
      (continuous_cubeEdge (W l₂ u₂ + W l₃ u₃) (lam l₂ l₃ u₂ u₃))
      (continuous_cubeEdge (W l₃ u₃ + W l₁ u₁) (lam l₃ l₁ u₃ u₁))
      (continuous_cubeEdge (W l₁ u₁ + W l₂ u₂) (lam l₁ l₂ u₁ u₂))
      continuous_const continuous_const continuous_const
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (pairCurv_cube (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
        p1 q1 p2 p3 q2 q3 p4 q4 (by norm_num; linarith) (by norm_num; linarith))
      (pairCurv_cube (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
        q1 r1 q2 q3 r2 r3 q4 r4 (by norm_num; linarith) (by norm_num; linarith))
      (pairCurv_cube (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
        r1 p1 r2 r3 p2 p3 r4 p4 (by norm_num; linarith) (by norm_num; linarith))
      t₁ t₂ t₃ T1 T2 T3 HG
  refine ⟨s₁, s₂, s₃, d1, d2, d3, S1, S2, S3, SG, by tauto, ?_⟩
  rw [R_eq, R_eq]
  linarith only [le]

end KeplerHand.Ch2A
