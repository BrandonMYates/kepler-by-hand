module

public import KeplerHand.VolSpoke.Defs

/-! Piece ENDS: the corners of the ranges (generated; last and short range). -/

@[expose] public section

set_option linter.unusedVariables false

namespace KeplerHand
namespace VolSpoke
namespace Ends

theorem last00 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0.026) :
    0.0046 ≤ Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2.463 2 2 2 dx dq 0 0 ∧
    4.422 * 0.0046 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2.463 2 2 2 dx dq 0 0
      + 2.422 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2.422 2.463 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.463 2.463 = (1/2) := by norm_num [Uu]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2.463 2.463 = (5066369/1000000) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.463 2 2.463 2 2 2 = (4066369/2000000) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.463 2 2.463 2 2 2 = (28261071155839/4000000000000) := by norm_num [EE]
  have v1 : Uu 2.422 2.463 2.463 = (1/2) := by norm_num [Uu]
  have v2 : Uu 2.422 2 2 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.422 2.463 2.463 = (574981/125000) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.422 2 2 = (2533479/1000000) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.463 2.422 2.463 2 2 2 = (3133327/2000000) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.463 2.422 2.463 2 2 2 = (13332399155839/4000000000000) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem last01 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0.026) :
    0.0046 ≤ Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2.726 2 2 2 dx dq 0 0 ∧
    4.422 * 0.0046 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2.726 2 2 2 dx dq 0 0
      + 2.422 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2.422 2.726 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.463 2.726 = (2635293/8000000) := by norm_num [Uu]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2.463 2.726 = (90117134804151/16000000000000) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.463 2 2.726 2 2 2 = (1899489/800000) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.463 2 2.726 2 2 2 = (7724977729239/1000000000000) := by norm_num [EE]
  have v1 : Uu 2.422 2.463 2.726 = (4501377/11732168) := by norm_num [Uu]
  have v2 : Uu 2.422 2 2 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.422 2.463 2.726 = (24416185123971/4692867200000) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.422 2 2 = (2533479/1000000) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.463 2.422 2.726 2 2 2 = (7631361/4000000) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.463 2.422 2.726 2 2 2 = (3992809729239/1000000000000) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem last10 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0.026) :
    0.0046 ≤ Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2.463 2 2 2 dx dq 0 0 ∧
    4.422 * 0.0046 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2.463 2 2 2 dx dq 0 0
      + 2.422 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2.422 2.463 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.651 2.463 = (620179/1000000) := by norm_num [Uu]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2.651 2.463 = (1372328257959/250000000000) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.651 2 2.463 2 2 2 = (909417/400000) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.651 2 2.463 2 2 2 = (30120125875431/4000000000000) := by norm_num [EE]
  have v1 : Uu 2.422 2.651 2.463 = (1706879/2933042) := by norm_num [Uu]
  have v2 : Uu 2.422 2 2 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.422 2.651 2.463 = (92412272871/18331512500) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.422 2 2 = (2533479/1000000) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.651 2.422 2.463 2 2 2 = (3614043/2000000) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.651 2.422 2.463 2 2 2 = (15191453875431/4000000000000) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem last11 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0.026) :
    0.0046 ≤ Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2.726 2 2 2 dx dq 0 0 ∧
    4.422 * 0.0046 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2.726 2 2 2 dx dq 0 0
      + 2.422 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2.422 2.726 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.651 2.726 = (143869/320000) := by norm_num [Uu]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2.651 2.726 = (159213416439/25600000000) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.651 2 2.726 2 2 2 = (10458877/4000000) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.651 2 2.726 2 2 2 = (7861723164031/1000000000000) := by norm_num [EE]
  have v1 : Uu 2.422 2.651 2.726 = (5462809/11732168) := by norm_num [Uu]
  have v2 : Uu 2.422 2 2 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.422 2.651 2.726 = (27012080366931/4692867200000) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.422 2 2 = (2533479/1000000) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.651 2.422 2.726 2 2 2 = (8592793/4000000) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.651 2.422 2.726 2 2 2 = (4129555164031/1000000000000) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short0000 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2 2 2 2 2 2 dx dq 0 0 ∧
    4.464 * (-0.0453) ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2 2 2 2 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2 2.464 2 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2 2 = (3) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2 2 2 2 2 2 = (1) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2 2 2 2 2 2 = (4) := by norm_num [EE]
  have v1 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2 2.464 2 2 2 2 = (7534/15625) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2 2.464 2 2 2 2 = (-2228/15625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short0001 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2 2 2 2 2 2.464 dx dq 0 0 ∧
    4.464 * (-0.0453) ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2 2 2 2 2 2.464 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2 2.464 2 2 2 2.464 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u2 : Uu 2 2.464 2 = (11858/15625) := by norm_num [Uu]
  have u3 : rr 2 2 2 = (3) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2.464 2 = (919801344/244140625) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2 2 2 2 2 2.464 = (23716/15625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2 2 2 2 2 2.464 = (94864/15625) := by norm_num [EE]
  have v1 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu]
  have v2 : Uu 2.464 2.464 2 = (31807/47432) := by norm_num [Uu]
  have v3 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2.464 2 = (79239/23716) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2 2.464 2 2 2 2.464 = (1) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2 2.464 2 2 2 2.464 = (30136/15625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short0010 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2 2 2 2.464 2 2 dx dq 0 0 ∧
    4.464 * (-0.0453) ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2 2 2 2.464 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2 2.464 2 2.464 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u2 : Uu 2 2 2.464 = (3767/15625) := by norm_num [Uu]
  have u3 : rr 2 2 2 = (3) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2.464 = (919801344/244140625) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2 2 2 2.464 2 2 = (23716/15625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2 2 2 2.464 2 2 = (94864/15625) := by norm_num [EE]
  have v1 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2.464 = (15625/47432) := by norm_num [Uu]
  have v3 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2.464 = (79239/23716) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2 2.464 2 2.464 2 2 = (1) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2 2.464 2 2.464 2 2 = (30136/15625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short0011 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2 2 2 2.464 2 2.464 dx dq 0 0 ∧
    4.464 * (-0.0453) ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2 2 2 2.464 2 2.464 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2 2.464 2 2.464 2 2.464 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u2 : Uu 2 2.464 2.464 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2 2 = (3) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2.464 2.464 = (79239/15625) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2 2 2 2.464 2 2.464 = (31807/15625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2 2 2 2.464 2 2.464 = (1726080376/244140625) := by norm_num [EE]
  have v1 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu]
  have v2 : Uu 2.464 2.464 2.464 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2.464 2.464 = (71148/15625) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2 2.464 2 2.464 2 2.464 = (23716/15625) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2 2.464 2 2.464 2 2.464 = (714705376/244140625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short0100 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2 2 2.464 2 2 2 dx dq 0 0 ∧
    4.464 * (-0.0453) ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2 2 2.464 2 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2 2.464 2.464 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2 2.464 = (3767/15625) := by norm_num [Uu]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2 2.464 = (919801344/244140625) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2 2 2.464 2 2 2 = (23716/15625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2 2 2.464 2 2 2 = (94864/15625) := by norm_num [EE]
  have v1 : Uu 2.464 2 2.464 = (15625/47432) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.464 2 2.464 = (79239/23716) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2 2.464 2.464 2 2 2 = (1) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2 2.464 2.464 2 2 2 = (30136/15625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short0101 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2 2 2.464 2 2 2.464 dx dq 0 0 ∧
    4.464 * (-0.0453) ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2 2 2.464 2 2 2.464 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2 2.464 2.464 2 2 2.464 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2 2.464 = (3767/15625) := by norm_num [Uu]
  have u2 : Uu 2 2.464 2 = (11858/15625) := by norm_num [Uu]
  have u3 : rr 2 2 2.464 = (919801344/244140625) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2.464 2 = (919801344/244140625) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2 2 2.464 2 2 2.464 = (431520094/244140625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2 2 2.464 2 2 2.464 = (127228/15625) := by norm_num [EE]
  have v1 : Uu 2.464 2 2.464 = (15625/47432) := by norm_num [Uu]
  have v2 : Uu 2.464 2.464 2 = (31807/47432) := by norm_num [Uu]
  have v3 : rr 2.464 2 2.464 = (79239/23716) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2.464 2 = (79239/23716) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2 2.464 2.464 2 2 2.464 = (31807/23716) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2 2.464 2.464 2 2 2.464 = (4) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short0110 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2 2 2.464 2.464 2 2 dx dq 0 0 ∧
    4.464 * (-0.0453) ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2 2 2.464 2.464 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2 2.464 2.464 2.464 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2 2.464 = (3767/15625) := by norm_num [Uu]
  have u2 : Uu 2 2 2.464 = (3767/15625) := by norm_num [Uu]
  have u3 : rr 2 2 2.464 = (919801344/244140625) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2.464 = (919801344/244140625) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2 2 2.464 2.464 2 2 = (562448656/244140625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2 2 2.464 2.464 2 2 = (2249794624/244140625) := by norm_num [EE]
  have v1 : Uu 2.464 2 2.464 = (15625/47432) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2.464 = (15625/47432) := by norm_num [Uu]
  have v3 : rr 2.464 2 2.464 = (79239/23716) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2.464 = (79239/23716) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2 2.464 2.464 2.464 2 2 = (627912937/370562500) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2 2.464 2.464 2.464 2 2 = (1238419624/244140625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short0111 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2 2 2.464 2.464 2 2.464 dx dq 0 0 ∧
    4.464 * (-0.0453) ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2 2 2.464 2.464 2 2.464 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2 2.464 2.464 2.464 2 2.464 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2 2.464 = (3767/15625) := by norm_num [Uu]
  have u2 : Uu 2 2.464 2.464 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2 2.464 = (919801344/244140625) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2.464 2.464 = (79239/15625) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2 2 2.464 2.464 2 2.464 = (39898/15625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2 2 2.464 2.464 2 2.464 = (159592/15625) := by norm_num [EE]
  have v1 : Uu 2.464 2 2.464 = (15625/47432) := by norm_num [Uu]
  have v2 : Uu 2.464 2.464 2.464 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.464 2 2.464 = (79239/23716) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2.464 2.464 = (71148/15625) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2 2.464 2.464 2.464 2 2.464 = (31807/15625) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2 2.464 2.464 2.464 2 2.464 = (94864/15625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short1000 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2 2 2 2 dx dq 0 0 ∧
    4.464 * 0.0909 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2 2 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2.464 2 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.464 2 = (11858/15625) := by norm_num [Uu]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2.464 2 = (919801344/244140625) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.464 2 2 2 2 2 = (23716/15625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.464 2 2 2 2 2 = (94864/15625) := by norm_num [EE]
  have v1 : Uu 2.464 2.464 2 = (31807/47432) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.464 2.464 2 = (79239/23716) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.464 2.464 2 2 2 2 = (1) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.464 2.464 2 2 2 2 = (30136/15625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short1001 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2 2 2 2.464 dx dq 0 0 ∧
    4.464 * 0.0909 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2 2 2 2.464 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2.464 2 2 2 2.464 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.464 2 = (11858/15625) := by norm_num [Uu]
  have u2 : Uu 2 2.464 2 = (11858/15625) := by norm_num [Uu]
  have u3 : rr 2 2.464 2 = (919801344/244140625) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2.464 2 = (919801344/244140625) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.464 2 2 2 2 2.464 = (562448656/244140625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.464 2 2 2 2 2.464 = (2249794624/244140625) := by norm_num [EE]
  have v1 : Uu 2.464 2.464 2 = (31807/47432) := by norm_num [Uu]
  have v2 : Uu 2.464 2.464 2 = (31807/47432) := by norm_num [Uu]
  have v3 : rr 2.464 2.464 2 = (79239/23716) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2.464 2 = (79239/23716) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.464 2.464 2 2 2 2.464 = (627912937/370562500) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.464 2.464 2 2 2 2.464 = (1238419624/244140625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short1010 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2 2.464 2 2 dx dq 0 0 ∧
    4.464 * 0.0909 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2 2.464 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2.464 2 2.464 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.464 2 = (11858/15625) := by norm_num [Uu]
  have u2 : Uu 2 2 2.464 = (3767/15625) := by norm_num [Uu]
  have u3 : rr 2 2.464 2 = (919801344/244140625) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2.464 = (919801344/244140625) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.464 2 2 2.464 2 2 = (431520094/244140625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.464 2 2 2.464 2 2 = (127228/15625) := by norm_num [EE]
  have v1 : Uu 2.464 2.464 2 = (31807/47432) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2.464 = (15625/47432) := by norm_num [Uu]
  have v3 : rr 2.464 2.464 2 = (79239/23716) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2.464 = (79239/23716) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.464 2.464 2 2.464 2 2 = (31807/23716) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.464 2.464 2 2.464 2 2 = (4) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short1011 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2 2.464 2 2.464 dx dq 0 0 ∧
    4.464 * 0.0909 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2 2.464 2 2.464 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2.464 2 2.464 2 2.464 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.464 2 = (11858/15625) := by norm_num [Uu]
  have u2 : Uu 2 2.464 2.464 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2.464 2 = (919801344/244140625) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2.464 2.464 = (79239/15625) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.464 2 2 2.464 2 2.464 = (39898/15625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.464 2 2 2.464 2 2.464 = (159592/15625) := by norm_num [EE]
  have v1 : Uu 2.464 2.464 2 = (31807/47432) := by norm_num [Uu]
  have v2 : Uu 2.464 2.464 2.464 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.464 2.464 2 = (79239/23716) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2.464 2.464 = (71148/15625) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.464 2.464 2 2.464 2 2.464 = (31807/15625) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.464 2.464 2 2.464 2 2.464 = (94864/15625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short1100 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2.464 2 2 2 dx dq 0 0 ∧
    4.464 * 0.0909 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2.464 2 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2.464 2.464 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.464 2.464 = (1/2) := by norm_num [Uu]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2.464 2.464 = (79239/15625) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.464 2 2.464 2 2 2 = (31807/15625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.464 2 2.464 2 2 2 = (1726080376/244140625) := by norm_num [EE]
  have v1 : Uu 2.464 2.464 2.464 = (1/2) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.464 2.464 2.464 = (71148/15625) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.464 2.464 2.464 2 2 2 = (23716/15625) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.464 2.464 2.464 2 2 2 = (714705376/244140625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short1101 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2.464 2 2 2.464 dx dq 0 0 ∧
    4.464 * 0.0909 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2.464 2 2 2.464 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2.464 2.464 2 2 2.464 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.464 2.464 = (1/2) := by norm_num [Uu]
  have u2 : Uu 2 2.464 2 = (11858/15625) := by norm_num [Uu]
  have u3 : rr 2 2.464 2.464 = (79239/15625) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2.464 2 = (919801344/244140625) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.464 2 2.464 2 2 2.464 = (39898/15625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.464 2 2.464 2 2 2.464 = (159592/15625) := by norm_num [EE]
  have v1 : Uu 2.464 2.464 2.464 = (1/2) := by norm_num [Uu]
  have v2 : Uu 2.464 2.464 2 = (31807/47432) := by norm_num [Uu]
  have v3 : rr 2.464 2.464 2.464 = (71148/15625) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2.464 2 = (79239/23716) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.464 2.464 2.464 2 2 2.464 = (31807/15625) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.464 2.464 2.464 2 2 2.464 = (94864/15625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short1110 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2.464 2.464 2 2 dx dq 0 0 ∧
    4.464 * 0.0909 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2.464 2.464 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2.464 2.464 2.464 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.464 2.464 = (1/2) := by norm_num [Uu]
  have u2 : Uu 2 2 2.464 = (3767/15625) := by norm_num [Uu]
  have u3 : rr 2 2.464 2.464 = (79239/15625) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2.464 = (919801344/244140625) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.464 2 2.464 2.464 2 2 = (39898/15625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.464 2 2.464 2.464 2 2 = (159592/15625) := by norm_num [EE]
  have v1 : Uu 2.464 2.464 2.464 = (1/2) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2.464 = (15625/47432) := by norm_num [Uu]
  have v3 : rr 2.464 2.464 2.464 = (71148/15625) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2.464 = (79239/23716) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.464 2.464 2.464 2.464 2 2 = (31807/15625) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.464 2.464 2.464 2.464 2 2 = (94864/15625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem short1111 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.206 ≤ Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2.464 2.464 2 2.464 dx dq 0 0 ∧
    4.464 * 0.0909 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2 2.464 2.464 2 2.464 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.464 2.464 2.464 2.464 2 2.464 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.464 2.464 = (1/2) := by norm_num [Uu]
  have u2 : Uu 2 2.464 2.464 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2.464 2.464 = (79239/15625) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2.464 2.464 = (79239/15625) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.464 2 2.464 2.464 2 2.464 = (47989/15625) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.464 2 2.464 2.464 2 2.464 = (191956/15625) := by norm_num [EE]
  have v1 : Uu 2.464 2.464 2.464 = (1/2) := by norm_num [Uu]
  have v2 : Uu 2.464 2.464 2.464 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.464 2.464 2.464 = (71148/15625) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2.464 2.464 = (71148/15625) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.464 2.464 2.464 2.464 2 2.464 = (39898/15625) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.464 2.464 2.464 2.464 2 2.464 = (127228/15625) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

end Ends
end VolSpoke
end KeplerHand
