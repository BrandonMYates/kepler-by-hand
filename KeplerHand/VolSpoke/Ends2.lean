module

public import KeplerHand.VolSpoke.Defs

/-! Piece ENDS: the corners of the ranges (generated; general range). -/

@[expose] public section

set_option linter.unusedVariables false

namespace KeplerHand
namespace VolSpoke
namespace Ends

theorem gen0000 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.024 + 0.044 * (2 ^ 2 + 2 ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2 2 2 2 dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2 ^ 2 + 2 ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2 2 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2.464 2 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.463 2 = (6066369/8000000) := by norm_num [Uu]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2.463 2 = (60261071155839/16000000000000) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.463 2 2 2 2 2 = (6066369/4000000) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.463 2 2 2 2 2 = (6066369/1000000) := by norm_num [EE]
  have v1 : Uu 2.464 2.463 2 = (8137665/12142592) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.464 2.463 2 = (81101295724671/24285184000000) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.463 2.464 2 2 2 2 = (3995073/4000000) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.463 2.464 2 2 2 2 = (1923777/1000000) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem gen0010 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.024 + 0.044 * (2.726 ^ 2 + 2 ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2 2.726 2 2 dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2.726 ^ 2 + 2 ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2 2.726 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2.464 2 2.726 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.463 2 = (6066369/8000000) := by norm_num [Uu]
  have u2 : Uu 2 2 2.726 = (142231/2000000) := by norm_num [Uu]
  have u3 : rr 2 2.463 2 = (60261071155839/16000000000000) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2.726 = (3979770342639/1000000000000) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.463 2 2 2.726 2 2 = (7724977729239/4000000000000) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.463 2 2 2.726 2 2 = (1899489/200000) := by norm_num [EE]
  have v1 : Uu 2.464 2.463 2 = (8137665/12142592) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2.726 = (5455/25088) := by norm_num [Uu]
  have v3 : rr 2.464 2.463 2 = (81101295724671/24285184000000) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2.726 = (1863015999/501760000) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.463 2.464 2 2.726 2 2 = (15701024643/10035200000) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.463 2.464 2 2.726 2 2 = (5354853/1000000) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem gen0001 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.024 + 0.044 * (2 ^ 2 + s ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2 2 2 s dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2 ^ 2 + s ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2 2 2 s dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2.464 2 2 2 s dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 2.463 2 = (6066369/8000000) := by norm_num [Uu, hs]
  have u2 : Uu 2 s 2 = (1) := by norm_num [Uu, hs]
  have u3 : rr 2 2.463 2 = (60261071155839/16000000000000) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 s 2 = (4) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh 2.463 2 2 2 2 s = (6066369/2000000) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE 2.463 2 2 2 2 s = (6066369/500000) := by norm_num [EE, hs]
  have v1 : Uu 2.464 2.463 2 = (8137665/12142592) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 s 2 = (39341/47432) := by norm_num [Uu, hs]
  have v3 : rr 2.464 2.463 2 = (81101295724671/24285184000000) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 s 2 = (1416785719/370562500) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh 2.463 2.464 2 2 2 s = (221898166893/94864000000) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE 2.463 2.464 2 2 2 s = (3995073/500000) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen0011 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.024 + 0.044 * (2.726 ^ 2 + s ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2 2.726 2 s dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2.726 ^ 2 + s ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2 2.726 2 s dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2.464 2 2.726 2 s dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 2.463 2 = (6066369/8000000) := by norm_num [Uu, hs]
  have u2 : Uu 2 s 2.726 = (1142231/2000000) := by norm_num [Uu, hs]
  have u3 : rr 2 2.463 2 = (60261071155839/16000000000000) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 s 2.726 = (6695308342639/1000000000000) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh 2.463 2 2 2.726 2 s = (13791346729239/4000000000000) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE 2.463 2 2 2.726 2 s = (6066369/500000) := by norm_num [EE, hs]
  have v1 : Uu 2.464 2.463 2 = (8137665/12142592) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 s 2.726 = (1660055/3035648) := by norm_num [Uu, hs]
  have v3 : rr 2.464 2.463 2 = (81101295724671/24285184000000) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 s 2.726 = (375472375879/60712960000) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh 2.463 2.464 2 2.726 2 s = (3527356981803/1214259200000) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE 2.463 2.464 2 2.726 2 s = (3995073/500000) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen0100 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.024 + 0.044 * (2 ^ 2 + 2 ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2.464 2 2 2 dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2 ^ 2 + 2 ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2.464 2 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2.464 2.464 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.463 2.464 = (3995073/8000000) := by norm_num [Uu]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2.463 2.464 = (81101295724671/16000000000000) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.463 2 2.464 2 2 2 = (1627533/800000) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.463 2 2.464 2 2 2 = (55216012023/7812500000) := by norm_num [EE]
  have v1 : Uu 2.464 2.463 2.464 = (6066369/12142592) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.464 2.463 2.464 = (22104410906547/4857036800000) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.463 2.464 2.464 2 2 2 = (6066369/4000000) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.463 2.464 2.464 2 2 2 = (22852012023/7812500000) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem gen0110 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.024 + 0.044 * (2.726 ^ 2 + 2 ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2.464 2.726 2 2 dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2.726 ^ 2 + 2 ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2.464 2.726 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2.464 2.464 2.726 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.463 2.464 = (3995073/8000000) := by norm_num [Uu]
  have u2 : Uu 2 2 2.726 = (142231/2000000) := by norm_num [Uu]
  have u3 : rr 2 2.463 2.464 = (81101295724671/16000000000000) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2.726 = (3979770342639/1000000000000) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.463 2 2.464 2.726 2 2 = (11572967227863/4000000000000) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.463 2 2.464 2.726 2 2 = (95901711231/7812500000) := by norm_num [EE]
  have v1 : Uu 2.464 2.463 2.464 = (6066369/12142592) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2.726 = (5455/25088) := by norm_num [Uu]
  have v3 : rr 2.464 2.463 2.464 = (22104410906547/4857036800000) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2.726 = (1863015999/501760000) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.463 2.464 2.464 2.726 2 2 = (119170877583/50176000000) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.463 2.464 2.464 2.726 2 2 = (63537711231/7812500000) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem gen0101 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.024 + 0.044 * (2 ^ 2 + s ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2.464 2 2 s dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2 ^ 2 + s ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2.464 2 2 s dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2.464 2.464 2 2 s dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 2.463 2.464 = (3995073/8000000) := by norm_num [Uu, hs]
  have u2 : Uu 2 s 2 = (1) := by norm_num [Uu, hs]
  have u3 : rr 2 2.463 2.464 = (81101295724671/16000000000000) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 s 2 = (4) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh 2.463 2 2.464 2 2 s = (6066369/2000000) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE 2.463 2 2.464 2 2 s = (205219039671/15625000000) := by norm_num [EE, hs]
  have v1 : Uu 2.464 2.463 2.464 = (6066369/12142592) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 s 2 = (39341/47432) := by norm_num [Uu, hs]
  have v3 : rr 2.464 2.463 2.464 = (22104410906547/4857036800000) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 s 2 = (1416785719/370562500) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh 2.463 2.464 2.464 2 2 s = (238657022829/94864000000) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE 2.463 2.464 2.464 2 2 s = (140491039671/15625000000) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen0111 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.024 + 0.044 * (2.726 ^ 2 + s ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2.464 2.726 2 s dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2.726 ^ 2 + s ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2 2.464 2.726 2 s dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.463 2.464 2.464 2.726 2 s dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 2.463 2.464 = (3995073/8000000) := by norm_num [Uu, hs]
  have u2 : Uu 2 s 2.726 = (1142231/2000000) := by norm_num [Uu, hs]
  have u3 : rr 2 2.463 2.464 = (81101295724671/16000000000000) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 s 2.726 = (6695308342639/1000000000000) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh 2.463 2 2.464 2.726 2 s = (15568040227863/4000000000000) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE 2.463 2 2.464 2.726 2 s = (232979875587/15625000000) := by norm_num [EE, hs]
  have v1 : Uu 2.464 2.463 2.464 = (6066369/12142592) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 s 2.726 = (1660055/3035648) := by norm_num [Uu, hs]
  have v3 : rr 2.464 2.463 2.464 = (22104410906547/4857036800000) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 s 2.726 = (375472375879/60712960000) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh 2.463 2.464 2.464 2.726 2 s = (20486045187543/6071296000000) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE 2.463 2.464 2.464 2.726 2 s = (168251875587/15625000000) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen1000 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.024 + 0.044 * (2 ^ 2 + 2 ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2 2 2 2 dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2 ^ 2 + 2 ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2 2 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2.464 2 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.651 2 = (7027801/8000000) := by norm_num [Uu]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2.651 2 = (63054829104399/16000000000000) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.651 2 2 2 2 2 = (7027801/4000000) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.651 2 2 2 2 2 = (7027801/1000000) := by norm_num [EE]
  have v1 : Uu 2.464 2.651 2 = (1299871/1734656) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.464 2.651 2 = (71737040151/19824640000) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.651 2.464 2 2 2 2 = (991301/800000) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.651 2.464 2 2 2 2 = (2885209/1000000) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem gen1010 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.024 + 0.044 * (2.726 ^ 2 + 2 ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2 2.726 2 2 dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2.726 ^ 2 + 2 ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2 2.726 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2.464 2 2.726 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.651 2 = (7027801/8000000) := by norm_num [Uu]
  have u2 : Uu 2 2 2.726 = (142231/2000000) := by norm_num [Uu]
  have u3 : rr 2 2.651 2 = (63054829104399/16000000000000) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2.726 = (3979770342639/1000000000000) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.651 2 2 2.726 2 2 = (7861723164031/4000000000000) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.651 2 2 2.726 2 2 = (10458877/1000000) := by norm_num [EE]
  have v1 : Uu 2.464 2.651 2 = (1299871/1734656) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2.726 = (5455/25088) := by norm_num [Uu]
  have v3 : rr 2.464 2.651 2 = (71737040151/19824640000) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2.726 = (1863015999/501760000) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.651 2.464 2 2.726 2 2 = (478569913/286720000) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.651 2.464 2 2.726 2 2 = (1263257/200000) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem gen1001 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.024 + 0.044 * (2 ^ 2 + s ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2 2 2 s dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2 ^ 2 + s ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2 2 2 s dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2.464 2 2 2 s dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 2.651 2 = (7027801/8000000) := by norm_num [Uu, hs]
  have u2 : Uu 2 s 2 = (1) := by norm_num [Uu, hs]
  have u3 : rr 2 2.651 2 = (63054829104399/16000000000000) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 s 2 = (4) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh 2.651 2 2 2 2 s = (7027801/2000000) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE 2.651 2 2 2 2 s = (7027801/500000) := by norm_num [EE, hs]
  have v1 : Uu 2.464 2.651 2 = (1299871/1734656) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 s 2 = (39341/47432) := by norm_num [Uu, hs]
  have v3 : rr 2.464 2.651 2 = (71737040151/19824640000) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 s 2 = (1416785719/370562500) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh 2.651 2.464 2 2 2 s = (7420624663/2710400000) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE 2.651 2.464 2 2 2 s = (991301/100000) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen1011 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.024 + 0.044 * (2.726 ^ 2 + s ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2 2.726 2 s dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2.726 ^ 2 + s ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2 2.726 2 s dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2.464 2 2.726 2 s dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 2.651 2 = (7027801/8000000) := by norm_num [Uu, hs]
  have u2 : Uu 2 s 2.726 = (1142231/2000000) := by norm_num [Uu, hs]
  have u3 : rr 2 2.651 2 = (63054829104399/16000000000000) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 s 2.726 = (6695308342639/1000000000000) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh 2.651 2 2 2.726 2 s = (14889524164031/4000000000000) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE 2.651 2 2 2.726 2 s = (7027801/500000) := by norm_num [EE, hs]
  have v1 : Uu 2.464 2.651 2 = (1299871/1734656) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 s 2.726 = (1660055/3035648) := by norm_num [Uu, hs]
  have v3 : rr 2.464 2.651 2 = (71737040151/19824640000) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 s 2.726 = (375472375879/60712960000) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh 2.651 2.464 2 2.726 2 s = (109901799473/34693120000) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE 2.651 2.464 2 2.726 2 s = (991301/100000) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen1100 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.024 + 0.044 * (2 ^ 2 + 2 ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2.464 2 2 2 dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2 ^ 2 + 2 ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2.464 2 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2.464 2.464 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.651 2.464 = (991301/1600000) := by norm_num [Uu]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu]
  have u3 : rr 2 2.651 2.464 = (3515114967399/640000000000) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.651 2 2.464 2 2 2 = (9099097/4000000) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.651 2 2.464 2 2 2 = (58837726367/7812500000) := by norm_num [EE]
  have v1 : Uu 2.464 2.651 2.464 = (58081/100352) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu]
  have v3 : rr 2.464 2.651 2.464 = (1002326062023/200704000000) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.651 2.464 2.464 2 2 2 = (7027801/4000000) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.651 2.464 2.464 2 2 2 = (26473726367/7812500000) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem gen1110 {α f₁ f₂ dx dq : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) :
    0.024 + 0.044 * (2.726 ^ 2 + 2 ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2.464 2.726 2 2 dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2.726 ^ 2 + 2 ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2.464 2.726 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2.464 2.464 2.726 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have u1 : Uu 2 2.651 2.464 = (991301/1600000) := by norm_num [Uu]
  have u2 : Uu 2 2 2.726 = (142231/2000000) := by norm_num [Uu]
  have u3 : rr 2 2.651 2.464 = (3515114967399/640000000000) := by unfold rr; rw [u1]; norm_num
  have u4 : rr 2 2 2.726 = (3979770342639/1000000000000) := by unfold rr; rw [u2]; norm_num
  have u5 : hh 2.651 2 2.464 2.726 2 2 = (2341942532531/800000000000) := by unfold hh; simp only [u1, u2]; norm_num
  have u6 : EE 2.651 2 2.464 2.726 2 2 = (3980937023/312500000) := by norm_num [EE]
  have v1 : Uu 2.464 2.651 2.464 = (58081/100352) := by norm_num [Uu]
  have v2 : Uu 2.464 2 2.726 = (5455/25088) := by norm_num [Uu]
  have v3 : rr 2.464 2.651 2.464 = (1002326062023/200704000000) := by unfold rr; rw [v1]; norm_num
  have v4 : rr 2.464 2 2.726 = (1863015999/501760000) := by unfold rr; rw [v2]; norm_num
  have v5 : hh 2.651 2.464 2.464 2.726 2 2 = (124415489143/50176000000) := by unfold hh; simp only [v1, v2]; norm_num
  have v6 : EE 2.651 2.464 2.464 2.726 2 2 = (2686377023/312500000) := by norm_num [EE]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6]
    linarith

theorem gen1101 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.024 + 0.044 * (2 ^ 2 + s ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2.464 2 2 s dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2 ^ 2 + s ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2.464 2 2 s dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2.464 2.464 2 2 s dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 2.651 2.464 = (991301/1600000) := by norm_num [Uu, hs]
  have u2 : Uu 2 s 2 = (1) := by norm_num [Uu, hs]
  have u3 : rr 2 2.651 2.464 = (3515114967399/640000000000) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 s 2 = (4) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh 2.651 2 2.464 2 2 s = (7027801/2000000) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE 2.651 2 2.464 2 2 s = (227484843359/15625000000) := by norm_num [EE, hs]
  have v1 : Uu 2.464 2.651 2.464 = (58081/100352) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 s 2 = (39341/47432) := by norm_num [Uu, hs]
  have v3 : rr 2.464 2.651 2.464 = (1002326062023/200704000000) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 s 2 = (1416785719/370562500) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh 2.651 2.464 2.464 2 2 s = (2284964621/784000000) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE 2.651 2.464 2.464 2 2 s = (162756843359/15625000000) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen1111 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0664)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.024 + 0.044 * (2.726 ^ 2 + s ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2.464 2.726 2 s dx dq 0 0 ∧
    4.464 * (0.024 + 0.044 * (2.726 ^ 2 + s ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2 2.464 2.726 2 s dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) 2.651 2.464 2.464 2.726 2 s dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 2.651 2.464 = (991301/1600000) := by norm_num [Uu, hs]
  have u2 : Uu 2 s 2.726 = (1142231/2000000) := by norm_num [Uu, hs]
  have u3 : rr 2 2.651 2.464 = (3515114967399/640000000000) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 s 2.726 = (6695308342639/1000000000000) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh 2.651 2 2.464 2.726 2 s = (3333243532531/800000000000) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE 2.651 2 2.464 2.726 2 s = (10209827171/625000000) := by norm_num [EE, hs]
  have v1 : Uu 2.464 2.651 2.464 = (58081/100352) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 s 2.726 = (1660055/3035648) := by norm_num [Uu, hs]
  have v3 : rr 2.464 2.651 2.464 = (1002326062023/200704000000) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 s 2.726 = (375472375879/60712960000) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh 2.651 2.464 2.464 2.726 2 s = (182496489143/50176000000) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE 2.651 2.464 2.464 2.726 2 s = (7620707171/625000000) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen2000 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0385)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.015 + 0.044 * (2 ^ 2 + 2 ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) s 2 2 2 2 2 dx dq 0 0 ∧
    4.464 * (0.015 + 0.044 * (2 ^ 2 + 2 ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) s 2 2 2 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) s 2.464 2 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 s 2 = (1) := by norm_num [Uu, hs]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu, hs]
  have u3 : rr 2 s 2 = (4) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh s 2 2 2 2 2 = (2) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE s 2 2 2 2 2 = (8) := by norm_num [EE, hs]
  have v1 : Uu 2.464 s 2 = (39341/47432) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu, hs]
  have v3 : rr 2.464 s 2 = (1416785719/370562500) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh s 2.464 2 2 2 2 = (23159/15625) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE s 2.464 2 2 2 2 = (60272/15625) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen2010 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0385)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.015 + 0.044 * (2.726 ^ 2 + 2 ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) s 2 2 2.726 2 2 dx dq 0 0 ∧
    4.464 * (0.015 + 0.044 * (2.726 ^ 2 + 2 ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) s 2 2 2.726 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) s 2.464 2 2.726 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 s 2 = (1) := by norm_num [Uu, hs]
  have u2 : Uu 2 2 2.726 = (142231/2000000) := by norm_num [Uu, hs]
  have u3 : rr 2 s 2 = (4) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 2 2.726 = (3979770342639/1000000000000) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh s 2 2 2.726 2 2 = (2) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE s 2 2 2.726 2 2 = (2857769/250000) := by norm_num [EE, hs]
  have v1 : Uu 2.464 s 2 = (39341/47432) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 2 2.726 = (5455/25088) := by norm_num [Uu, hs]
  have v3 : rr 2.464 s 2 = (1416785719/370562500) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 2 2.726 = (1863015999/501760000) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh s 2.464 2 2.726 2 2 = (69572719/39200000) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE s 2.464 2 2.726 2 2 = (1822121/250000) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen2001 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0385)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.015 + 0.044 * (2 ^ 2 + s ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) s 2 2 2 2 s dx dq 0 0 ∧
    4.464 * (0.015 + 0.044 * (2 ^ 2 + s ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) s 2 2 2 2 s dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) s 2.464 2 2 2 s dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 s 2 = (1) := by norm_num [Uu, hs]
  have u2 : Uu 2 s 2 = (1) := by norm_num [Uu, hs]
  have u3 : rr 2 s 2 = (4) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 s 2 = (4) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh s 2 2 2 2 s = (4) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE s 2 2 2 2 s = (16) := by norm_num [EE, hs]
  have v1 : Uu 2.464 s 2 = (39341/47432) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 s 2 = (39341/47432) := by norm_num [Uu, hs]
  have v3 : rr 2.464 s 2 = (1416785719/370562500) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 s 2 = (1416785719/370562500) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh s 2.464 2 2 2 s = (1163941969/370562500) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE s 2.464 2 2 2 s = (185272/15625) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen2011 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0385)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.015 + 0.044 * (2.726 ^ 2 + s ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) s 2 2 2.726 2 s dx dq 0 0 ∧
    4.464 * (0.015 + 0.044 * (2.726 ^ 2 + s ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) s 2 2 2.726 2 s dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) s 2.464 2 2.726 2 s dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 s 2 = (1) := by norm_num [Uu, hs]
  have u2 : Uu 2 s 2.726 = (1142231/2000000) := by norm_num [Uu, hs]
  have u3 : rr 2 s 2 = (4) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 s 2.726 = (6695308342639/1000000000000) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh s 2 2 2.726 2 s = (4) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE s 2 2 2.726 2 s = (16) := by norm_num [EE, hs]
  have v1 : Uu 2.464 s 2 = (39341/47432) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 s 2.726 = (1660055/3035648) := by norm_num [Uu, hs]
  have v3 : rr 2.464 s 2 = (1416785719/370562500) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 s 2.726 = (375472375879/60712960000) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh s 2.464 2 2.726 2 s = (16286498999/4743200000) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE s 2.464 2 2.726 2 s = (185272/15625) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen2100 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0385)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.015 + 0.044 * (2 ^ 2 + 2 ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) s 2 2.464 2 2 2 dx dq 0 0 ∧
    4.464 * (0.015 + 0.044 * (2 ^ 2 + 2 ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) s 2 2.464 2 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) s 2.464 2.464 2 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 s 2.464 = (23159/31250) := by norm_num [Uu, hs]
  have u2 : Uu 2 2 2 = (1/2) := by norm_num [Uu, hs]
  have u3 : rr 2 s 2.464 = (1416785719/244140625) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 2 2 = (3) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh s 2 2.464 2 2 2 = (39341/15625) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE s 2 2.464 2 2 2 = (8) := by norm_num [EE, hs]
  have v1 : Uu 2.464 s 2.464 = (15625/23716) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 2 2 = (1/2) := by norm_num [Uu, hs]
  have v3 : rr 2.464 s 2.464 = (31807/5929) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 2 2 = (38784/15625) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh s 2.464 2.464 2 2 2 = (2) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE s 2.464 2.464 2 2 2 = (60272/15625) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen2110 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0385)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.015 + 0.044 * (2.726 ^ 2 + 2 ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) s 2 2.464 2.726 2 2 dx dq 0 0 ∧
    4.464 * (0.015 + 0.044 * (2.726 ^ 2 + 2 ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) s 2 2.464 2.726 2 2 dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) s 2.464 2.464 2.726 2 2 dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 s 2.464 = (23159/31250) := by norm_num [Uu, hs]
  have u2 : Uu 2 2 2.726 = (142231/2000000) := by norm_num [Uu, hs]
  have u3 : rr 2 s 2.464 = (1416785719/244140625) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 2 2.726 = (3979770342639/1000000000000) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh s 2 2.464 2.726 2 2 = (46281208979/15625000000) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE s 2 2.464 2.726 2 2 = (12898212401/976562500) := by norm_num [EE, hs]
  have v1 : Uu 2.464 s 2.464 = (15625/23716) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 2 2.726 = (5455/25088) := by norm_num [Uu, hs]
  have v3 : rr 2.464 s 2.464 = (31807/5929) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 2 2.726 = (1863015999/501760000) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh s 2.464 2.464 2.726 2 2 = (253357099/98000000) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE s 2.464 2.464 2.726 2 2 = (8852712401/976562500) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen2101 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0385)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.015 + 0.044 * (2 ^ 2 + s ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) s 2 2.464 2 2 s dx dq 0 0 ∧
    4.464 * (0.015 + 0.044 * (2 ^ 2 + s ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) s 2 2.464 2 2 s dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) s 2.464 2.464 2 2 s dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 s 2.464 = (23159/31250) := by norm_num [Uu, hs]
  have u2 : Uu 2 s 2 = (1) := by norm_num [Uu, hs]
  have u3 : rr 2 s 2.464 = (1416785719/244140625) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 s 2 = (4) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh s 2 2.464 2 2 s = (4) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE s 2 2.464 2 2 s = (16) := by norm_num [EE, hs]
  have v1 : Uu 2.464 s 2.464 = (15625/23716) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 s 2 = (39341/47432) := by norm_num [Uu, hs]
  have v3 : rr 2.464 s 2.464 = (31807/5929) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 s 2 = (1416785719/370562500) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh s 2.464 2.464 2 2 s = (39341/11858) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE s 2.464 2.464 2 2 s = (185272/15625) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

theorem gen2111 {α f₁ f₂ dx dq s : ℝ} (H : Cst α f₁ f₂) (d0 : 0 ≤ dx) (d1 : dx ≤ 0.0385)
    (d2 : 0 ≤ dq) (d3 : dq ≤ 0) (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428) :
    0.015 + 0.044 * (2.726 ^ 2 + s ^ 2 - 8) < Phi α f₁ f₂ (10/13) (13/10) s 2 2.464 2.726 2 s dx dq 0 0 ∧
    4.464 * (0.015 + 0.044 * (2.726 ^ 2 + s ^ 2 - 8)) < 2 * Phi α f₁ f₂ (10/13) (13/10) s 2 2.464 2.726 2 s dx dq 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) s 2.464 2.464 2.726 2 s dx dq 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have e1 : α * s ^ 2 = 8 * α := by rw [hs]; ring
  have e2 : 0 ≤ α * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ α * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ dx * (s - 2.828427) := mul_nonneg (by linarith) (by linarith)
  have e5 : 0 ≤ dx * (2.828428 - s) := mul_nonneg (by linarith) (by linarith)
  have e6 : s / 2.464 = 125 / 308 * s := by norm_num; ring
  have u1 : Uu 2 s 2.464 = (23159/31250) := by norm_num [Uu, hs]
  have u2 : Uu 2 s 2.726 = (1142231/2000000) := by norm_num [Uu, hs]
  have u3 : rr 2 s 2.464 = (1416785719/244140625) := by unfold rr; rw [u1]; norm_num [hs]
  have u4 : rr 2 s 2.726 = (6695308342639/1000000000000) := by unfold rr; rw [u2]; norm_num [hs]
  have u5 : hh s 2 2.464 2.726 2 s = (69440208979/15625000000) := by unfold hh; simp only [u1, u2]; norm_num [hs]
  have u6 : EE s 2 2.464 2.726 2 s = (69440208979/3906250000) := by norm_num [EE, hs]
  have v1 : Uu 2.464 s 2.464 = (15625/23716) := by norm_num [Uu, hs]
  have v2 : Uu 2.464 s 2.726 = (1660055/3035648) := by norm_num [Uu, hs]
  have v3 : rr 2.464 s 2.464 = (31807/5929) := by unfold rr; rw [v1]; norm_num [hs]
  have v4 : rr 2.464 s 2.726 = (375472375879/60712960000) := by unfold rr; rw [v2]; norm_num [hs]
  have v5 : hh s 2.464 2.464 2.726 2 s = (46281208979/11858000000) := by unfold hh; simp only [v1, v2]; norm_num [hs]
  have v6 : EE s 2.464 2.464 2.726 2 s = (53258208979/3906250000) := by norm_num [EE, hs]
  constructor
  · simp only [Phi, u1, u2, u3, u4, u5, u6]
    linarith
  · simp only [Phi, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6]
    linarith

end Ends
end VolSpoke
end KeplerHand
