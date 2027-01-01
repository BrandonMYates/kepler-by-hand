module

public import KeplerHand.Cons.Touch

/-! Links of part Touch: the exposed parts of the spheres are the boundary of the union of the
balls. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace KeplerHand
namespace Cons

theorem isClosed_ballUnion (S : Finset V3) (r : ℝ) : IsClosed (ballUnion S r) :=
  S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall

/-- an exposed point `v + r u` is on the boundary of the union -/
theorem exposed_mem_frontier {S : Finset V3} {r : ℝ} (hr : 0 < r) {v : V3} (hv : v ∈ S)
    {u : sphere (0 : V3) 1} (hu : u ∈ exposed S r v) :
    v + r • (u : V3) ∈ frontier (ballUnion S r) := by
  have hu1 := norm_eq_of_mem_sphere u
  have hd : ∀ t : ℝ, 0 ≤ t → dist (v + t • (u : V3)) v = t := fun t ht => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one, Real.norm_of_nonneg ht]
  rw [(isClosed_ballUnion S r).frontier_eq]
  refine ⟨mem_biUnion hv (hd r hr.le).le, fun hi => ?_⟩
  -- nearby points on the same ray are outside every ball
  rw [← iUnion_exposed S v hr] at hu
  obtain ⟨⟨t₀, h0⟩, hu⟩ := mem_iUnion.1 hu
  have h0 : r < t₀ := h0
  have c : ContinuousAt (fun t : ℝ => v + t • (u : V3)) r := by fun_prop
  have h1 := (c.eventually (isOpen_interior.mem_nhds hi)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi r))
  obtain ⟨t, ⟨h2, h3⟩, h4⟩ :=
    ((h1.and self_mem_nhdsWithin).and (Ioo_mem_nhdsGT h0)).exists
  have h5 := interior_subset h2
  simp only [ballUnion, mem_iUnion, mem_closedBall, exists_prop] at h5
  obtain ⟨w, hw, h6⟩ := h5
  have h3 : r < t := h3
  by_cases hwv : w = v
  · rw [hwv, hd t (by linarith)] at h6; linarith
  · have := exposed_anti S v (hr.trans h3) h4.2.le hu w hw hwv
    linarith

/-- a boundary point is `v + r u` for a center `v`, and no center is nearer to it than `r` -/
theorem frontier_subset {S : Finset V3} {r : ℝ} (hr : 0 < r) {x : V3}
    (hx : x ∈ frontier (ballUnion S r)) :
    ∃ v ∈ S, ∃ u : sphere (0 : V3) 1, x = v + r • (u : V3) ∧ ∀ w ∈ S, r ≤ dist x w := by
  rw [(isClosed_ballUnion S r).frontier_eq] at hx
  have far : ∀ w ∈ S, r ≤ dist x w := by
    intro w hw
    by_contra h
    refine hx.2 (mem_interior.2 ⟨ball w r, ?_, isOpen_ball, not_le.1 h⟩)
    exact ball_subset_closedBall.trans (subset_biUnion_of_mem (u := fun v => closedBall v r) hw)
  have h1 := hx.1
  simp only [ballUnion, mem_iUnion, mem_closedBall, exists_prop] at h1
  obtain ⟨v, hv, h2⟩ := h1
  have h3 : ‖x - v‖ = r := by rw [← dist_eq_norm]; exact le_antisymm h2 (far v hv)
  obtain ⟨p1, p2⟩ := polar (v := v) (x := x) (by rw [h3]; exact hr)
  exact ⟨v, hv, ⟨‖x - v‖⁻¹ • (x - v), by simpa using p1⟩, by rw [← h3]; exact p2.symm, far⟩

/-- the radius of the proof: `r = 1/.63 > √2` -/
theorem radius_gt : √2 < 1 / 0.63 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

end Cons
end KeplerHand
