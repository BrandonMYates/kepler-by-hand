module

public import KeplerHand.VolLong.CornersA21
public import KeplerHand.VolLong.CornersA22
public import KeplerHand.VolLong.CornersA23
public import KeplerHand.VolLong.CornersStar
public import KeplerHand.VolLong.CornersPath

/-! The table at the end of Chapter 23, section 7 ("The corners"), in units of `10⁻⁶`:

* `cornersA2`: rows `A₂`, both long edges equal to `P`: more than 2; the other pairs from
  `ℓ₋, P, ℓ_max`: more than 27; for `G` and for `G + 0.05 θ`. The nine pairs are in `CornersA21` to `CornersA23`.
* `cornersStar` (in `CornersStar`): row `A₃`, one corner: more than 3260.
* `cornersPath` (in `CornersPath`): row `A₃`, path: more than 23. -/

@[expose] public section

open Real
namespace KeplerHand.Vol.Long

private lemma weak {a : ℝ} (h : 0.000027 < a) : 0.000002 < a := lt_trans (by norm_num) h

/-- Rows `A₂` of the table. -/
theorem cornersA2 : CornersA2 := by
  intro y hy y' hy'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy hy'
  rcases hy with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
  · exact ⟨weak cA2G_mm, weak cA2T_mm, fun _ => ⟨cA2G_mm, cA2T_mm⟩⟩
  · exact ⟨weak cA2G_mP, weak cA2T_mP, fun _ => ⟨cA2G_mP, cA2T_mP⟩⟩
  · exact ⟨weak cA2G_mx, weak cA2T_mx, fun _ => ⟨cA2G_mx, cA2T_mx⟩⟩
  · exact ⟨weak cA2G_Pm, weak cA2T_Pm, fun _ => ⟨cA2G_Pm, cA2T_Pm⟩⟩
  · exact ⟨cA2G_PP, cA2T_PP, fun h => absurd ⟨rfl, rfl⟩ h⟩
  · exact ⟨weak cA2G_Px, weak cA2T_Px, fun _ => ⟨cA2G_Px, cA2T_Px⟩⟩
  · exact ⟨weak cA2G_xm, weak cA2T_xm, fun _ => ⟨cA2G_xm, cA2T_xm⟩⟩
  · exact ⟨weak cA2G_xP, weak cA2T_xP, fun _ => ⟨cA2G_xP, cA2T_xP⟩⟩
  · exact ⟨weak cA2G_xx, weak cA2T_xx, fun _ => ⟨cA2G_xx, cA2T_xx⟩⟩

end KeplerHand.Vol.Long
