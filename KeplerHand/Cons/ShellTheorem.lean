module

public import KeplerHand.Cons.ShellSix
public import KeplerHand.Cons.ShellBudgetFull
public import KeplerHand.Cons.ShellNotSeven
public import KeplerHand.Cons.ShellDivides

/-! **Theorem 24.1** (`thm:shell`), assembled from its parts; no hypotheses.
`shell_six`: "Hence `k = 6`". `shellAround`: the four contacts at every point, with gaps `A, B, A, B` or
`A, A, B, B`. `shellTheorem`: the arcs divide the sphere into eight equilateral triangles and six
squares, and two triangles and two squares meet at every point. `contacts_connected`: "The contact graph
is connected". -/

@[expose] public section

open Finset
open scoped RealInnerProductSpace
namespace KeplerHand.Shell

/-- "It follows that `k = 6`, or `k = 7` …" and "Hence `k = 6`." -/
theorem shell_six {v : Fin 12 → V3} {T : SphereTri 12} (hv : IsShell v) (hT : IsShellTri v T) :
    (longEdges v T).card = 6 :=
  (shellBudget v T hv hT).resolve_right fun k => not_seven v T hv hT k.2 k.1

theorem shellAround : Cons.ShellAround := by
  intro v hv i
  obtain ⟨T, hT⟩ := shellTriExists v hv
  exact W.gapsAt hv hT (shell_six hv hT) shellFour i

theorem shellTheorem : Cons.ShellTheorem := by
  intro v hv
  refine ⟨?_, shellAround v hv⟩
  obtain ⟨T, hT⟩ := shellTriExists v hv
  exact divides_of_local hv (shellAround v hv) (W.fourth hv hT (shell_six hv hT) shellFour)

/-- the contact graph -/
def contactGraph (v : Fin 12 → V3) : SimpleGraph (Fin 12) where
  Adj i j := i ≠ j ∧ ⟪v i, v j⟫ = 1 / 2
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- "The contact graph is connected": two corners of a triangle of `T` lie in one region, and the corners
of a region are joined by its sides. -/
theorem contacts_connected {v : Fin 12 → V3} (hv : IsShell v) : (contactGraph v).Connected := by
  classical
  obtain ⟨T, hT⟩ := shellTriExists v hv
  have hG := shellAround v hv
  have hc := counts_at hv hG (W.fourth hv hT (shell_six hv hT) shellFour)
  obtain ⟨n8, -⟩ := count_regions fun i => ⟨(hc i).1, (hc i).2.1⟩
  have k4 : ∀ i, (univ.filter fun j => ⟪v i, v j⟫ = 1 / 2).card = 4 := by
    intro i
    obtain ⟨q, hq, hqc, _⟩ := hG i
    have : (univ.filter fun j => ⟪v i, v j⟫ = 1 / 2) = univ.image q := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_image]; exact hqc j
    rw [this, card_image_of_injective _ hq]; simp
  have adj : ∀ {i j}, ⟪v i, v j⟫ = 1 / 2 → (contactGraph v).Reachable i j := fun {i j} h =>
    SimpleGraph.Adj.reachable ⟨by rintro rfl; rw [W.self_one hv] at h; norm_num at h, h⟩
  have reg : ∀ {R : Finset (Fin 12)}, Reg v R → ∀ i ∈ R, ∀ j ∈ R, (contactGraph v).Reachable i j := by
    rintro R (h | ⟨a, c, b, d, rfl, -, h1, h2, h3, h4, -, -⟩) i hi j hj
    · by_cases e : i = j
      · rw [e]
      · exact adj (h.2 i hi j hj e)
    · have key : ∀ i ∈ ({a, c, b, d} : Finset (Fin 12)), (contactGraph v).Reachable a i := by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact adj h1
        · exact (adj h1).trans (adj h2)
        · exact (adj h4).symm
      exact (key i hi).symm.trans (key j hj)
  have face : ∀ f ∈ T.faces, ∀ i ∈ f, ∀ j ∈ f, (contactGraph v).Reachable i j := by
    intro f hf i hi j hj
    obtain ⟨a, b, x, rfl, hab, hax, hbx, hd⟩ := face_contact hv hT k4 n8 hf
    obtain ⟨R₁, R₂, hne, hR⟩ := card_eq_two.1 ((hc a).2.2 b hd)
    have m1 : R₁ ∈ univ.filter fun f => Reg v f ∧ a ∈ f ∧ b ∈ f := by rw [hR]; simp
    have m2 : R₂ ∈ univ.filter fun f => Reg v f ∧ a ∈ f ∧ b ∈ f := by rw [hR]; simp
    rw [mem_filter] at m1 m2
    rcases face_in hv hT hf hab hax hbx m1.2.1 m2.2.1 hne m1.2.2.1 m1.2.2.2 m2.2.2.1 m2.2.2.2 with h | h
    · exact reg m1.2.1 i (h hi) j (h hj)
    · exact reg m2.2.1 i (h hi) j (h hj)
  refine ⟨fun i j => ?_⟩
  obtain ⟨p⟩ := T.conn.preconnected i j
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih =>
    rw [SimpleGraph.fromRel_adj] at h
    refine SimpleGraph.Reachable.trans ?_ ih
    rcases h.2 with ⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩
    · exact face f hf _ h1 _ h2
    · exact face f hf _ h2 _ h1
end KeplerHand.Shell
