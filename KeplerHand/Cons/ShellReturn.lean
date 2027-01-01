module

public import Mathlib

/-! Section 24, "Six long edges": closed walks, the combinatorial part.
`σ` is the rotation about the corners of a triangulated sphere and `S` the set of contacts.
* `ret`, `nxt`: the first return of `σ` to `S`; the next contact in the cyclic order.
* `sum_ret`: the angles of the triangles between successive contacts add up to all angles.
* `Orb`, `card_orb_ge`: closed walks are orbits, and there are at least `dim V` of them, for a space
  `V` of functions that are constant along walks.
* `wk`, `orb_filter`: a closed walk of length `k` as a function on `ZMod k`. -/

@[expose] public section

open Finset
namespace KeplerHand.Shell.W
section Return
variable {D : Type*} [Finite D] (σ : Equiv.Perm D) (S : D → Prop)

theorem exists_ret {x : D} (h : S x) : ∃ n, S ((σ ^ (n + 1)) x) :=
  ⟨orderOf σ - 1, by rw [Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]; exact h⟩

open Classical in
/-- the number of steps of `σ` from a contact to the next -/
noncomputable def ret (x : {x // S x}) : ℕ := Nat.find (exists_ret σ S x.2) + 1

variable {σ S}
theorem ret_pos (x : {x // S x}) : 0 < ret σ S x := Nat.succ_pos _
theorem ret_spec (x : {x // S x}) : S ((σ ^ ret σ S x) x) := by
  classical exact Nat.find_spec (exists_ret σ S x.2)
theorem ret_min {x : {x // S x}} {j : ℕ} (h0 : 0 < j) (hj : j < ret σ S x) : ¬ S ((σ ^ j) x) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact Nat.find_min (exists_ret σ S x.2) (by unfold ret at hj; convert Nat.lt_of_succ_lt_succ hj)

theorem pow_sub_app {i j : ℕ} (h : j ≤ i) {x z : D} (e : (σ ^ j) x = (σ ^ i) z) : x = (σ ^ (i - j)) z := by
  apply (σ ^ j).injective
  rw [e, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h]

/-- Every element is reached exactly once before the return. -/
theorem ret_unique {x z : {x // S x}} {i j : ℕ} (hj : j < ret σ S x) (hi : i < ret σ S z)
    (e : (σ ^ j) (x : D) = (σ ^ i) z) : x = z ∧ j = i := by
  have key : ∀ {x z : {x // S x}} {i j : ℕ}, i < ret σ S z → j ≤ i → (σ ^ j) (x : D) = (σ ^ i) z →
      x = z ∧ j = i := by
    intro x z i j hi hji e
    have h := pow_sub_app hji e
    rcases hji.eq_or_lt with rfl | hlt
    · refine ⟨Subtype.ext ?_, rfl⟩; simpa using h
    · exact absurd (h ▸ x.2) (ret_min (by omega) (by omega))
  rcases le_total j i with h | h
  · exact key hi h e
  · obtain ⟨a, b⟩ := key hj h e.symm; exact ⟨a.symm, b.symm⟩

theorem nxt_inj : Function.Injective fun x : {x // S x} => (⟨(σ ^ ret σ S x) x, ret_spec x⟩ : {x // S x}) := by
  have key : ∀ x z : {x // S x}, ret σ S x ≤ ret σ S z → (σ ^ ret σ S x) (x : D) = (σ ^ ret σ S z) z →
      x = z := by
    intro x z hle e
    have h := pow_sub_app hle e
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at h; exact Subtype.ext (by simpa using h)
    · exact absurd (h ▸ x.2) (ret_min (by omega) (by have := ret_pos (σ := σ) x; omega))
  intro x z e
  have e := congrArg Subtype.val e
  rcases le_total (ret σ S x) (ret σ S z) with h | h
  · exact key x z h e
  · exact (key z x h e.symm).symm

variable (σ S) in
/-- the next contact -/
noncomputable def nxt : Equiv.Perm {x // S x} :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (nxt_inj (σ := σ) (S := S)))
theorem nxt_val (x : {x // S x}) : (nxt σ S x : D) = (σ ^ ret σ S x) x := rfl

theorem exists_back {y : D} (h : ∃ n, S ((σ ^ n) y)) : ∃ (x : {x // S x}) (j : ℕ), j < ret σ S x ∧
    (σ ^ j) (x : D) = y := by
  classical
  have hb : ∃ m, S ((σ⁻¹ ^ m) y) := by
    obtain ⟨n, hn⟩ := h
    refine ⟨n * orderOf σ - n, ?_⟩
    have hle : n ≤ n * orderOf σ := Nat.le_mul_of_pos_right _ (orderOf_pos σ)
    have : σ⁻¹ ^ (n * orderOf σ - n) = σ ^ n := by
      rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel hle, mul_comm, pow_mul,
        pow_orderOf_eq_one, one_pow]
    rwa [this]
  let m := Nat.find hb
  have hm := Nat.find_spec hb
  have e : (σ ^ m) ((σ⁻¹ ^ m) y) = y := by
    rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
  refine ⟨⟨_, hm⟩, m, ?_, e⟩
  by_contra hlt
  push Not at hlt
  have h1 := ret_spec (σ := σ) (⟨_, hm⟩ : {x // S x})
  have h0 := ret_pos (σ := σ) (⟨_, hm⟩ : {x // S x})
  generalize ret σ S ⟨_, hm⟩ = r at *
  refine Nat.find_min hb (m := m - r) (by omega) ?_
  convert h1 using 1
  apply (σ ^ (m - r)).injective
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, ← pow_add,
    Nat.sub_add_cancel hlt]
  exact e.symm

/-- The sum over the triangles, collected between successive contacts. -/
theorem sum_ret [Fintype D] [Fintype {x // S x}] (h : ∀ y, ∃ n, S ((σ ^ n) y)) (θ : D → ℝ) :
    ∑ x : {x // S x}, ∑ j ∈ range (ret σ S x), θ ((σ ^ j) x) = ∑ y, θ y := by
  rw [sum_sigma']
  refine sum_bij (fun p _ => (σ ^ p.2) (p.1 : D)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x, i⟩ hx ⟨z, j⟩ hz e
    simp only [mem_sigma, mem_univ, mem_range, true_and] at hx hz e
    obtain ⟨rfl, rfl⟩ := ret_unique hx hz e; rfl
  · intro y _
    obtain ⟨x, j, hj, e⟩ := exists_back (h y)
    exact ⟨⟨x, j⟩, by simpa using hj, e⟩
end Return

section Orbits
variable {X : Type*} [Fintype X] (π : Equiv.Perm X)

/-- the closed walks -/
def Orb : Type _ := Quotient (Equiv.Perm.SameCycle.setoid π)
variable {π} in
def orb (x : X) : Orb π := Quotient.mk _ x
noncomputable instance : Fintype (Orb π) := by
  classical exact Fintype.ofFinite (Quotient _)
variable {π}
theorem orb_eq {x y : X} : orb (π := π) x = orb y ↔ π.SameCycle x y := Quotient.eq
theorem orb_surj (w : Orb π) : ∃ x, orb x = w := Quotient.exists_rep w

theorem inv_of_same {H : X → ℝ} (h : ∀ x, H (π x) = H x) {x y : X} (e : π.SameCycle x y) : H x = H y := by
  obtain ⟨n, -, -, rfl⟩ := e.exists_pow_eq'
  clear e
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h]; exact ih

theorem card_orb_ge {E : Type*} [Finite E] {V : Submodule ℝ (E → ℝ)} (f : V →ₗ[ℝ] (X → ℝ))
    (hf : Function.Injective f) (h : ∀ u x, f u (π x) = f u x) :
    Module.finrank ℝ V ≤ Fintype.card (Orb π) := by
  classical
  let g : V →ₗ[ℝ] (Orb π → ℝ) := (LinearMap.funLeft ℝ ℝ fun w : Orb π => Quotient.out w).comp f
  have hg : Function.Injective g := by
    intro a b e
    refine hf (funext fun x => ?_)
    have s : π.SameCycle (Quotient.out (orb (π := π) x)) x := orb_eq.1 (Quotient.out_eq _)
    rw [← inv_of_same (h a) s, ← inv_of_same (h b) s]
    exact congrFun e (orb x)
  have := LinearMap.finrank_le_finrank_of_injective hg
  rwa [Module.finrank_fintype_fun_eq_card] at this

/-- the length of the walk through `x` -/
noncomputable def per (π : Equiv.Perm X) (x : X) : ℕ := Function.minimalPeriod π x
theorem per_pos (x : X) : 0 < per π x := by
  refine Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos π) ?_
  rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
instance (x : X) : NeZero (per π x) := ⟨(per_pos x).ne'⟩
/-- the walk through `x` -/
noncomputable def wk (π : Equiv.Perm X) (x : X) (i : ZMod (per π x)) : X := π^[i.val] x
theorem wk_succ (x : X) (i : ZMod (per π x)) : wk π x (i + 1) = π (wk π x i) := by
  unfold wk
  rw [← Function.iterate_succ_apply' π, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  exact Function.iterate_mod_minimalPeriod_eq
theorem wk_zero (x : X) : wk π x 0 = x := by simp [wk]
theorem wk_inj (x : X) : Function.Injective (wk π x) := by
  intro i j e
  exact ZMod.val_injective _ (Function.iterate_injOn_Iio_minimalPeriod (ZMod.val_lt i) (ZMod.val_lt j) e)
theorem wk_orb (x : X) (i : ZMod (per π x)) : orb (π := π) (wk π x i) = orb x := by
  rw [orb_eq, wk, Equiv.Perm.iterate_eq_pow]
  exact (Equiv.Perm.SameCycle.refl π x).pow_left
theorem exists_wk {x y : X} (h : orb (π := π) y = orb x) : ∃ i, wk π x i = y := by
  obtain ⟨n, -, -, rfl⟩ := (orb_eq.1 h.symm).exists_pow_eq'
  refine ⟨(n : ZMod (per π x)), ?_⟩
  rw [wk, ZMod.val_natCast, ← Equiv.Perm.iterate_eq_pow]
  exact Function.iterate_mod_minimalPeriod_eq

open Classical in
theorem orb_filter (x : X) (P : X → Prop) : (univ.filter fun y => orb (π := π) y = orb x ∧ P y).card =
    (univ.filter fun i => P (wk π x i)).card := by
  symm
  refine card_bij (fun i _ => wk π x i) ?_ (fun _ _ _ _ e => wk_inj x e) ?_
  · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact ⟨wk_orb x i, hi⟩
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
    obtain ⟨i, rfl⟩ := exists_wk hy.1
    exact ⟨i, by simpa using hy.2, rfl⟩
open Classical in
theorem orb_card (x : X) : (univ.filter fun y => orb (π := π) y = orb x).card = per π x := by
  have := orb_filter (π := π) x fun _ => True
  simpa [ZMod.card] using this
theorem per_eq {x y : X} (h : orb (π := π) x = orb y) : per π x = per π y := by
  classical rw [← orb_card, ← orb_card, h]
end Orbits
end KeplerHand.Shell.W
