module

public import KeplerHand.Numerics.Check
public meta import KeplerHand.Numerics.Check
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.NormNum.Core
public meta import Lean

/-! # `num_bound`

`num_bound` proves `a < b`, `a ≤ b` (also `>`, `≥`, `≠`, conjunctions) for real expressions built from
rationals, `π`, `+ - * / ⁻¹`, natural powers, `√`, `x ^ (1/k : ℝ)`, `arctan`, `arccos`, `arcsin`,
`cos`, `sin`, `tan`, `|·|`, `min`, `max` and definitions of the namespace `KeplerHand`
(`Astar`, `Y`, `B`, `ang`, `gramD`, ... are unfolded).

Any other term is a variable. It needs numerical bounds among the hypotheses, such as
`h₁ : 0 ≤ x` and `h₂ : x ≤ 0.63`. The box is halved until interval arithmetic decides, so the claim
must be true with some room on the box (no equality case).

`num_bound [h₁, h₂]` may also use the listed inequalities `f ≤ g`, `f < g`: a small box on which one of
them is false is discarded. With such a list the goal may be `False`.

Options: `num_bound (prec := 90) (depth := 24) [h]`. Defaults are 64 bits and 16 halvings in a row.
The proof is a kernel computation, with no axioms beyond the usual three. -/

@[expose] public section

open Lean Meta Elab Tactic

namespace KeplerHand.Num

section
variable {v : List ℝ} {a b : E} {x y : ℝ}
lemma ev_add (h : a.eval v = x) (k : b.eval v = y) : (E.add a b).eval v = x + y := by
  simp [E.eval, h, k]
lemma ev_sub (h : a.eval v = x) (k : b.eval v = y) : (E.sub a b).eval v = x - y := by
  simp [E.eval, h, k]
lemma ev_mul (h : a.eval v = x) (k : b.eval v = y) : (E.mul a b).eval v = x * y := by
  simp [E.eval, h, k]
lemma ev_div (h : a.eval v = x) (k : b.eval v = y) : (E.div a b).eval v = x / y := by
  simp [E.eval, h, k]
lemma ev_min (h : a.eval v = x) (k : b.eval v = y) : (E.min a b).eval v = min x y := by
  simp [E.eval, h, k]
lemma ev_max (h : a.eval v = x) (k : b.eval v = y) : (E.max a b).eval v = max x y := by
  simp [E.eval, h, k]
lemma ev_neg (h : a.eval v = x) : (E.neg a).eval v = -x := by simp [E.eval, h]
lemma ev_inv (h : a.eval v = x) : (E.inv a).eval v = x⁻¹ := by simp [E.eval, h]
lemma ev_pow (h : a.eval v = x) (n : ℕ) : (E.pow a n).eval v = x ^ n := by simp [E.eval, h]
lemma ev_sqrt (h : a.eval v = x) : (E.sqrt a).eval v = Real.sqrt x := by simp [E.eval, h]
lemma ev_atan (h : a.eval v = x) : (E.atan a).eval v = Real.arctan x := by simp [E.eval, h]
lemma ev_acos (h : a.eval v = x) : (E.acos a).eval v = Real.arccos x := by simp [E.eval, h]
lemma ev_asin (h : a.eval v = x) : (E.asin a).eval v = Real.arcsin x := by simp [E.eval, h]
lemma ev_cos (h : a.eval v = x) : (E.cos a).eval v = Real.cos x := by simp [E.eval, h]
lemma ev_sin (h : a.eval v = x) : (E.sin a).eval v = Real.sin x := by simp [E.eval, h]
lemma ev_tan (h : a.eval v = x) : (E.div (E.sin a) (E.cos a)).eval v = Real.tan x := by
  simp [E.eval, h, Real.tan_eq_sin_div_cos]
lemma ev_abs (h : a.eval v = x) : (E.abs a).eval v = |x| := by simp [E.eval, h]
lemma ev_root (h : a.eval v = x) (k : ℕ) (e : (1 : ℝ) / (k : ℝ) = y) :
    (E.root k a).eval v = x ^ y := by simp [E.eval, h, ← e]
lemma ev_pi : E.pi.eval v = Real.pi := rfl
lemma ev_rat (n : ℤ) (d : ℕ) (h : (n : ℝ) / (d : ℝ) = x) : (E.rat n d).eval v = x := h
lemma side_lo {l x : ℝ} {n : ℤ} {d : ℕ} (h : (n : ℝ) / (d : ℝ) = l) (k : l ≤ x) :
    (n : ℝ) / (d : ℝ) ≤ x := h.le.trans k
lemma side_hi {l x : ℝ} {n : ℤ} {d : ℕ} (h : (n : ℝ) / (d : ℝ) = l) (k : x ≤ l) :
    x ≤ (n : ℝ) / (d : ℝ) := k.trans h.ge
end

lemma ne_of_num {x y : ℝ} (h : x < y ∨ y < x) : x ≠ y := h.elim ne_of_lt ne_of_gt

meta section

/-- the rational value of a closed numerical term, with a proof of `n / d = e` -/
def ratOf (e : Expr) : MetaM (Option (ℚ × Expr)) := do
  if e.hasExprMVar then return none
  let some q ← (do
      let r ← Mathlib.Meta.NormNum.derive (u := Level.zero) (α := mkConst ``Real) e
      return r.toRat) <|> pure none | return none
  let n := mkApp3 (mkConst ``Int.cast [Level.zero]) (mkConst ``Real)
    (← synthInstance (mkApp (mkConst ``IntCast [Level.zero]) (mkConst ``Real))) (toExpr q.num)
  let d := mkApp3 (mkConst ``Nat.cast [Level.zero]) (mkConst ``Real)
    (← synthInstance (mkApp (mkConst ``NatCast [Level.zero]) (mkConst ``Real))) (toExpr q.den)
  let m ← mkFreshExprMVar (← mkEq (← mkAppM ``HDiv.hDiv #[n, d]) e)
  let (gs, _) ← (Lean.Elab.runTactic m.mvarId! (← `(tactic| norm_num)))
  unless gs.isEmpty do return none
  return some (q, ← instantiateMVars m)

/-- what has been collected: the variables -/
abbrev ReifyM := StateRefT (Array Expr) MetaM

/-- unfold a definition of the namespace `KeplerHand` at the head -/
def unfoldKH (e : Expr) : MetaM (Option Expr) := do
  match e.getAppFn with
  | .const c _ =>
    if (`KeplerHand).isPrefixOf c then return (← unfoldDefinition? e).map (·.headBeta) else return none
  | .fvar f =>
    if let some val ← f.getValue? then return some (val.beta e.getAppArgs) else return none
  | .letE .. | .lam .. => return some (← whnfCore e)
  | .proj .. => return none
  | _ => return none

partial def reify (v : Expr) (e : Expr) : ReifyM (Expr × Expr) := do
  let e := e.consumeMData
  let un (E P : Name) (a : Expr) : ReifyM (Expr × Expr) := do
    let (a', p) ← reify v a
    return (mkApp (mkConst E) a', ← mkAppM P #[p])
  let bin (E P : Name) (a b : Expr) : ReifyM (Expr × Expr) := do
    let (a', p) ← reify v a
    let (b', q) ← reify v b
    return (mkApp2 (mkConst E) a' b', ← mkAppM P #[p, q])
  let num : ReifyM (Expr × Expr) := do
    let some (q, p) ← ratOf e | throwError "num_bound: cannot evaluate the numeral {e}"
    return (mkApp2 (mkConst ``E.rat) (toExpr q.num) (toExpr q.den),
      ← mkAppOptM ``ev_rat #[some v, none, some (toExpr q.num), some (toExpr q.den), some p])
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin ``E.add ``ev_add a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) => bin ``E.sub ``ev_sub a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => bin ``E.mul ``ev_mul a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => bin ``E.div ``ev_div a b
  | (``Neg.neg, #[_, _, a]) => un ``E.neg ``ev_neg a
  | (``Inv.inv, #[_, _, a]) => un ``E.inv ``ev_inv a
  | (``Min.min, #[_, _, a, b]) => bin ``E.min ``ev_min a b
  | (``Max.max, #[_, _, a, b]) => bin ``E.max ``ev_max a b
  | (``abs, #[_, _, _, a]) => un ``E.abs ``ev_abs a
  | (``Real.sqrt, #[a]) => un ``E.sqrt ``ev_sqrt a
  | (``Real.arctan, #[a]) => un ``E.atan ``ev_atan a
  | (``Real.arccos, #[a]) => un ``E.acos ``ev_acos a
  | (``Real.arcsin, #[a]) => un ``E.asin ``ev_asin a
  | (``Real.cos, #[a]) => un ``E.cos ``ev_cos a
  | (``Real.sin, #[a]) => un ``E.sin ``ev_sin a
  | (``Real.tan, #[a]) =>
    let (a', p) ← reify v a
    return (mkApp2 (mkConst ``E.div) (mkApp (mkConst ``E.sin) a') (mkApp (mkConst ``E.cos) a'),
      ← mkAppM ``ev_tan #[p])
  | (``Real.pi, #[]) => return (mkConst ``E.pi, ← mkAppOptM ``ev_pi #[some v])
  | (``HPow.hPow, #[_, t, _, _, a, n]) =>
    if t.isConstOf ``Nat then
      let some k ← getNatValue? (← instantiateMVars n) | atom e
      let (a', p) ← reify v a
      return (mkApp2 (mkConst ``E.pow) a' (toExpr k), ← mkAppM ``ev_pow #[p, n])
    else if t.isConstOf ``Real then
      let some (q, _) ← ratOf n | atom e
      unless q.num == 1 do
        throwError "num_bound: only exponents 1/k are supported, rewrite {e}"
      let k := toExpr q.den
      let kr ← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some k]
      let one ← mkNumeral (mkConst ``Real) 1
      let m ← mkFreshExprMVar (← mkEq (← mkAppM ``HDiv.hDiv #[one, kr]) n)
      let (gs, _) ← (Lean.Elab.runTactic m.mvarId! (← `(tactic| norm_num)))
      unless gs.isEmpty do throwError "num_bound: exponent {n}"
      let (a', p) ← reify v a
      return (mkApp2 (mkConst ``E.root) k a', ← mkAppM ``ev_root #[p, k, ← instantiateMVars m])
    else atom e
  | (``OfNat.ofNat, _) | (``OfScientific.ofScientific, _) => num
  | (``Nat.cast, _) | (``Int.cast, _) | (``Rat.cast, _) =>
    if (← ratOf e).isSome then num else atom e
  | _ => atom e
where
  atom (e : Expr) : ReifyM (Expr × Expr) := do
    -- a term known to be a variable stays one
    for h : i in [0:(← get).size] do
      if ← isDefEq (← get)[i]! e then return ← var i e
    if let some e' ← unfoldKH e then
      let (a, p) ← reify v e'
      return (a, ← mkExpectedTypeHint p (← mkEq (← mkAppM ``E.eval #[v, a]) e))
    let i := (← get).size
    modify (·.push e)
    var i e
  var (i : ℕ) (e : Expr) : ReifyM (Expr × Expr) := do
    let a := mkApp (mkConst ``E.var) (toExpr i)
    -- `v` is replaced by the actual list later, where this is true by computation
    return (a, ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq (← mkAppM ``E.eval #[v, a]) e))

/-- `(strict, x, y, proof)` of `x < y` or `x ≤ y` -/
def asIneq (h : Expr) : MetaM (Option (Bool × Expr × Expr × Expr)) := do
  let t := (← instantiateMVars (← inferType h)).consumeMData
  let ok (α : Expr) : MetaM Bool := isDefEq α (mkConst ``Real)
  match t.getAppFnArgs with
  | (``LE.le, #[α, _, a, b]) => if ← ok α then return some (false, a, b, h) else return none
  | (``LT.lt, #[α, _, a, b]) => if ← ok α then return some (true, a, b, h) else return none
  | (``GE.ge, #[α, _, a, b]) => if ← ok α then return some (false, b, a, h) else return none
  | (``GT.gt, #[α, _, a, b]) => if ← ok α then return some (true, b, a, h) else return none
  | _ => return none

/-- the membership lemma of an interval -/
def memLemma (s : Expr) : Option Name :=
  match s.getAppFn.constName? with
  | some ``Set.Icc => some ``Set.mem_Icc
  | some ``Set.Ioo => some ``Set.mem_Ioo
  | some ``Set.Ico => some ``Set.mem_Ico
  | some ``Set.Ioc => some ``Set.mem_Ioc
  | _ => none

/-- all inequalities found in a proof, through `∧`, `∈ Icc` and so on, and `|x| ≤ a` -/
partial def ineqs (h : Expr) : MetaM (List (Bool × Expr × Expr × Expr)) := do
  let t := (← instantiateMVars (← inferType h)).consumeMData
  if t.isAppOfArity ``And 2 then
    return (← ineqs (← mkAppM ``And.left #[h])) ++ (← ineqs (← mkAppM ``And.right #[h]))
  if t.isAppOfArity ``Membership.mem 5 then
    let s := t.getAppArgs[3]!
    let x := t.getAppArgs[4]!
    let some n := memLemma s | return []
    let a := s.getAppArgs
    let l ← mkAppOptM n #[none, none, some a[2]!, some a[3]!, some x]
    return ← ineqs (← mkAppM ``Iff.mp #[l, h])
  let some r ← asIneq h | return []
  if r.2.1.isAppOf ``abs then
    let l ← mkConstWithFreshMVarLevels (if r.1 then ``abs_lt else ``abs_le)
    let (ms, _, _) ← forallMetaTelescope (← inferType l)
    let l := mkAppN l ms
    let lt := (← inferType l).getAppArgs[0]!
    if ← isDefEq lt t then
      for m in ms do
        if ← pure !(← m.mvarId!.isAssigned) then
          m.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType m)))
      let more ← ineqs (← instantiateMVars (mkApp4 (mkConst ``Iff.mp) lt
        (← inferType l).getAppArgs[1]! l h))
      return r :: more
  return [r]

structure Bd where
  q : ℚ
  pf : Expr  -- `n / d ≤ x` or `x ≤ n / d`

/-- numerical bounds of variable `x` from the list -/
def findBounds (x : Expr) (hs : List (Bool × Expr × Expr × Expr)) :
    MetaM (Option Bd × Option Bd) := do
  let mut lo : Option Bd := none
  let mut hi : Option Bd := none
  for (st, a, b, h) in hs do
    let h ← if st then mkAppM ``le_of_lt #[h] else pure h
    if ← withReducible (isDefEq b x) then
      if let some (q, p) ← ratOf a then
        if (lo.map (fun l => decide (l.q < q))).getD true then
          lo := some ⟨q, ← mkAppM ``side_lo #[p, h]⟩
    else if ← withReducible (isDefEq a x) then
      if let some (q, p) ← ratOf b then
        if (hi.map (fun l => decide (q < l.q))).getD true then
          hi := some ⟨q, ← mkAppM ``side_hi #[p, h]⟩
  return (lo, hi)

/-- refute the hypotheses `goal` and `extra`, whose variables are bounded in the context -/
def runRefute (prec depth : ℕ) (hyps : List (Bool × Expr × Expr × Expr)) : MetaM Expr := do
  let lR := mkApp (mkConst ``List [Level.zero]) (mkConst ``Real)
  let mut ctx : List (Bool × Expr × Expr × Expr) := []
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isProp d.type then ctx := (← ineqs d.toExpr) ++ ctx
  let ctx' := ctx
  withLocalDeclD `v lR fun v => do
    let go : ReifyM (List (Bool × Expr × Expr × Expr × Expr × Expr × Expr)) :=
      hyps.mapM fun (st, a, b, h) => do
        let (ea, pa) ← reify v a
        let (eb, pb) ← reify v b
        return (st, ea, eb, h, pa, pb, v)
    let (cs, atoms) ← go.run #[]
    let mut sides : Expr := mkConst ``Sides.nil
    let mut box : Expr := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Side)
    let mut vec : Expr := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Real)
    for x in atoms.reverse do
      let (lo, hi) ← findBounds x ctx'
      let some lo := lo | throwError "num_bound: no numerical lower bound found for {x}"
      let some hi := hi | throwError "num_bound: no numerical upper bound found for {x}"
      let args := #[toExpr lo.q.num, toExpr hi.q.num, toExpr lo.q.den, toExpr hi.q.den]
      sides := mkAppN (mkConst ``Sides.cons) (args ++ #[x, box, vec,
        ← mkEqRefl (mkConst ``Bool.true), ← mkEqRefl (mkConst ``Bool.true), lo.pf, hi.pf, sides])
      box := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Side)
        (mkApp4 (mkConst ``Side.mk) args[0]! args[2]! args[1]! args[3]!) box
      vec := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Real) x vec
    let claimT := mkConst ``Claim
    let mut clist := mkApp (mkConst ``List.nil [Level.zero]) claimT
    let mut fails := mkApp (mkConst ``AllFail.nil) vec
    for (st, ea, eb, h, pa, pb, _) in cs.reverse do
      let pa := pa.replaceFVar v vec
      let pb := pb.replaceFVar v vec
      fails := mkAppN (mkConst (if st then ``AllFail.lt else ``AllFail.le))
        #[vec, clist, ea, eb, ← inferRhs pa, ← inferRhs pb, h, pa, pb, fails]
      let cl := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Bool) (mkConst ``E)
        (toExpr (!st)) (mkApp2 (mkConst ``E.sub) ea eb)
      clist := mkApp3 (mkConst ``List.cons [Level.zero]) claimT cl clist
    -- the statement as it occurs in `refute`
    let part := mkAppN (mkConst ``refute) #[toExpr prec, toExpr depth, clist, box, vec, sides, fails]
    let .forallE _ ty _ _ ← whnfR (← inferType part) | throwError "num_bound: internal error"
    let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let lem ← try withOptions (Elab.async.set · false) (mkAuxLemma [] ty pf)
      catch _ => throwError "num_bound: interval arithmetic did not decide this. \
        Check the claim numerically, or raise `depth` or `prec`, or list more hypotheses."
    return mkApp part (mkConst lem)
where
  inferRhs (p : Expr) : MetaM Expr := do
    let some (_, _, r) := (← instantiateMVars (← inferType p)).eq? | throwError "num_bound: internal error"
    return r

syntax numBoundOpt := atomic(" (" (&"prec" <|> &"depth") " := ") num ")"
syntax (name := numBound) "num_bound" numBoundOpt* (" [" term,* "]")? : tactic

/-- value of the option `(name := n)` -/
def getOpt (name : String) (dflt : ℕ) (os : Array (TSyntax ``numBoundOpt)) : ℕ := Id.run do
  for o in os do
    if o.raw[0][1].getAtomVal == name then return (o.raw[1].isNatLit?).getD dflt
  return dflt

partial def numBoundCore (prec depth : ℕ) (extra : List Expr) (g : MVarId) : MetaM Unit :=
  g.withContext do
  let g ← g.replaceTargetDefEq (← instantiateMVars (← g.getType)).consumeMData
  let t ← g.getType
  let ex := (← extra.mapM ineqs).flatten
  match t.getAppFnArgs with
  | (``And, _) =>
    for g' in ← g.constructor do numBoundCore prec depth extra g'
  | (``False, _) => g.assign (← runRefute prec depth ex)
  | (``Ne, _) =>
    let s ← saveState
    try
      let [g'] ← g.apply (← mkConstWithFreshMVarLevels ``ne_of_lt) | throwError "num_bound"
      numBoundCore prec depth extra g'
    catch _ =>
      s.restore
      let [g'] ← g.apply (← mkConstWithFreshMVarLevels ``ne_of_gt) | throwError "num_bound"
      numBoundCore prec depth extra g'
  | (n, #[_, _, _, _]) =>
    let lem := match n with
      | ``LE.le => ``le_of_not_gt
      | ``GE.ge => ``le_of_not_gt
      | ``LT.lt => ``lt_of_not_ge
      | ``GT.gt => ``lt_of_not_ge
      | _ => .anonymous
    if lem.isAnonymous then throwError "num_bound: unsupported goal {t}"
    let [g'] ← g.apply (← mkConstWithFreshMVarLevels lem) | throwError "num_bound: unsupported goal"
    let (f, g') ← g'.intro `h
    g'.withContext do
      let some h ← asIneq (.fvar f) | throwError "num_bound: the goal is not about real numbers"
      -- the negated goal comes first
      g'.assign (← runRefute prec depth (h :: ex))
  | _ =>
    let t' ← whnfR t
    if t' == t then throwError "num_bound: unsupported goal {t}"
    numBoundCore prec depth extra (← g.replaceTargetDefEq t')

elab_rules : tactic
  | `(tactic| num_bound $os:numBoundOpt* $[[$hs,*]]?) => withMainContext do
    let prec := getOpt "prec" 64 os
    let depth := getOpt "depth" 16 os
    let extra ← match hs with
      | none => pure []
      | some hs => hs.getElems.toList.mapM fun h => do
        let e ← elabTerm h none
        instantiateMVars e
    let g ← getMainGoal
    let (_, g) ← g.intros
    replaceMainGoal [g]
    liftMetaFinishingTactic (numBoundCore prec depth extra)

end

end KeplerHand.Num
