module

public import KeplerHand.Ch18Mixed
public import KeplerHand.Ch18Edge

/-! Chapters 18 and 19. `KeplerHand.Ch18.longRange`, `liftAngle`, `extraLift` (Chapter 18, with the
table in `Ch18Mixed.lean`) and `edgeRay` (Chapter 19) prove the contracts `LongRange`, `LiftAngle`,
`EdgeRay` of `LongDefs`.

| Chapter 19 | Lean |
|---|---|
| Section 1, `U ≥ Û` | `edgeU_ge` (`eF` is `Û/(√2 λ²)`, `eH` is `H`, `kap` the coefficient of `d²`) |
| Section 2, `H''` and `H'''` | `eH2`, `eH3`, `deH1`, `deH2`, `eH2_le`, `eH3_nonneg` |
| Section 2, a line of constant `s` | `eF_line` |
| Section 2, the two rays | `ray`, `eF_ray` |
| Section 2, the lemma | `eF_draw`, `edgeRay` |
| "Implementation" | `entA_eq`, `entB_eq`, `edgeMix_eq` | -/

@[expose] public section

