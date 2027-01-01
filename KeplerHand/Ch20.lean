module

public import KeplerHand.Ch20.Combine

/-! Chapter 20 (`Fourth.tex`). `KeplerHand.Ch20.fourthNonpos : Long.FourthNonpos` is the lemma of the chapter.

| paper | Lean |
|---|---|
| "The five entries", the entries of `LongDefs` | `Ch20.dev_O`, `dev_A`, `dev_B`, `ent_OA`, `ent_OB` |
| the formula for `E` and its fourth derivative | `Ch20.EE`, `E4`, `EE_D4`, `edge_O`, `edge_A`, `edge_B`, `edge_M` |
| lower bound `12p⁴+15p³+18p²+11p`, monotonicity, `-E'''' > 1/4` | `good_of`, `E4_nonpos`, `E4_lt`, `entU_D4` |
| cosine rule | `d_ang1`, `d_ang2`, `d_ang3` |
| increments `β Z (H, 1.5 - J/S, -.5 + 4p/3 - J/S)` | `mix_1`, `mix_2` |
| the recurrence for numerators | `Nd.stepN`, `R_deriv` |
| the printed table of minima | `table`, and `good_O`, ..., `good_OB` |
| the four omitted rows | `omitted_A`, `omitted_OA` |
| the coefficients of `HZ`, at least `.041` | `h4_ok` |
| "Combining the estimates" | `row_good`, `O_le_mix`, `O_nonpos`, `Bs_ge`, `rows_le`, `loss_le` |
| the lemma, (2) | `fourthNonpos` | -/

@[expose] public section

