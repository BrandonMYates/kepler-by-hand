# Section 24, "Touching pairs": Lemma 24.1. Namespace KeplerHand.Cons.Exposed (Printed = ...Exposed.Printed)
| Printed | Lean |
|---|---|
| α = arccos(.63), b(t) | `Printed.alph`, `bfun` (Contracts/Cons.lean) |
| Lemma 24.1 | `ExposedArea`; `exposedArea` |
| Z_i by angular distances | `cell`, `Printed.cell_dist` |
| the Z_i cover the complement; overlap only in boundaries | `cells_cover`, `cells_overlap` |
| (eq:cellarea), both inequalities; value .94217… | `cellArea`; `cellarea_num`, `Printed.cellarea_value` |
| boundary: arcs of the α-circle and sides on bisecting great circles | `cell_eq`, `bdry`, `bdry_ok` |
| foot at distance ≥ π/6 | `Printed.leg_ge`, `Printed.foot_norm`, `Bdry.leg` |
| two directions with angle ≤ 2π/3; sin(π/6) ≤ sin R sin(π/3); R ≥ ρ₀ | `Printed.corner_angle`, `corner_sin`, `corner_ge`; used form `three_near` |
| sin ρ₀ = 1/√3, ρ₀ = A/2 | `sin_rho0`, `Printed.rho0_eq` |
| all other corners at distance α > ρ₀ | `Printed.corner_kinds`, `Printed.rho0_lt_alph` |
| a sector has area ∫(1 - cos R)dψ | `sector_area`, `region_area`, `Printed.F_cot` |
| R ≥ ρ₀: area ≥ (1 - cos ρ₀)t | `Printed.sector_far` |
| tan h = tan ρ cos t, tan R = tan h/cos ψ | `Printed.tan_R`, `H_eq` |
| area increases with ρ | `T_anti`, `Printed.area_increases` |
| cot t cot β = cos ρ₀ = √(2/3), area t + β - π/2 = b(t) | `Printed.second_angle`, `T_b`, `cos_rho0` |
| h = π/6 has hypotenuse ρ₀ at t = ρ₀; area ≥ b(ρ₀) + (1 - cos ρ₀)(t - ρ₀) | `Printed.hyp_rho0`, `T_sqrt3`, `Printed.long_tri` |
| b' formula, decreasing; b concave; b(0) = 0; b'(0) | `hasDerivAt_b`, `Printed.b_deriv_anti`, `b_concave`, `b_zero`, `b_deriv_zero` |
| six right triangles; b(ρ₀) = σ/6 | `Printed.six_triangles`, `b_rho0` |
| κ, ε, period ρ₀, concave, ≥ 0, zero at both ends | `kap`, `eps`, `eps_periodic`, `eps0_concave`, `eps_nonneg`, `eps0_zero`, `eps0_rho0` |
| ε(s+t) ≤ ε(s) + ε(t), both cases | `eps_add` (`conc_sub`) |
| every sector ≥ κt + ε(t), all three printed forms | `sector_tri`, `kap_eps_small`, `b_le`, `kap_eps_le`, `kap_eps_le'`, `kap_le` |
| 2π = 10ρ₀ + (2π - 5A), 0 < 2π - 5A < ρ₀ | `Printed.two_pi_split` |
| 2πκ + ε(2π) = 10b(ρ₀) + b(2π - 5A) | `Printed.total`, `kap_eps_two_pi`, `Bdry.area` |
| area < 4π - .94217d; 2.2026 at d = 11; growth .94217 | `Printed.exposed_lt` (d = 0: equality allowed), `Printed.last_numbers` |
