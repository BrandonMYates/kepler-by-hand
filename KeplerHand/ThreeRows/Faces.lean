module

public import KeplerHand.ThreeRows.Main
public import KeplerHand.Contracts.ThreeRowsFaces

/-! Section 6 of Chapter 9: the test of Chapter 10 for the seven faces, in all 33 orders (generated). -/

@[expose] public section

open Real
namespace KeplerHand.Ch9
open ThreeRows

theorem all3 {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ i, p i := by
  intro i; fin_cases i; exacts [h0, h1, h2]

theorem rACXAa : Rows (6985/10000) (0/10000) (2700/10000) (-300/10000) (0/10000) (0/10000) (0/10000) 0.59 (-1316/10000) := by
  unfold Rows Row; norm_num
theorem rACXAb : Rows (6985/10000) (0/10000) (2700/10000) (-300/10000) (0/10000) (0/10000) (0/10000) 1 (-1316/10000) := by
  unfold Rows Row; norm_num
theorem rACXCa : Rows (12849/10000) (8853/10000) (-400/10000) (2800/10000) (0/10000) (0/10000) (0/10000) 0.59 (742/10000) := by
  unfold Rows Row; norm_num
theorem rACXCb : Rows (12849/10000) (8853/10000) (-400/10000) (2800/10000) (0/10000) (0/10000) (0/10000) 1 (742/10000) := by
  unfold Rows Row; norm_num
theorem rACXXa : Rows (16154/10000) (12353/10000) (100/10000) (2300/10000) (4561/10000) (2132/10000) (326/10000) 0.59 (2686/10000) := by
  unfold Rows Row; norm_num
theorem rACXXb : Rows (16154/10000) (12353/10000) (100/10000) (2300/10000) (4561/10000) (2132/10000) (326/10000) 1 (3621/10000) := by
  unfold Rows Row; norm_num
theorem rABCAa : Rows (13998/10000) (390/10000) (4500/10000) (1700/10000) (3873/10000) (-2499/10000) (-194/10000) 0.59 (-318/10000) := by
  unfold Rows Row; norm_num
theorem rABCAb : Rows (13998/10000) (390/10000) (4500/10000) (1700/10000) (3873/10000) (-2499/10000) (-194/10000) 1 (435/10000) := by
  unfold Rows Row; norm_num
theorem rABCBa : Rows (16154/10000) (12353/10000) (-1600/10000) (7800/10000) (-4561/10000) (-2132/10000) (-326/10000) 0.59 (-1157/10000) := by
  unfold Rows Row; norm_num
theorem rABCBb : Rows (16154/10000) (12353/10000) (-1600/10000) (7800/10000) (-4561/10000) (-2132/10000) (-326/10000) 1 (-3665/10000) := by
  unfold Rows Row; norm_num
theorem rABCCa : Rows (19862/10000) (11813/10000) (3300/10000) (2900/10000) (3831/10000) (3328/10000) (-1131/10000) 0.59 (1855/10000) := by
  unfold Rows Row; norm_num
theorem rABCCb : Rows (19862/10000) (11813/10000) (3300/10000) (2900/10000) (3831/10000) (3328/10000) (-1131/10000) 1 (3564/10000) := by
  unfold Rows Row; norm_num
theorem rABEAa : Rows (19523/10000) (3754/10000) (3300/10000) (5000/10000) (2090/10000) (3279/10000) (-1876/10000) 0.59 (2193/10000) := by
  unfold Rows Row; norm_num
theorem rABEAb : Rows (19523/10000) (3754/10000) (3300/10000) (5000/10000) (2090/10000) (3279/10000) (-1876/10000) 1 (2622/10000) := by
  unfold Rows Row; norm_num
theorem rABEBa : Rows (21679/10000) (7855/10000) (4500/10000) (3800/10000) (0/10000) (0/10000) (0/10000) 0.59 (737/10000) := by
  unfold Rows Row; norm_num
theorem rABEBb : Rows (21679/10000) (7855/10000) (4500/10000) (3800/10000) (0/10000) (0/10000) (0/10000) 1 (737/10000) := by
  unfold Rows Row; norm_num
theorem rABEEa : Rows (19862/10000) (11813/10000) (500/10000) (7800/10000) (-3831/10000) (-3328/10000) (1131/10000) 0.59 (-723/10000) := by
  unfold Rows Row; norm_num
theorem rABEEb : Rows (19862/10000) (11813/10000) (500/10000) (7800/10000) (-3831/10000) (-3328/10000) (1131/10000) 1 (-3053/10000) := by
  unfold Rows Row; norm_num
theorem rBBCBa : Rows (13998/10000) (390/10000) (3200/10000) (2700/10000) (-3873/10000) (2499/10000) (194/10000) 0.59 (-1037/10000) := by
  unfold Rows Row; norm_num
theorem rBBCBb : Rows (13998/10000) (390/10000) (3200/10000) (2700/10000) (-3873/10000) (2499/10000) (194/10000) 1 (-1818/10000) := by
  unfold Rows Row; norm_num
theorem rBBCCa : Rows (17706/10000) (16913/10000) (-500/10000) (6400/10000) (5057/10000) (1880/10000) (57/10000) 0.59 (2430/10000) := by
  unfold Rows Row; norm_num
theorem rBBCCb : Rows (17706/10000) (16913/10000) (-500/10000) (6400/10000) (5057/10000) (1880/10000) (57/10000) 1 (3998/10000) := by
  unfold Rows Row; norm_num
theorem rBDEBa : Rows (22551/10000) (11747/10000) (3800/10000) (9500/10000) (2066/10000) (2458/10000) (-4196/10000) 0.59 (2445/10000) := by
  unfold Rows Row; norm_num
theorem rBDEBb : Rows (22551/10000) (11747/10000) (3800/10000) (9500/10000) (2066/10000) (2458/10000) (-4196/10000) 1 (2869/10000) := by
  unfold Rows Row; norm_num
theorem rBDEDa : Rows (19523/10000) (3754/10000) (4100/10000) (9200/10000) (-2090/10000) (-3279/10000) (1876/10000) 0.59 (-11/10000) := by
  unfold Rows Row; norm_num
theorem rBDEDb : Rows (19523/10000) (3754/10000) (4100/10000) (9200/10000) (-2090/10000) (-3279/10000) (1876/10000) 1 (-650/10000) := by
  unfold Rows Row; norm_num
theorem rBDEEa : Rows (20734/10000) (8095/10000) (5400/10000) (7900/10000) (-1764/10000) (-586/10000) (-1717/10000) 0.59 (-1147/10000) := by
  unfold Rows Row; norm_num
theorem rBDEEb : Rows (20734/10000) (8095/10000) (5400/10000) (7900/10000) (-1764/10000) (-586/10000) (-1717/10000) 1 (-1512/10000) := by
  unfold Rows Row; norm_num
theorem rBBDBa : Rows (20734/10000) (8095/10000) (3500/10000) (-400/10000) (1764/10000) (586/10000) (1717/10000) 0.59 (1179/10000) := by
  unfold Rows Row; norm_num
theorem rBBDBb : Rows (20734/10000) (8095/10000) (3500/10000) (-400/10000) (1764/10000) (586/10000) (1717/10000) 1 (2562/10000) := by
  unfold Rows Row; norm_num
theorem rBBDDa : Rows (17706/10000) (16913/10000) (-3900/10000) (7000/10000) (-5057/10000) (-1880/10000) (-57/10000) 0.59 (-1981/10000) := by
  unfold Rows Row; norm_num
theorem rBBDDb : Rows (17706/10000) (16913/10000) (-3900/10000) (7000/10000) (-5057/10000) (-1880/10000) (-57/10000) 1 (-4786/10000) := by
  unfold Rows Row; norm_num
theorem rDDEDa : Rows (22551/10000) (11747/10000) (2200/10000) (6200/10000) (-2066/10000) (-2458/10000) (4196/10000) 0.59 (441/10000) := by
  unfold Rows Row; norm_num
theorem rDDEDb : Rows (22551/10000) (11747/10000) (2200/10000) (6200/10000) (-2066/10000) (-2458/10000) (4196/10000) 1 (-480/10000) := by
  unfold Rows Row; norm_num
theorem rDDEEa : Rows (23762/10000) (9728/10000) (4000/10000) (4400/10000) (0/10000) (0/10000) (0/10000) 0.59 (1233/10000) := by
  unfold Rows Row; norm_num
theorem rDDEEb : Rows (23762/10000) (9728/10000) (4000/10000) (4400/10000) (0/10000) (0/10000) (0/10000) 1 (1233/10000) := by
  unfold Rows Row; norm_num
theorem dACXw : (face .A .C .X).w = ![11009/10000, 5145/10000, 1840/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dACXg : (face .A .C .X).g = ![0/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dACXA : (face .A .C .X).A = ![0/10000, 8853/10000, 12353/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dACXD : (face .A .C .X).D = ![0/10000, 0/10000, 4561/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dACXE : (face .A .C .X).E = ![0/10000, 0/10000, 2132/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dACXH : (face .A .C .X).H = ![0/10000, 0/10000, 326/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tACX : Test (face .A .C .X).w (face .A .C .X).g (face .A .C .X).A (face .A .C .X).D (face .A .C .X).E (face .A .C .X).H ![2700/10000, (-400/10000), 100/10000] := by
  rw [dACXw, dACXg, dACXA, dACXD, dACXE, dACXH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-1316/10000), 742/10000, 2686/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rACXAa using 1 <;> norm_num
    · convert rACXCa using 1 <;> norm_num
    · convert rACXXa using 1 <;> norm_num
  · refine ⟨![(-1316/10000), 742/10000, 3621/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rACXAb using 1 <;> norm_num
    · convert rACXCb using 1 <;> norm_num
    · convert rACXXb using 1 <;> norm_num
theorem dAXCw : (face .A .X .C).w = ![11009/10000, 1840/10000, 5145/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dAXCg : (face .A .X .C).g = ![0/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dAXCA : (face .A .X .C).A = ![0/10000, 12353/10000, 8853/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dAXCD : (face .A .X .C).D = ![0/10000, 4561/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dAXCE : (face .A .X .C).E = ![0/10000, 2132/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dAXCH : (face .A .X .C).H = ![0/10000, 326/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tAXC : Test (face .A .X .C).w (face .A .X .C).g (face .A .X .C).A (face .A .X .C).D (face .A .X .C).E (face .A .X .C).H ![2700/10000, 100/10000, (-400/10000)] := by
  rw [dAXCw, dAXCg, dAXCA, dAXCD, dAXCE, dAXCH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-1316/10000), 2686/10000, 742/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rACXAa using 1 <;> norm_num
    · convert rACXXa using 1 <;> norm_num
    · convert rACXCa using 1 <;> norm_num
  · refine ⟨![(-1316/10000), 3621/10000, 742/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rACXAb using 1 <;> norm_num
    · convert rACXXb using 1 <;> norm_num
    · convert rACXCb using 1 <;> norm_num
theorem dCAXw : (face .C .A .X).w = ![5145/10000, 11009/10000, 1840/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCAXg : (face .C .A .X).g = ![0/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCAXA : (face .C .A .X).A = ![8853/10000, 0/10000, 12353/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCAXD : (face .C .A .X).D = ![0/10000, 0/10000, 4561/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCAXE : (face .C .A .X).E = ![0/10000, 0/10000, 2132/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCAXH : (face .C .A .X).H = ![0/10000, 0/10000, 326/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tCAX : Test (face .C .A .X).w (face .C .A .X).g (face .C .A .X).A (face .C .A .X).D (face .C .A .X).E (face .C .A .X).H ![(-400/10000), 2700/10000, 100/10000] := by
  rw [dCAXw, dCAXg, dCAXA, dCAXD, dCAXE, dCAXH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![742/10000, (-1316/10000), 2686/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rACXCa using 1 <;> norm_num
    · convert rACXAa using 1 <;> norm_num
    · convert rACXXa using 1 <;> norm_num
  · refine ⟨![742/10000, (-1316/10000), 3621/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rACXCb using 1 <;> norm_num
    · convert rACXAb using 1 <;> norm_num
    · convert rACXXb using 1 <;> norm_num
theorem dCXAw : (face .C .X .A).w = ![5145/10000, 1840/10000, 11009/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCXAg : (face .C .X .A).g = ![0/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCXAA : (face .C .X .A).A = ![8853/10000, 12353/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCXAD : (face .C .X .A).D = ![0/10000, 4561/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCXAE : (face .C .X .A).E = ![0/10000, 2132/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCXAH : (face .C .X .A).H = ![0/10000, 326/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tCXA : Test (face .C .X .A).w (face .C .X .A).g (face .C .X .A).A (face .C .X .A).D (face .C .X .A).E (face .C .X .A).H ![(-400/10000), 100/10000, 2700/10000] := by
  rw [dCXAw, dCXAg, dCXAA, dCXAD, dCXAE, dCXAH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![742/10000, 2686/10000, (-1316/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rACXCa using 1 <;> norm_num
    · convert rACXXa using 1 <;> norm_num
    · convert rACXAa using 1 <;> norm_num
  · refine ⟨![742/10000, 3621/10000, (-1316/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rACXCb using 1 <;> norm_num
    · convert rACXXb using 1 <;> norm_num
    · convert rACXAb using 1 <;> norm_num
theorem dXACw : (face .X .A .C).w = ![1840/10000, 11009/10000, 5145/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dXACg : (face .X .A .C).g = ![0/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dXACA : (face .X .A .C).A = ![12353/10000, 0/10000, 8853/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dXACD : (face .X .A .C).D = ![4561/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dXACE : (face .X .A .C).E = ![2132/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dXACH : (face .X .A .C).H = ![326/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tXAC : Test (face .X .A .C).w (face .X .A .C).g (face .X .A .C).A (face .X .A .C).D (face .X .A .C).E (face .X .A .C).H ![100/10000, 2700/10000, (-400/10000)] := by
  rw [dXACw, dXACg, dXACA, dXACD, dXACE, dXACH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![2686/10000, (-1316/10000), 742/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rACXXa using 1 <;> norm_num
    · convert rACXAa using 1 <;> norm_num
    · convert rACXCa using 1 <;> norm_num
  · refine ⟨![3621/10000, (-1316/10000), 742/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rACXXb using 1 <;> norm_num
    · convert rACXAb using 1 <;> norm_num
    · convert rACXCb using 1 <;> norm_num
theorem dXCAw : (face .X .C .A).w = ![1840/10000, 5145/10000, 11009/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dXCAg : (face .X .C .A).g = ![0/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dXCAA : (face .X .C .A).A = ![12353/10000, 8853/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dXCAD : (face .X .C .A).D = ![4561/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dXCAE : (face .X .C .A).E = ![2132/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dXCAH : (face .X .C .A).H = ![326/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tXCA : Test (face .X .C .A).w (face .X .C .A).g (face .X .C .A).A (face .X .C .A).D (face .X .C .A).E (face .X .C .A).H ![100/10000, (-400/10000), 2700/10000] := by
  rw [dXCAw, dXCAg, dXCAA, dXCAD, dXCAE, dXCAH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![2686/10000, 742/10000, (-1316/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rACXXa using 1 <;> norm_num
    · convert rACXCa using 1 <;> norm_num
    · convert rACXAa using 1 <;> norm_num
  · refine ⟨![3621/10000, 742/10000, (-1316/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rACXXb using 1 <;> norm_num
    · convert rACXCb using 1 <;> norm_num
    · convert rACXAb using 1 <;> norm_num
theorem dABCw : (face .A .B .C).w = ![11009/10000, 11956/10000, 5145/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dABCg : (face .A .B .C).g = ![0/10000, 3103/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dABCA : (face .A .B .C).A = ![390/10000, 12353/10000, 11813/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dABCD : (face .A .B .C).D = ![3873/10000, (-4561/10000), 3831/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dABCE : (face .A .B .C).E = ![(-2499/10000), (-2132/10000), 3328/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dABCH : (face .A .B .C).H = ![(-194/10000), (-326/10000), (-1131/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tABC : Test (face .A .B .C).w (face .A .B .C).g (face .A .B .C).A (face .A .B .C).D (face .A .B .C).E (face .A .B .C).H ![4500/10000, (-1600/10000), 3300/10000] := by
  rw [dABCw, dABCg, dABCA, dABCD, dABCE, dABCH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-318/10000), (-1157/10000), 1855/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABCAa using 1 <;> norm_num
    · convert rABCBa using 1 <;> norm_num
    · convert rABCCa using 1 <;> norm_num
  · refine ⟨![435/10000, (-3665/10000), 3564/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABCAb using 1 <;> norm_num
    · convert rABCBb using 1 <;> norm_num
    · convert rABCCb using 1 <;> norm_num
theorem dACBw : (face .A .C .B).w = ![11009/10000, 5145/10000, 11956/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dACBg : (face .A .C .B).g = ![0/10000, 0/10000, 3103/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dACBA : (face .A .C .B).A = ![390/10000, 11813/10000, 12353/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dACBD : (face .A .C .B).D = ![3873/10000, 3831/10000, (-4561/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dACBE : (face .A .C .B).E = ![(-2499/10000), 3328/10000, (-2132/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dACBH : (face .A .C .B).H = ![(-194/10000), (-1131/10000), (-326/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tACB : Test (face .A .C .B).w (face .A .C .B).g (face .A .C .B).A (face .A .C .B).D (face .A .C .B).E (face .A .C .B).H ![4500/10000, 3300/10000, (-1600/10000)] := by
  rw [dACBw, dACBg, dACBA, dACBD, dACBE, dACBH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-318/10000), 1855/10000, (-1157/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABCAa using 1 <;> norm_num
    · convert rABCCa using 1 <;> norm_num
    · convert rABCBa using 1 <;> norm_num
  · refine ⟨![435/10000, 3564/10000, (-3665/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABCAb using 1 <;> norm_num
    · convert rABCCb using 1 <;> norm_num
    · convert rABCBb using 1 <;> norm_num
theorem dBACw : (face .B .A .C).w = ![11956/10000, 11009/10000, 5145/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBACg : (face .B .A .C).g = ![3103/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBACA : (face .B .A .C).A = ![12353/10000, 390/10000, 11813/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBACD : (face .B .A .C).D = ![(-4561/10000), 3873/10000, 3831/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBACE : (face .B .A .C).E = ![(-2132/10000), (-2499/10000), 3328/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBACH : (face .B .A .C).H = ![(-326/10000), (-194/10000), (-1131/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tBAC : Test (face .B .A .C).w (face .B .A .C).g (face .B .A .C).A (face .B .A .C).D (face .B .A .C).E (face .B .A .C).H ![(-1600/10000), 4500/10000, 3300/10000] := by
  rw [dBACw, dBACg, dBACA, dBACD, dBACE, dBACH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-1157/10000), (-318/10000), 1855/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABCBa using 1 <;> norm_num
    · convert rABCAa using 1 <;> norm_num
    · convert rABCCa using 1 <;> norm_num
  · refine ⟨![(-3665/10000), 435/10000, 3564/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABCBb using 1 <;> norm_num
    · convert rABCAb using 1 <;> norm_num
    · convert rABCCb using 1 <;> norm_num
theorem dBCAw : (face .B .C .A).w = ![11956/10000, 5145/10000, 11009/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBCAg : (face .B .C .A).g = ![3103/10000, 0/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBCAA : (face .B .C .A).A = ![12353/10000, 11813/10000, 390/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBCAD : (face .B .C .A).D = ![(-4561/10000), 3831/10000, 3873/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBCAE : (face .B .C .A).E = ![(-2132/10000), 3328/10000, (-2499/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBCAH : (face .B .C .A).H = ![(-326/10000), (-1131/10000), (-194/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tBCA : Test (face .B .C .A).w (face .B .C .A).g (face .B .C .A).A (face .B .C .A).D (face .B .C .A).E (face .B .C .A).H ![(-1600/10000), 3300/10000, 4500/10000] := by
  rw [dBCAw, dBCAg, dBCAA, dBCAD, dBCAE, dBCAH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-1157/10000), 1855/10000, (-318/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABCBa using 1 <;> norm_num
    · convert rABCCa using 1 <;> norm_num
    · convert rABCAa using 1 <;> norm_num
  · refine ⟨![(-3665/10000), 3564/10000, 435/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABCBb using 1 <;> norm_num
    · convert rABCCb using 1 <;> norm_num
    · convert rABCAb using 1 <;> norm_num
theorem dCABw : (face .C .A .B).w = ![5145/10000, 11009/10000, 11956/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCABg : (face .C .A .B).g = ![0/10000, 0/10000, 3103/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCABA : (face .C .A .B).A = ![11813/10000, 390/10000, 12353/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCABD : (face .C .A .B).D = ![3831/10000, 3873/10000, (-4561/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCABE : (face .C .A .B).E = ![3328/10000, (-2499/10000), (-2132/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCABH : (face .C .A .B).H = ![(-1131/10000), (-194/10000), (-326/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tCAB : Test (face .C .A .B).w (face .C .A .B).g (face .C .A .B).A (face .C .A .B).D (face .C .A .B).E (face .C .A .B).H ![3300/10000, 4500/10000, (-1600/10000)] := by
  rw [dCABw, dCABg, dCABA, dCABD, dCABE, dCABH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![1855/10000, (-318/10000), (-1157/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABCCa using 1 <;> norm_num
    · convert rABCAa using 1 <;> norm_num
    · convert rABCBa using 1 <;> norm_num
  · refine ⟨![3564/10000, 435/10000, (-3665/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABCCb using 1 <;> norm_num
    · convert rABCAb using 1 <;> norm_num
    · convert rABCBb using 1 <;> norm_num
theorem dCBAw : (face .C .B .A).w = ![5145/10000, 11956/10000, 11009/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCBAg : (face .C .B .A).g = ![0/10000, 3103/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCBAA : (face .C .B .A).A = ![11813/10000, 12353/10000, 390/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCBAD : (face .C .B .A).D = ![3831/10000, (-4561/10000), 3873/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCBAE : (face .C .B .A).E = ![3328/10000, (-2132/10000), (-2499/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCBAH : (face .C .B .A).H = ![(-1131/10000), (-326/10000), (-194/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tCBA : Test (face .C .B .A).w (face .C .B .A).g (face .C .B .A).A (face .C .B .A).D (face .C .B .A).E (face .C .B .A).H ![3300/10000, (-1600/10000), 4500/10000] := by
  rw [dCBAw, dCBAg, dCBAA, dCBAD, dCBAE, dCBAH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![1855/10000, (-1157/10000), (-318/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABCCa using 1 <;> norm_num
    · convert rABCBa using 1 <;> norm_num
    · convert rABCAa using 1 <;> norm_num
  · refine ⟨![3564/10000, (-3665/10000), 435/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABCCb using 1 <;> norm_num
    · convert rABCBb using 1 <;> norm_num
    · convert rABCAb using 1 <;> norm_num
theorem dABEw : (face .A .B .E).w = ![11009/10000, 11956/10000, 14708/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dABEg : (face .A .B .E).g = ![0/10000, 3103/10000, 4038/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dABEA : (face .A .B .E).A = ![3754/10000, 7855/10000, 11813/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dABED : (face .A .B .E).D = ![2090/10000, 0/10000, (-3831/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dABEE : (face .A .B .E).E = ![3279/10000, 0/10000, (-3328/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dABEH : (face .A .B .E).H = ![(-1876/10000), 0/10000, 1131/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tABE : Test (face .A .B .E).w (face .A .B .E).g (face .A .B .E).A (face .A .B .E).D (face .A .B .E).E (face .A .B .E).H ![3300/10000, 4500/10000, 500/10000] := by
  rw [dABEw, dABEg, dABEA, dABED, dABEE, dABEH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![2193/10000, 737/10000, (-723/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABEAa using 1 <;> norm_num
    · convert rABEBa using 1 <;> norm_num
    · convert rABEEa using 1 <;> norm_num
  · refine ⟨![2622/10000, 737/10000, (-3053/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABEAb using 1 <;> norm_num
    · convert rABEBb using 1 <;> norm_num
    · convert rABEEb using 1 <;> norm_num
theorem dAEBw : (face .A .E .B).w = ![11009/10000, 14708/10000, 11956/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dAEBg : (face .A .E .B).g = ![0/10000, 4038/10000, 3103/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dAEBA : (face .A .E .B).A = ![3754/10000, 11813/10000, 7855/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dAEBD : (face .A .E .B).D = ![2090/10000, (-3831/10000), 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dAEBE : (face .A .E .B).E = ![3279/10000, (-3328/10000), 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dAEBH : (face .A .E .B).H = ![(-1876/10000), 1131/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tAEB : Test (face .A .E .B).w (face .A .E .B).g (face .A .E .B).A (face .A .E .B).D (face .A .E .B).E (face .A .E .B).H ![3300/10000, 500/10000, 4500/10000] := by
  rw [dAEBw, dAEBg, dAEBA, dAEBD, dAEBE, dAEBH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![2193/10000, (-723/10000), 737/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABEAa using 1 <;> norm_num
    · convert rABEEa using 1 <;> norm_num
    · convert rABEBa using 1 <;> norm_num
  · refine ⟨![2622/10000, (-3053/10000), 737/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABEAb using 1 <;> norm_num
    · convert rABEEb using 1 <;> norm_num
    · convert rABEBb using 1 <;> norm_num
theorem dBAEw : (face .B .A .E).w = ![11956/10000, 11009/10000, 14708/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBAEg : (face .B .A .E).g = ![3103/10000, 0/10000, 4038/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBAEA : (face .B .A .E).A = ![7855/10000, 3754/10000, 11813/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBAED : (face .B .A .E).D = ![0/10000, 2090/10000, (-3831/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBAEE : (face .B .A .E).E = ![0/10000, 3279/10000, (-3328/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBAEH : (face .B .A .E).H = ![0/10000, (-1876/10000), 1131/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tBAE : Test (face .B .A .E).w (face .B .A .E).g (face .B .A .E).A (face .B .A .E).D (face .B .A .E).E (face .B .A .E).H ![4500/10000, 3300/10000, 500/10000] := by
  rw [dBAEw, dBAEg, dBAEA, dBAED, dBAEE, dBAEH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![737/10000, 2193/10000, (-723/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABEBa using 1 <;> norm_num
    · convert rABEAa using 1 <;> norm_num
    · convert rABEEa using 1 <;> norm_num
  · refine ⟨![737/10000, 2622/10000, (-3053/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABEBb using 1 <;> norm_num
    · convert rABEAb using 1 <;> norm_num
    · convert rABEEb using 1 <;> norm_num
theorem dBEAw : (face .B .E .A).w = ![11956/10000, 14708/10000, 11009/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBEAg : (face .B .E .A).g = ![3103/10000, 4038/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBEAA : (face .B .E .A).A = ![7855/10000, 11813/10000, 3754/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBEAD : (face .B .E .A).D = ![0/10000, (-3831/10000), 2090/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBEAE : (face .B .E .A).E = ![0/10000, (-3328/10000), 3279/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBEAH : (face .B .E .A).H = ![0/10000, 1131/10000, (-1876/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tBEA : Test (face .B .E .A).w (face .B .E .A).g (face .B .E .A).A (face .B .E .A).D (face .B .E .A).E (face .B .E .A).H ![4500/10000, 500/10000, 3300/10000] := by
  rw [dBEAw, dBEAg, dBEAA, dBEAD, dBEAE, dBEAH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![737/10000, (-723/10000), 2193/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABEBa using 1 <;> norm_num
    · convert rABEEa using 1 <;> norm_num
    · convert rABEAa using 1 <;> norm_num
  · refine ⟨![737/10000, (-3053/10000), 2622/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABEBb using 1 <;> norm_num
    · convert rABEEb using 1 <;> norm_num
    · convert rABEAb using 1 <;> norm_num
theorem dEABw : (face .E .A .B).w = ![14708/10000, 11009/10000, 11956/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEABg : (face .E .A .B).g = ![4038/10000, 0/10000, 3103/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEABA : (face .E .A .B).A = ![11813/10000, 3754/10000, 7855/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEABD : (face .E .A .B).D = ![(-3831/10000), 2090/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEABE : (face .E .A .B).E = ![(-3328/10000), 3279/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEABH : (face .E .A .B).H = ![1131/10000, (-1876/10000), 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tEAB : Test (face .E .A .B).w (face .E .A .B).g (face .E .A .B).A (face .E .A .B).D (face .E .A .B).E (face .E .A .B).H ![500/10000, 3300/10000, 4500/10000] := by
  rw [dEABw, dEABg, dEABA, dEABD, dEABE, dEABH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-723/10000), 2193/10000, 737/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABEEa using 1 <;> norm_num
    · convert rABEAa using 1 <;> norm_num
    · convert rABEBa using 1 <;> norm_num
  · refine ⟨![(-3053/10000), 2622/10000, 737/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABEEb using 1 <;> norm_num
    · convert rABEAb using 1 <;> norm_num
    · convert rABEBb using 1 <;> norm_num
theorem dEBAw : (face .E .B .A).w = ![14708/10000, 11956/10000, 11009/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEBAg : (face .E .B .A).g = ![4038/10000, 3103/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEBAA : (face .E .B .A).A = ![11813/10000, 7855/10000, 3754/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEBAD : (face .E .B .A).D = ![(-3831/10000), 0/10000, 2090/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEBAE : (face .E .B .A).E = ![(-3328/10000), 0/10000, 3279/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEBAH : (face .E .B .A).H = ![1131/10000, 0/10000, (-1876/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tEBA : Test (face .E .B .A).w (face .E .B .A).g (face .E .B .A).A (face .E .B .A).D (face .E .B .A).E (face .E .B .A).H ![500/10000, 4500/10000, 3300/10000] := by
  rw [dEBAw, dEBAg, dEBAA, dEBAD, dEBAE, dEBAH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-723/10000), 737/10000, 2193/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABEEa using 1 <;> norm_num
    · convert rABEBa using 1 <;> norm_num
    · convert rABEAa using 1 <;> norm_num
  · refine ⟨![(-3053/10000), 737/10000, 2622/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rABEEb using 1 <;> norm_num
    · convert rABEBb using 1 <;> norm_num
    · convert rABEAb using 1 <;> norm_num
theorem dBBCw : (face .B .B .C).w = ![11956/10000, 11956/10000, 5145/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBBCg : (face .B .B .C).g = ![3103/10000, 3103/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBBCA : (face .B .B .C).A = ![390/10000, 390/10000, 16913/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBBCD : (face .B .B .C).D = ![(-3873/10000), (-3873/10000), 5057/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBBCE : (face .B .B .C).E = ![2499/10000, 2499/10000, 1880/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBBCH : (face .B .B .C).H = ![194/10000, 194/10000, 57/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tBBC : Test (face .B .B .C).w (face .B .B .C).g (face .B .B .C).A (face .B .B .C).D (face .B .B .C).E (face .B .B .C).H ![3200/10000, 3200/10000, (-500/10000)] := by
  rw [dBBCw, dBBCg, dBBCA, dBBCD, dBBCE, dBBCH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-1037/10000), (-1037/10000), 2430/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBBCBa using 1 <;> norm_num
    · convert rBBCBa using 1 <;> norm_num
    · convert rBBCCa using 1 <;> norm_num
  · refine ⟨![(-1818/10000), (-1818/10000), 3998/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBBCBb using 1 <;> norm_num
    · convert rBBCBb using 1 <;> norm_num
    · convert rBBCCb using 1 <;> norm_num
theorem dBCBw : (face .B .C .B).w = ![11956/10000, 5145/10000, 11956/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBCBg : (face .B .C .B).g = ![3103/10000, 0/10000, 3103/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBCBA : (face .B .C .B).A = ![390/10000, 16913/10000, 390/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBCBD : (face .B .C .B).D = ![(-3873/10000), 5057/10000, (-3873/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBCBE : (face .B .C .B).E = ![2499/10000, 1880/10000, 2499/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBCBH : (face .B .C .B).H = ![194/10000, 57/10000, 194/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tBCB : Test (face .B .C .B).w (face .B .C .B).g (face .B .C .B).A (face .B .C .B).D (face .B .C .B).E (face .B .C .B).H ![3200/10000, (-500/10000), 3200/10000] := by
  rw [dBCBw, dBCBg, dBCBA, dBCBD, dBCBE, dBCBH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-1037/10000), 2430/10000, (-1037/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBBCBa using 1 <;> norm_num
    · convert rBBCCa using 1 <;> norm_num
    · convert rBBCBa using 1 <;> norm_num
  · refine ⟨![(-1818/10000), 3998/10000, (-1818/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBBCBb using 1 <;> norm_num
    · convert rBBCCb using 1 <;> norm_num
    · convert rBBCBb using 1 <;> norm_num
theorem dCBBw : (face .C .B .B).w = ![5145/10000, 11956/10000, 11956/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCBBg : (face .C .B .B).g = ![0/10000, 3103/10000, 3103/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCBBA : (face .C .B .B).A = ![16913/10000, 390/10000, 390/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCBBD : (face .C .B .B).D = ![5057/10000, (-3873/10000), (-3873/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCBBE : (face .C .B .B).E = ![1880/10000, 2499/10000, 2499/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dCBBH : (face .C .B .B).H = ![57/10000, 194/10000, 194/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tCBB : Test (face .C .B .B).w (face .C .B .B).g (face .C .B .B).A (face .C .B .B).D (face .C .B .B).E (face .C .B .B).H ![(-500/10000), 3200/10000, 3200/10000] := by
  rw [dCBBw, dCBBg, dCBBA, dCBBD, dCBBE, dCBBH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![2430/10000, (-1037/10000), (-1037/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBBCCa using 1 <;> norm_num
    · convert rBBCBa using 1 <;> norm_num
    · convert rBBCBa using 1 <;> norm_num
  · refine ⟨![3998/10000, (-1818/10000), (-1818/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBBCCb using 1 <;> norm_num
    · convert rBBCBb using 1 <;> norm_num
    · convert rBBCBb using 1 <;> norm_num
theorem dBDEw : (face .B .D .E).w = ![11956/10000, 15342/10000, 14708/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBDEg : (face .B .D .E).g = ![3103/10000, 3461/10000, 4038/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBDEA : (face .B .D .E).A = ![11747/10000, 3754/10000, 8095/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBDED : (face .B .D .E).D = ![2066/10000, (-2090/10000), (-1764/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBDEE : (face .B .D .E).E = ![2458/10000, (-3279/10000), (-586/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBDEH : (face .B .D .E).H = ![(-4196/10000), 1876/10000, (-1717/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tBDE : Test (face .B .D .E).w (face .B .D .E).g (face .B .D .E).A (face .B .D .E).D (face .B .D .E).E (face .B .D .E).H ![3800/10000, 4100/10000, 5400/10000] := by
  rw [dBDEw, dBDEg, dBDEA, dBDED, dBDEE, dBDEH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![2445/10000, (-11/10000), (-1147/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBDEBa using 1 <;> norm_num
    · convert rBDEDa using 1 <;> norm_num
    · convert rBDEEa using 1 <;> norm_num
  · refine ⟨![2869/10000, (-650/10000), (-1512/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBDEBb using 1 <;> norm_num
    · convert rBDEDb using 1 <;> norm_num
    · convert rBDEEb using 1 <;> norm_num
theorem dBEDw : (face .B .E .D).w = ![11956/10000, 14708/10000, 15342/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBEDg : (face .B .E .D).g = ![3103/10000, 4038/10000, 3461/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBEDA : (face .B .E .D).A = ![11747/10000, 8095/10000, 3754/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBEDD : (face .B .E .D).D = ![2066/10000, (-1764/10000), (-2090/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBEDE : (face .B .E .D).E = ![2458/10000, (-586/10000), (-3279/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBEDH : (face .B .E .D).H = ![(-4196/10000), (-1717/10000), 1876/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tBED : Test (face .B .E .D).w (face .B .E .D).g (face .B .E .D).A (face .B .E .D).D (face .B .E .D).E (face .B .E .D).H ![3800/10000, 5400/10000, 4100/10000] := by
  rw [dBEDw, dBEDg, dBEDA, dBEDD, dBEDE, dBEDH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![2445/10000, (-1147/10000), (-11/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBDEBa using 1 <;> norm_num
    · convert rBDEEa using 1 <;> norm_num
    · convert rBDEDa using 1 <;> norm_num
  · refine ⟨![2869/10000, (-1512/10000), (-650/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBDEBb using 1 <;> norm_num
    · convert rBDEEb using 1 <;> norm_num
    · convert rBDEDb using 1 <;> norm_num
theorem dDBEw : (face .D .B .E).w = ![15342/10000, 11956/10000, 14708/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDBEg : (face .D .B .E).g = ![3461/10000, 3103/10000, 4038/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDBEA : (face .D .B .E).A = ![3754/10000, 11747/10000, 8095/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDBED : (face .D .B .E).D = ![(-2090/10000), 2066/10000, (-1764/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDBEE : (face .D .B .E).E = ![(-3279/10000), 2458/10000, (-586/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDBEH : (face .D .B .E).H = ![1876/10000, (-4196/10000), (-1717/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tDBE : Test (face .D .B .E).w (face .D .B .E).g (face .D .B .E).A (face .D .B .E).D (face .D .B .E).E (face .D .B .E).H ![4100/10000, 3800/10000, 5400/10000] := by
  rw [dDBEw, dDBEg, dDBEA, dDBED, dDBEE, dDBEH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-11/10000), 2445/10000, (-1147/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBDEDa using 1 <;> norm_num
    · convert rBDEBa using 1 <;> norm_num
    · convert rBDEEa using 1 <;> norm_num
  · refine ⟨![(-650/10000), 2869/10000, (-1512/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBDEDb using 1 <;> norm_num
    · convert rBDEBb using 1 <;> norm_num
    · convert rBDEEb using 1 <;> norm_num
theorem dDEBw : (face .D .E .B).w = ![15342/10000, 14708/10000, 11956/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDEBg : (face .D .E .B).g = ![3461/10000, 4038/10000, 3103/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDEBA : (face .D .E .B).A = ![3754/10000, 8095/10000, 11747/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDEBD : (face .D .E .B).D = ![(-2090/10000), (-1764/10000), 2066/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDEBE : (face .D .E .B).E = ![(-3279/10000), (-586/10000), 2458/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDEBH : (face .D .E .B).H = ![1876/10000, (-1717/10000), (-4196/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tDEB : Test (face .D .E .B).w (face .D .E .B).g (face .D .E .B).A (face .D .E .B).D (face .D .E .B).E (face .D .E .B).H ![4100/10000, 5400/10000, 3800/10000] := by
  rw [dDEBw, dDEBg, dDEBA, dDEBD, dDEBE, dDEBH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-11/10000), (-1147/10000), 2445/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBDEDa using 1 <;> norm_num
    · convert rBDEEa using 1 <;> norm_num
    · convert rBDEBa using 1 <;> norm_num
  · refine ⟨![(-650/10000), (-1512/10000), 2869/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBDEDb using 1 <;> norm_num
    · convert rBDEEb using 1 <;> norm_num
    · convert rBDEBb using 1 <;> norm_num
theorem dEBDw : (face .E .B .D).w = ![14708/10000, 11956/10000, 15342/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEBDg : (face .E .B .D).g = ![4038/10000, 3103/10000, 3461/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEBDA : (face .E .B .D).A = ![8095/10000, 11747/10000, 3754/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEBDD : (face .E .B .D).D = ![(-1764/10000), 2066/10000, (-2090/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEBDE : (face .E .B .D).E = ![(-586/10000), 2458/10000, (-3279/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEBDH : (face .E .B .D).H = ![(-1717/10000), (-4196/10000), 1876/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tEBD : Test (face .E .B .D).w (face .E .B .D).g (face .E .B .D).A (face .E .B .D).D (face .E .B .D).E (face .E .B .D).H ![5400/10000, 3800/10000, 4100/10000] := by
  rw [dEBDw, dEBDg, dEBDA, dEBDD, dEBDE, dEBDH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-1147/10000), 2445/10000, (-11/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBDEEa using 1 <;> norm_num
    · convert rBDEBa using 1 <;> norm_num
    · convert rBDEDa using 1 <;> norm_num
  · refine ⟨![(-1512/10000), 2869/10000, (-650/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBDEEb using 1 <;> norm_num
    · convert rBDEBb using 1 <;> norm_num
    · convert rBDEDb using 1 <;> norm_num
theorem dEDBw : (face .E .D .B).w = ![14708/10000, 15342/10000, 11956/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEDBg : (face .E .D .B).g = ![4038/10000, 3461/10000, 3103/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEDBA : (face .E .D .B).A = ![8095/10000, 3754/10000, 11747/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEDBD : (face .E .D .B).D = ![(-1764/10000), (-2090/10000), 2066/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEDBE : (face .E .D .B).E = ![(-586/10000), (-3279/10000), 2458/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEDBH : (face .E .D .B).H = ![(-1717/10000), 1876/10000, (-4196/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tEDB : Test (face .E .D .B).w (face .E .D .B).g (face .E .D .B).A (face .E .D .B).D (face .E .D .B).E (face .E .D .B).H ![5400/10000, 4100/10000, 3800/10000] := by
  rw [dEDBw, dEDBg, dEDBA, dEDBD, dEDBE, dEDBH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-1147/10000), (-11/10000), 2445/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBDEEa using 1 <;> norm_num
    · convert rBDEDa using 1 <;> norm_num
    · convert rBDEBa using 1 <;> norm_num
  · refine ⟨![(-1512/10000), (-650/10000), 2869/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBDEEb using 1 <;> norm_num
    · convert rBDEDb using 1 <;> norm_num
    · convert rBDEBb using 1 <;> norm_num
theorem dBBDw : (face .B .B .D).w = ![11956/10000, 11956/10000, 15342/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBBDg : (face .B .B .D).g = ![3103/10000, 3103/10000, 3461/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBBDA : (face .B .B .D).A = ![8095/10000, 8095/10000, 16913/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBBDD : (face .B .B .D).D = ![1764/10000, 1764/10000, (-5057/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBBDE : (face .B .B .D).E = ![586/10000, 586/10000, (-1880/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBBDH : (face .B .B .D).H = ![1717/10000, 1717/10000, (-57/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tBBD : Test (face .B .B .D).w (face .B .B .D).g (face .B .B .D).A (face .B .B .D).D (face .B .B .D).E (face .B .B .D).H ![3500/10000, 3500/10000, (-3900/10000)] := by
  rw [dBBDw, dBBDg, dBBDA, dBBDD, dBBDE, dBBDH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![1179/10000, 1179/10000, (-1981/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBBDBa using 1 <;> norm_num
    · convert rBBDBa using 1 <;> norm_num
    · convert rBBDDa using 1 <;> norm_num
  · refine ⟨![2562/10000, 2562/10000, (-4786/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBBDBb using 1 <;> norm_num
    · convert rBBDBb using 1 <;> norm_num
    · convert rBBDDb using 1 <;> norm_num
theorem dBDBw : (face .B .D .B).w = ![11956/10000, 15342/10000, 11956/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBDBg : (face .B .D .B).g = ![3103/10000, 3461/10000, 3103/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBDBA : (face .B .D .B).A = ![8095/10000, 16913/10000, 8095/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBDBD : (face .B .D .B).D = ![1764/10000, (-5057/10000), 1764/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBDBE : (face .B .D .B).E = ![586/10000, (-1880/10000), 586/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dBDBH : (face .B .D .B).H = ![1717/10000, (-57/10000), 1717/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tBDB : Test (face .B .D .B).w (face .B .D .B).g (face .B .D .B).A (face .B .D .B).D (face .B .D .B).E (face .B .D .B).H ![3500/10000, (-3900/10000), 3500/10000] := by
  rw [dBDBw, dBDBg, dBDBA, dBDBD, dBDBE, dBDBH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![1179/10000, (-1981/10000), 1179/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBBDBa using 1 <;> norm_num
    · convert rBBDDa using 1 <;> norm_num
    · convert rBBDBa using 1 <;> norm_num
  · refine ⟨![2562/10000, (-4786/10000), 2562/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBBDBb using 1 <;> norm_num
    · convert rBBDDb using 1 <;> norm_num
    · convert rBBDBb using 1 <;> norm_num
theorem dDBBw : (face .D .B .B).w = ![15342/10000, 11956/10000, 11956/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDBBg : (face .D .B .B).g = ![3461/10000, 3103/10000, 3103/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDBBA : (face .D .B .B).A = ![16913/10000, 8095/10000, 8095/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDBBD : (face .D .B .B).D = ![(-5057/10000), 1764/10000, 1764/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDBBE : (face .D .B .B).E = ![(-1880/10000), 586/10000, 586/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDBBH : (face .D .B .B).H = ![(-57/10000), 1717/10000, 1717/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tDBB : Test (face .D .B .B).w (face .D .B .B).g (face .D .B .B).A (face .D .B .B).D (face .D .B .B).E (face .D .B .B).H ![(-3900/10000), 3500/10000, 3500/10000] := by
  rw [dDBBw, dDBBg, dDBBA, dDBBD, dDBBE, dDBBH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![(-1981/10000), 1179/10000, 1179/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBBDDa using 1 <;> norm_num
    · convert rBBDBa using 1 <;> norm_num
    · convert rBBDBa using 1 <;> norm_num
  · refine ⟨![(-4786/10000), 2562/10000, 2562/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rBBDDb using 1 <;> norm_num
    · convert rBBDBb using 1 <;> norm_num
    · convert rBBDBb using 1 <;> norm_num
theorem dDDEw : (face .D .D .E).w = ![15342/10000, 15342/10000, 14708/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDDEg : (face .D .D .E).g = ![3461/10000, 3461/10000, 4038/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDDEA : (face .D .D .E).A = ![11747/10000, 11747/10000, 9728/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDDED : (face .D .D .E).D = ![(-2066/10000), (-2066/10000), 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDDEE : (face .D .D .E).E = ![(-2458/10000), (-2458/10000), 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDDEH : (face .D .D .E).H = ![4196/10000, 4196/10000, 0/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tDDE : Test (face .D .D .E).w (face .D .D .E).g (face .D .D .E).A (face .D .D .E).D (face .D .D .E).E (face .D .D .E).H ![2200/10000, 2200/10000, 4000/10000] := by
  rw [dDDEw, dDDEg, dDDEA, dDDED, dDDEE, dDDEH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![441/10000, 441/10000, 1233/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rDDEDa using 1 <;> norm_num
    · convert rDDEDa using 1 <;> norm_num
    · convert rDDEEa using 1 <;> norm_num
  · refine ⟨![(-480/10000), (-480/10000), 1233/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rDDEDb using 1 <;> norm_num
    · convert rDDEDb using 1 <;> norm_num
    · convert rDDEEb using 1 <;> norm_num
theorem dDEDw : (face .D .E .D).w = ![15342/10000, 14708/10000, 15342/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDEDg : (face .D .E .D).g = ![3461/10000, 4038/10000, 3461/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDEDA : (face .D .E .D).A = ![11747/10000, 9728/10000, 11747/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDEDD : (face .D .E .D).D = ![(-2066/10000), 0/10000, (-2066/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDEDE : (face .D .E .D).E = ![(-2458/10000), 0/10000, (-2458/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dDEDH : (face .D .E .D).H = ![4196/10000, 0/10000, 4196/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tDED : Test (face .D .E .D).w (face .D .E .D).g (face .D .E .D).A (face .D .E .D).D (face .D .E .D).E (face .D .E .D).H ![2200/10000, 4000/10000, 2200/10000] := by
  rw [dDEDw, dDEDg, dDEDA, dDEDD, dDEDE, dDEDH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![441/10000, 1233/10000, 441/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rDDEDa using 1 <;> norm_num
    · convert rDDEEa using 1 <;> norm_num
    · convert rDDEDa using 1 <;> norm_num
  · refine ⟨![(-480/10000), 1233/10000, (-480/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rDDEDb using 1 <;> norm_num
    · convert rDDEEb using 1 <;> norm_num
    · convert rDDEDb using 1 <;> norm_num
theorem dEDDw : (face .E .D .D).w = ![14708/10000, 15342/10000, 15342/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEDDg : (face .E .D .D).g = ![4038/10000, 3461/10000, 3461/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEDDA : (face .E .D .D).A = ![9728/10000, 11747/10000, 11747/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEDDD : (face .E .D .D).D = ![0/10000, (-2066/10000), (-2066/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEDDE : (face .E .D .D).E = ![0/10000, (-2458/10000), (-2458/10000)] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem dEDDH : (face .E .D .D).H = ![0/10000, 4196/10000, 4196/10000] := by
  funext i; fin_cases i <;> norm_num [face, vert, edge, edge₀]
theorem tEDD : Test (face .E .D .D).w (face .E .D .D).g (face .E .D .D).A (face .E .D .D).D (face .E .D .D).E (face .E .D .D).H ![4000/10000, 2200/10000, 2200/10000] := by
  rw [dEDDw, dEDDg, dEDDA, dEDDD, dEDDE, dEDDH]
  refine ⟨all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, all3 ?_ ?_ ?_, ?_⟩
  iterate 9 norm_num
  iterate 3 (simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val]; norm_num [abs_of_nonneg, abs_of_nonpos, abs_div])
  rintro B (rfl | rfl)
  · refine ⟨![1233/10000, 441/10000, 441/10000], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rDDEEa using 1 <;> norm_num
    · convert rDDEDa using 1 <;> norm_num
    · convert rDDEDa using 1 <;> norm_num
  · refine ⟨![1233/10000, (-480/10000), (-480/10000)], by rw [Fin.sum_univ_three]; norm_num, all3 ?_ ?_ ?_⟩
    · convert rDDEEb using 1 <;> norm_num
    · convert rDDEDb using 1 <;> norm_num
    · convert rDDEDb using 1 <;> norm_num

theorem isFace_cases : ∀ x y z : Lab, IsFace x y z → (x, y, z) ∈ ([
    (.A, .C, .X), (.A, .X, .C), (.C, .A, .X), (.C, .X, .A), (.X, .A, .C), (.X, .C, .A), (.A, .B, .C), (.A, .C, .B), (.B, .A, .C), (.B, .C, .A), (.C, .A, .B), (.C, .B, .A), (.A, .B, .E), (.A, .E, .B), (.B, .A, .E), (.B, .E, .A), (.E, .A, .B), (.E, .B, .A), (.B, .B, .C), (.B, .C, .B), (.C, .B, .B), (.B, .D, .E), (.B, .E, .D), (.D, .B, .E), (.D, .E, .B), (.E, .B, .D), (.E, .D, .B), (.B, .B, .D), (.B, .D, .B), (.D, .B, .B), (.D, .D, .E), (.D, .E, .D), (.E, .D, .D)] : List (Lab × Lab × Lab)) := by decide

/-- the numerical test holds in every order of every face -/
theorem face_test : ∀ x y z : Lab, IsFace x y z → ∃ l, Test (face x y z).w (face x y z).g (face x y z).A
    (face x y z).D (face x y z).E (face x y z).H l := by
  intro x y z h
  have := isFace_cases x y z h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [⟨_, tACX⟩, ⟨_, tAXC⟩, ⟨_, tCAX⟩, ⟨_, tCXA⟩, ⟨_, tXAC⟩, ⟨_, tXCA⟩, ⟨_, tABC⟩, ⟨_, tACB⟩, ⟨_, tBAC⟩, ⟨_, tBCA⟩, ⟨_, tCAB⟩, ⟨_, tCBA⟩, ⟨_, tABE⟩, ⟨_, tAEB⟩, ⟨_, tBAE⟩, ⟨_, tBEA⟩, ⟨_, tEAB⟩, ⟨_, tEBA⟩, ⟨_, tBBC⟩, ⟨_, tBCB⟩, ⟨_, tCBB⟩, ⟨_, tBDE⟩, ⟨_, tBED⟩, ⟨_, tDBE⟩, ⟨_, tDEB⟩, ⟨_, tEBD⟩, ⟨_, tEDB⟩, ⟨_, tBBD⟩, ⟨_, tBDB⟩, ⟨_, tDBB⟩, ⟨_, tDDE⟩, ⟨_, tDED⟩, ⟨_, tEDD⟩]

theorem score_eq (F : Face) (t : Fin 3 → ℝ) :
    score F t 0 = zeroScore F.c F.w F.g F.A F.D F.E F.H t := by
  have e0 : gramM2 (t 0) (t 1) (t 2) = 2 * ((1 - t 0) * (1 - t 1) * (1 - t 2)) := rfl
  have e1 : gramM2 (t 1) (t 2) (t 0) = 2 * ((1 - t 0) * (1 - t 1) * (1 - t 2)) := by
    unfold gramM2; ring
  have e2 : gramM2 (t 2) (t 0) (t 1) = 2 * ((1 - t 0) * (1 - t 1) * (1 - t 2)) := by
    unfold gramM2; ring
  have h : (0.5 : ℝ) = 1 / 2 := by norm_num
  unfold score scoreWith zeroScore corner trans edgeT del yy pos rdot
  simp only [Fin.sum_univ_three, Fin.isValue, zero_add, Fin.reduceAdd, e0, e1, e2, h,
    Pi.zero_apply]
  ring

theorem shortFaces_of_motion (hM : Motion) : ShortFaces := by
  intro x y z hf t h1 h2 h3
  obtain ⟨l, hl⟩ := face_test x y z hf
  obtain ⟨t', a1, a2, a3, a4, a5, a6⟩ := hM (face x y z).c _ _ _ _ _ _ l t hl h1 h2 h3
  exact ⟨t', a1, a2, a3, a4, a5, by rw [score_eq, score_eq]; exact a6⟩

theorem shortFaces_of_trig (h63 : Height63) (hG : GramThreeRows) (hS : SgnArctan) : ShortFaces :=
  shortFaces_of_motion (motion_of_trig h63 hG hS)

end KeplerHand.Ch9
