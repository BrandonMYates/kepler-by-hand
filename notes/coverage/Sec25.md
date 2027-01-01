# Section 25, Discussion (TeX lines 5061 to 5068), and Conclusion
`Intro/Margins.lean` (namespace `KeplerHand.Margins`).

| Printed | Lean | Status |
|---|---|---|
| fifteen or more leave .009 below twelve | `fifteen` | proved |
| least entry .000034 in the table of 2.8 | `fourteen_entry`, `fourteen_least` (over `Ch2C.table`) | proved |
| margin .00096 of the split icosahedron | `thirteen_margin`; .00096673 is `Ch9.Printed.excess` | proved |
| closest entry 10⁻⁷, BBD, three short sides, exact fractions | `closest_entry`, `Short.minTable`, `Short.closest` | proved for the table of 9.8: the next smallest entry there is 6·10⁻⁷ |
| 2·10⁻⁶, five contacts and an edge 2.6508 | `five_contacts` | proved |
| 2·10⁻⁶, two long edges 2.52 | `two_long` | proved |
| balls of radius 1+λ, λ < √2-1, no longer cover space in the lattice packing | `Intro.not_covered` (Intro/Discussion.lean): the point √2(1,0,0) is left out | proved |
| (2) determines the periodic packings that attain the density | Section 24, `equalityTheorem`, `corollaryF` | proved |
| Conclusion: volume at least 4√2 per point | `finiteUnion` | proved |
