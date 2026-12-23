# Claims and the theorems that prove them

Each line: claim :: kind :: checked theorems :: why the theorems prove the claim itself and not only instances of it.
Claims are those of paper #122 (Version 1) and of the Challenge header. A tiling is a `ConvexTiling` (convex polytopes with
interior points, covering space, pairwise disjoint interiors, locally finite; not necessarily face to face); a copy is a
`SimilarCopy` (rigid motion, reflections allowed, any positive scale, each tile its own).

- Theorem 1, Aristotle's error: there is no tiling of 3-space by regular tetrahedra, of any sizes, not necessarily face to face :: impossibility :: aristotle_error :: quantified over every tiling of any index type whose tiles are all similar copies of `teSet`
- Theorem 2, the same for the regular octahedron, dodecahedron and icosahedron :: impossibility :: octa_alone, dodeca_alone, icosa_alone :: quantified over every tiling by similar copies of `ocSet`, `dhSet`, `ihSet`
- Theorem 3, with helper tiles whose dihedral angles are rational multiples of π (cubes, for instance), no tile is a copy of the polyhedron :: impossibility :: no_tetra, no_octa, no_dodeca, no_icosa :: quantified over every tiling whose tiles are copies of the polyhedron or convex polytopes with `RationalAngles`, and every tile
- Theorem 4, in any mixture of the five Platonic solids (with rational-angle helpers) the dodecahedron and the icosahedron never take part :: impossibility :: platonic_mix :: quantified over every tiling whose tiles are copies of any of the five polyhedra or rational-angle polytopes, and every tile
- Section 3, cubes fill space alone :: construction :: cube_tiling :: an explicit tiling (the unit cubes), with cover, disjoint interiors and local finiteness proved, every tile a copy of `cuSet`
- Section 3, tetrahedra and octahedra together fill space (the tetrahedral–octahedral honeycomb) :: construction :: octet_tiling :: an explicit tiling, every tile a copy of `teSet` or `ocSet`, both occurring
- The honeycomb has two tetrahedra to one octahedron, all of one edge :: construction :: octet_two_to_one :: every tile is a lattice translate of one of the three tiles of the origin cell (two congruent copies of `¼ · teSet`, one of `½ · ocSet`, so edge √2/2 each, read from the corners of `teSet` and `ocSet`; the statement gives the scales); distinct indices have disjoint interiors, so the ratio holds in every lattice cell

Not formalised: that every regular tetrahedron (octahedron, ...) of 3-space is a similar copy of the fixed set `teSet`
(`ocSet`, ...), the standard fact behind the informal reading; the history and the figures of the paper.
