# An edge zipper requires a Hamiltonian path

## Original statement

If the edge graph of a convex polyhedron $P$ has no Hamiltonian path, then $P$ has no zipper unfolding along edges.

## Source or original work

In the extended CCCG 2010 paper, Erik D. Demaine, Martin L. Demaine, Anna Lubiw, Arlo Shallit and Jonah L. Shallit credit G. C. Shephard for this necessary condition. TOPP 77 states it under partial results.

## Definitions and assumptions

Take the surface of a full-dimensional convex hull of finitely many points in three-space. Use exactly its extreme vertices. A simple polygonal path passes through all vertices. The developed disk preserves distances on each triangular piece and may touch itself only along its boundary. Every point of the cut must lie on an edge.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Zipper Unfoldings of Convex Polyhedra

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000077

File SHA-256: 6508d70a8e0ff4fe75d11bdb6252f2202c7b0a15d2dc3b54553ed5a843fbaa50

Problem 77, Partial and Related Results, necessary condition

With the restriction that the cuts follow edges,
any $P$ without a Hamiltonian path in its 1-skeleton
has no zipper edge-unfolding, e.g., a rhombic dodecahedron.
