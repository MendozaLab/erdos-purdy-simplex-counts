# Two extremal simplex counts

For each n we may choose the n-point set and the common positive measure.
Each qualifying subset counts once. Reordering its vertices gives no extra
copies. The conclusions concern the leading terms as n tends to infinity.

* In Euclidean six-space the largest count of equal-area triangles divided
  by n³ tends to 1/27. The statement uses Heron's formula. A term tending to
  zero expresses the relative error on the n³ scale.
* In Euclidean eight-space the largest count of equal-volume tetrahedra
  divided by n⁴ tends to 1/256. The Gram determinant of three edges from
  one vertex is the squared volume of their parallelepiped. Its square
  root divided by six is the ordinary intrinsic volume, independent of
  ordering. In the counting argument a positive volume V thus corresponds
  to the positive determinant 36 V².

For the lower bounds use balanced sets on three or four circles in mutually
orthogonal coordinate planes, as in Oppenheim's observation on Lenz's
construction. Both upper bounds apply to arbitrary finite point sets.

In eight dimensions the proof extracts a dense pattern from a hypothetical
counterexample. It resamples that pattern on a finite union of ellipses and
applies the equal-volume bound for the resulting sample to obtain a
contradiction. The proof constructs the ellipse cover for this auxiliary
sample. It imposes no ellipse-cover hypothesis on the original points.

See ThirdPeakUpper and ThirdPeakProof for the resampling argument,
LhotseSharp and ThirdPeakSharp for the leading coefficients, and Solution
for the translation to the two maxima. No exact finite maximum is claimed.

The target is the first conjectural display on printed page 248 of
[Erdős and Purdy (1971)](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3).
The preceding lower-bound line prints a different point count. We do not
rely on that line or claim an erratum. The planar question remains separate.

Cinna Davis’s [parallel written account](https://github.com/1337isnot1337/solved-conjectures/blob/febd5dbf0bf18e458ef4bc6325478e9316073ca8/results/erdos-purdy-simplex-volumes/README.md)
gives both leading terms for simplices with no prescribed vertex as the
cases k = 2 and k = 3 of a broader result. The
[source notes](https://github.com/1337isnot1337/solved-conjectures/blob/febd5dbf0bf18e458ef4bc6325478e9316073ca8/results/erdos-purdy-simplex-volumes/REVIEW.md)
credit Codex with developing the argument for Davis and also refer to this
repository. We developed the two Lean proofs independently and make no
claim of priority.

Challenge imports Mathlib and leaves the two selected statements as goals.
Solution imports the proofs independently. Build them with
`lake build Challenge Solution` and use `comparator.json` for comparison.
The development used AI assistance under human direction as detailed in
formalization.yaml. Agent review does not establish independent specialist
review or mathematical priority.

The area definitions in Challenge and Solution modify the Apache-2.0
[Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/ErdosProblems/1086.lean).
Copyright 2026 The Formal Conjectures Authors. See LICENSE.
