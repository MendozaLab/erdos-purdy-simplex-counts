/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Modified for two higher-dimensional statements from FormalConjectures/ErdosProblems/1086.lean. -/
module

public import Mathlib

@[expose] public section

/-! # Two even-dimensional cases of Erdős and Purdy

See *Some extremal problems in geometry* (1971), pp. 247–248, the first
conjectural display on p. 248. The lower examples use Oppenheim's observation
on the Lenz construction. The preceding printed lower-bound line is not used.
Only the two leading terms below are claimed. The planar problem is separate.
-/
open Filter Asymptotics
namespace Erdos1086

/-- The area of the triangle with vertices `p`, `q`, `r` in Euclidean space of any dimension,
given by Heron's formula in the squared side lengths $a^2, b^2, c^2$:
$$16 A^2 = 2(a^2 b^2 + b^2 c^2 + c^2 a^2) - (a^4 + b^4 + c^4).$$
It depends only on the pairwise distances of the vertices. -/
noncomputable def heronArea {d : ℕ} (p q r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(2 * (dist p q ^ 2 * dist q r ^ 2 + dist q r ^ 2 * dist r p ^ 2 + dist r p ^ 2 * dist p q ^ 2) -
    (dist p q ^ 4 + dist q r ^ 4 + dist r p ^ 4)) / 4

open scoped Classical in
/-- The number of triangles with vertices in `P` and area `a`, in $\mathbb{R}^d$: the `3`-element
subsets of `P` whose vertices `p, q, r` satisfy `heronArea p q r = a`. -/
noncomputable def triangleAreaCountIn (d : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))) (a : ℝ) :
    ℕ :=
  ((P.powersetCard 3).filter fun T => ∃ p q r, T = {p, q, r} ∧ heronArea p q r = a).card

/-- $g^2_d(n)$: the maximum, over all sets of $n$ points in $\mathbb{R}^d$ and all areas $a > 0$,
of the number of triangles of area $a$ with vertices in the set. -/
noncomputable def gIn (d n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (P : Finset (EuclideanSpace ℝ (Fin d))) (a : ℝ),
    P.card = n ∧ 0 < a ∧ triangleAreaCountIn d P a = m}

/-- The unsigned volume of a tetrahedron with base vertex `p` and three other vertices `q`,
computed from the Gram determinant of its three edge vectors at `p`. -/
noncomputable def tetraVolume {d : ℕ} (p : Fin d → ℝ) (q : Fin 3 → Fin d → ℝ) : ℝ :=
  Real.sqrt (Matrix.det (fun i l : Fin 3 => ∑ a : Fin d, (q i a - p a) * (q l a - p a))) / 6

open scoped Classical in
/-- The number of unordered four-element subsets of `P` spanning volume `V`. -/
noncomputable def tetraVolumeCount {d : ℕ} (P : Finset (Fin d → ℝ)) (V : ℝ) : ℕ :=
  ((P.powersetCard 4).filter fun T => ∃ p q,
    T = insert p (Finset.univ.image q) ∧ tetraVolume p q = V).card

/-- Maximum count over sets of `n` points in $\mathbb{R}^d$ and common positive volumes. -/
noncomputable def tetraMaximum (d n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (P : Finset (Fin d → ℝ)) (V : ℝ),
    P.card = n ∧ 0 < V ∧ tetraVolumeCount P V = m}

/--
For triangles in $\mathbb{R}^6$, the maximum number of triangles of a common positive area
determined by $n$ points satisfies
$$g^2_6(n) = \left(\frac{1}{27} + o(1)\right)n^3.$$
This is the six-dimensional triangle case of the conjecture of Erdős and Purdy [ErPu71, p. 248,
first conjectural display]. The lower example uses Oppenheim’s observation on Lenz’s construction.
-/
theorem erdos_1086.variants.erdos_purdy_six :
    ∃ o : ℕ → ℝ, o =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in atTop, (gIn 6 n : ℝ) = ((1 / 27 : ℝ) + o n) * (n : ℝ) ^ 3 := by
  sorry

open scoped Topology in
/-- In eight dimensions the maximum number of tetrahedra of a common positive volume
determined by $n$ points is asymptotic to $n^4/256$. This is the $k = 3$ case of the first conjectural
display on p. 248 of [ErPu71]. The lower example uses Oppenheim’s observation on Lenz’s
construction. -/
theorem erdos_1086.variants.tetrahedra_eight :
    Tendsto (fun n : ℕ => (tetraMaximum 8 n : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 (1 / 256)) := by
  sorry

end Erdos1086
