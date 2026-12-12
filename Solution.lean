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

public import LhotseSharp
public import VolumeVariant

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

/-- A set of `n` points has at most $\binom{n}{3}$ triangles of any given area. -/
theorem triangleAreaCountIn_le (d : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))) (a : ℝ) :
    triangleAreaCountIn d P a ≤ P.card.choose 3 := by
  classical
  unfold triangleAreaCountIn
  exact (Finset.card_filter_le _ _).trans (Finset.card_powersetCard 3 P).le

/-- A set of points has at most `gIn d n` triangles of any given positive area. -/
theorem triangleAreaCountIn_le_gIn (d : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))) {a : ℝ}
    (ha : 0 < a) : triangleAreaCountIn d P a ≤ gIn d P.card := by
  refine le_csSup ⟨P.card.choose 3, ?_⟩ ⟨P, a, rfl, ha, rfl⟩
  rintro m ⟨Q, b, hQ, -, rfl⟩
  exact hQ ▸ triangleAreaCountIn_le d Q b

end Erdos1086

namespace ThreePeaks.Lhotse.Heron
open Filter Asymptotics Finset
open Erdos1086 (heronArea triangleAreaCountIn gIn)
open scoped Classical

abbrev E := EuclideanSpace ℝ (Fin 6)

private theorem dist_sq (x y : E) :
    dist x y ^ 2 = dotProduct (x.ofLp-y.ofLp) (x.ofLp-y.ofLp) := by
  rw [EuclideanSpace.dist_eq,Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq,dotProduct,pow_two]

/-- The Gram determinant is four times the squared area, including on
degenerate triples. -/
theorem gram_eq_heron (p q r : E) :
    triGram p.ofLp q.ofLp r.ofLp = 4 * heronArea p q r ^ 2 := by
  have nn : 0 ≤ triGram p.ofLp q.ofLp r.ofLp := by
    rw [triGram_eq,sub_nonneg]
    simpa only [dotProduct,pow_two] using
      sum_mul_sq_le_sq_mul_sq univ (q.ofLp-p.ofLp) (r.ofLp-p.ofLp)
  have fourth (x : ℝ) : x^4 = (x^2)^2 := by ring
  have h : 2 * (dist p q ^ 2 * dist q r ^ 2 + dist q r ^ 2 * dist r p ^ 2 +
      dist r p ^ 2 * dist p q ^ 2) - (dist p q ^ 4 + dist q r ^ 4 + dist r p ^ 4) =
      4 * triGram p.ofLp q.ofLp r.ofLp := by
    rw [fourth,fourth,fourth,dist_sq,dist_sq,dist_sq,triGram_eq]
    simp only [dotProduct_sub,dotProduct_comm]
    ring
  rw [heronArea,h,div_pow,Real.sq_sqrt (by positivity)]
  ring

/-- Forget the Euclidean wrapper on each vertex. This maps the unordered
sets injectively and preserves the cardinality of the ambient set. -/
theorem heron_le_gram (P : Finset E) (a : ℝ) :
    triangleAreaCountIn 6 P a ≤ simplexCount 2 (P.image WithLp.ofLp) (4*a^2) := by
  have inj : Function.Injective (fun p : E => p.ofLp) := WithLp.ofLp_injective _
  unfold triangleAreaCountIn simplexCount
  refine card_le_card_of_injOn (fun T => T.image WithLp.ofLp) ?_ (image_injective inj).injOn
  intro T hT
  obtain ⟨h,p,q,r,eq,area⟩ := mem_filter.mp hT
  obtain ⟨sub,card⟩ := mem_powersetCard.mp h
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨image_mono _ sub,?_⟩,p.ofLp,![q.ofLp,r.ofLp],?_,?_⟩
  · rw [card_image_of_injective _ inj,card]
  · rw [eq]
    ext x
    simp [Fin.exists_fin_succ,eq_comm]
  · exact (gram_eq_heron p q r).trans (by rw [area])

theorem gIn_upper (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (gIn 6 n : ℝ) ≤ (1/27+ε)*(n:ℝ)^3 := by
  obtain ⟨N,h⟩ := upper_six ε he
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (Nat.le_floor_iff (by positivity)).mp
  apply csSup_le'
  rintro m ⟨P,a,hP,ha,rfl⟩
  have size : (P.image WithLp.ofLp).card = n :=
    (card_image_of_injective _ (WithLp.ofLp_injective _)).trans hP
  have bound := h _ (size.symm ▸ hn) (4*a^2) (by positivity)
  rw [size] at bound
  exact Nat.le_floor ((Nat.cast_le.mpr (heron_le_gram P a)).trans bound)

end ThreePeaks.Lhotse.Heron

namespace ThreePeaks.Lhotse.Heron
open Filter Asymptotics Finset
open Erdos1086 (heronArea triangleAreaCountIn gIn)
open scoped Classical Topology

/-- Sending each vertex to the Euclidean wrapper is injective on unordered
sets. Nonnegativity selects the correct square root of the area. -/
theorem gram_le_heron (P : Finset (Point 6)) (a : ℝ) (ha : 0 ≤ a) :
    simplexCount 2 P (4*a^2) ≤ triangleAreaCountIn 6 (P.image (WithLp.toLp 2)) a := by
  let f : Point 6 → EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2
  have inj : Function.Injective f := WithLp.toLp_injective _
  unfold simplexCount triangleAreaCountIn
  refine card_le_card_of_injOn (fun T => T.image f) ?_ (image_injective inj).injOn
  intro T hT
  obtain ⟨h,p,q,eq,level⟩ := mem_filter.mp hT
  obtain ⟨sub,card⟩ := mem_powersetCard.mp h
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨image_mono _ sub,?_⟩,f p,f (q 0),f (q 1),?_,?_⟩
  · rw [card_image_of_injective _ inj,card]
  · rw [eq]
    ext x
    simp [Fin.exists_fin_succ,eq_comm]
  · have sq : 4 * heronArea (f p) (f (q 0)) (f (q 1)) ^ 2 = 4 * a^2 := by
      rw [← gram_eq_heron]
      change gramValue p ![q 0,q 1] = _
      have hq : ![q 0,q 1] = q := by funext i; fin_cases i <;> rfl
      rwa [hq]
    have hn : 0 ≤ heronArea (f p) (f (q 0)) (f (q 1)) := by
      unfold heronArea
      positivity
    exact (sq_eq_sq₀ hn ha).mp (by linarith)

/-- Equality for every nonnegative target area, including zero. -/
theorem gram_count_eq_heron (P : Finset (Point 6)) (a : ℝ) (ha : 0 ≤ a) :
    simplexCount 2 P (4*a^2) = triangleAreaCountIn 6 (P.image (WithLp.toLp 2)) a := by
  apply le_antisymm (gram_le_heron P a ha)
  simpa [image_image,Function.comp_def] using heron_le_gram (P.image (WithLp.toLp 2)) a

/-- The finite comparison uses the bounded supremum in the definition of gIn. -/
theorem gram_le_gIn (P : Finset (Point 6)) (v : ℝ) (hv : 0 < v) :
    simplexCount 2 P v ≤ gIn 6 P.card := by
  have area : 0 < Real.sqrt v / 2 := by positivity
  have level : 4 * (Real.sqrt v / 2)^2 = v := by
    rw [div_pow,Real.sq_sqrt hv.le]
    ring
  have bound := (gram_le_heron P _ area.le).trans
    (Erdos1086.triangleAreaCountIn_le_gIn 6 _ area)
  rwa [level,card_image_of_injective _ (WithLp.toLp_injective _)] at bound

theorem gIn_lower (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1/27-ε)*(n:ℝ)^3 ≤ (gIn 6 n : ℝ) := by
  obtain ⟨N,h⟩ := lower_six ε he
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨P,v,card,hv,lo⟩ := h n hn
  have bound := gram_le_gIn P v hv
  rw [card] at bound
  exact lo.trans (Nat.cast_le.mpr bound)

theorem gIn_six_limit :
    Tendsto (fun n : ℕ => (gIn 6 n : ℝ) / (n:ℝ)^3) atTop (𝓝 (1/27)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [gIn_lower (ε/2) (by positivity), gIn_upper (ε/2) (by positivity),
    eventually_ge_atTop 1] with n lo hi hn
  have hn' : 0 < n := hn
  have hp : 0 < (n:ℝ)^3 := by positivity
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(le_div_iff₀ hp).mpr lo,(div_le_iff₀ hp).mpr hi]

/-- A single vanishing error gives equality. -/
theorem gIn_six_asymptotic :
    ∃ o : ℕ → ℝ, o =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in atTop, (gIn 6 n : ℝ) = ((1 / 27 : ℝ) + o n) * (n : ℝ) ^ 3 := by
  refine ⟨fun n => (gIn 6 n : ℝ)/(n:ℝ)^3 - 1/27, ?_, ?_⟩
  · rw [isLittleO_one_iff]
    simpa using gIn_six_limit.sub (tendsto_const_nhds (x := (1/27:ℝ)))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < n := hn
    rw [add_sub_cancel,div_mul_cancel₀ _ (by positivity)]

end ThreePeaks.Lhotse.Heron

namespace Erdos1086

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
  exact ThreePeaks.Lhotse.Heron.gIn_six_asymptotic

open scoped Topology in
/-- In eight dimensions the maximum number of tetrahedra of a common positive volume
determined by $n$ points is asymptotic to $n^4/256$. This is the $k = 3$ case of the first conjectural
display on p. 248 of [ErPu71]. The lower example uses Oppenheim’s observation on Lenz’s
construction. -/
theorem erdos_1086.variants.tetrahedra_eight :
    Tendsto (fun n : ℕ => (tetraMaximum 8 n : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 (1 / 256)) := by
  exact ThreePeaks.Volume.maximum_limit

end Erdos1086
