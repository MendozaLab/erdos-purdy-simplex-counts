module

public import ThirdPeakProof

@[expose] public section

/-!
# From Milnor's component bound to the common quadratic closure

The component estimate for a finite system of quadratic equations in eight real
variables is isolated here and proved in EndpointComponents.lean. The choice
of finite equations, cardinality threshold and extraction of an infinite
preconnected subset are proved below.
-/

namespace ThreePeaks.Proof

noncomputable section

/-- In eight variables there are 1 + 8 + 36 monomials of total degree at
most two. The three antidiagonals are disjoint by their degree. -/
theorem quad_finrank :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 8) ℝ 2) = 45 := by
  let mon : Set (Fin 8 →₀ ℕ) := {d | (d.sum fun _ e => e) ≤ 2}
  let level : ℕ → Finset (Fin 8 →₀ ℕ) := fun n =>
    (Finset.univ : Finset (Fin 8)).finsuppAntidiag n
  have levels : mon = ↑((Finset.range 3).biUnion level) := by
    ext d
    change (d.sum fun _ e => e) ≤ 2 ↔ d ∈ (Finset.range 3).biUnion level
    rw [Finset.mem_biUnion]
    constructor
    · intro hd
      exact ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hd),
        Finset.mem_finsuppAntidiag'.mpr ⟨rfl, Finset.subset_univ _⟩⟩
    · rintro ⟨n, hn, hit⟩
      rw [(Finset.mem_finsuppAntidiag'.mp hit).1]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have disj : (↑(Finset.range 3) : Set ℕ).PairwiseDisjoint level := by
    intro i _ j _ ne
    refine Finset.disjoint_left.mpr ?_
    intro d hi hj
    exact ne ((Finset.mem_finsuppAntidiag'.mp hi).1.symm.trans
      (Finset.mem_finsuppAntidiag'.mp hj).1)
  calc
    _ = Nat.card mon := Module.finrank_eq_nat_card_basis
      (MvPolynomial.basisRestrictSupport ℝ mon)
    _ = 45 := by
      rw [levels, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_biUnion disj]
      simp only [level, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
        Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_zero]
      decide

/-- Common real zero set of a finite system of equations in eight variables. -/
def quadZeroSet (F : Finset Quad) : Set (Point 8) :=
  {x | ∀ p ∈ F, MvPolynomial.eval x p = 0}

/-- The degree-two, dimension-eight case of the component estimate from
J. Milnor, *On the Betti numbers of real varieties* (1964), Theorem 2.
Only the bound on the zeroth Betti number is needed. Extended cardinality
distinguishes an infinite component space from the empty space. -/
def MilnorQuadraticComponents8 : Prop :=
  ∀ F : Finset Quad, F.card ≤ 45 → (∀ p ∈ F, p.totalDegree ≤ 2) →
    ENat.card (ConnectedComponents (quadZeroSet F)) ≤
      ↑(2 * (2 * 2 - 1) ^ (8 - 1) : ℕ)

/-- A finite basis cut from the original equations defines the same zero set.
Using the span over the reals preserves the degree bound. -/
theorem closure₂_finite_system (S : Set (Point 8)) :
    ∃ F : Finset Quad, F.card ≤ 45 ∧ (∀ p ∈ F, p.totalDegree ≤ 2) ∧
      closure₂ S = quadZeroSet F := by
  let I : Set Quad :=
    {p | p.totalDegree ≤ 2 ∧ ∀ y ∈ S, MvPolynomial.eval y p = 0}
  have hle : Submodule.span ℝ I ≤ MvPolynomial.restrictTotalDegree (Fin 8) ℝ 2 := by
    apply Submodule.span_le.mpr
    intro p hp
    exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp.1
  let _ := Submodule.finiteDimensional_of_le hle
  obtain ⟨F, hFI, card, span, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ I
  have cap := (Submodule.finrank_mono hle).trans_eq quad_finrank
  refine ⟨F, card.trans_le cap, fun p hp => (hFI hp).1, ?_⟩
  ext x
  constructor
  · intro hx p hp
    exact hx p (hFI hp).1 (hFI hp).2
  · intro hx p hd hz
    let ev : Quad →ₗ[ℝ] ℝ := (MvPolynomial.aeval x).toLinearMap
    have hker : Submodule.span ℝ I ≤ LinearMap.ker ev := by
      rw [← span]
      exact Submodule.span_le.mpr (fun q hq => hx q hq)
    exact hker (Submodule.subset_span (show p ∈ I from ⟨hd, hz⟩))

/-- A finite sample larger than the number of components produces a
component containing two distinct sample points. In a T₁ space that
component is infinite. No arc parameterization is required. -/
theorem infinite_component_of_sample {X : Type*} [TopologicalSpace X] [T1Space X]
    (Z : Set X) (S : Finset X) (sub : ↑S ⊆ Z)
    (few : ENat.card (ConnectedComponents Z) < S.card) :
    ∃ A : Set X, A.Infinite ∧ IsPreconnected A ∧ A ⊆ Z := by
  let point : S → Z := fun x => ⟨x, sub x.prop⟩
  let label : S → ConnectedComponents Z := fun x => ConnectedComponents.mk (point x)
  have hn : ¬Function.Injective label := by
    intro inj
    have h := ENat.card_le_card_of_injective inj
    exact (not_le_of_gt few) (by simpa using h)
  obtain ⟨x, y, same, ne⟩ := Function.not_injective_iff.mp hn
  have hxy : point x ∈ connectedComponent (point y) :=
    ConnectedComponents.coe_eq_coe'.mp same
  have hx : (x : X) ∈ connectedComponentIn Z y := by
    rw [connectedComponentIn_eq_image (sub y.prop)]
    exact ⟨point x, hxy, rfl⟩
  refine ⟨connectedComponentIn Z y, ?_, isPreconnected_connectedComponentIn,
    connectedComponentIn_subset _ _⟩
  exact isPreconnected_connectedComponentIn.infinite_of_nontrivial
    ⟨x, hx, y, mem_connectedComponentIn (sub y.prop), fun h => ne (Subtype.ext h)⟩

/-- Instantiate the component estimate on the finite defining family.
The threshold is one more than 2 · 3^7. -/
theorem quadraticComponentInput_of_milnor
    (milnor : MilnorQuadraticComponents8) : QuadraticComponentInput := by
  intro S size
  obtain ⟨F, cap, deg, eq⟩ := closure₂_finite_system ↑S
  apply infinite_component_of_sample (closure₂ ↑S) S
  · intro x hx p _ vanish
    exact vanish x hx
  · rw [eq, size]
    exact lt_of_le_of_lt (milnor F cap deg) (by norm_cast)

end
end ThreePeaks.Proof
