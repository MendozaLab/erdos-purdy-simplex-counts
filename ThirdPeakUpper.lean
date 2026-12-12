module

public import ArcClosure
public import ArcRigidity
public import DenseFinish
public import CoverSupport

@[expose] public section

/-! Unrestricted equal-volume upper bound in dimension eight.
The original size 4375 uses the component estimate proved in EndpointComponents.
The independent route below uses 5^8 + 1 points and no external estimate. -/
namespace ThreePeaks.Proof

theorem upper_eight_of_milnor (milnor : MilnorQuadraticComponents8) : UpperEight :=
  unrestricted_upper_conditional denseBoxExtraction (quadraticComponentInput_of_milnor milnor)
    connectedEllipseInput Cover.ellipse_cover_bound

/-- The asymptotic argument needs only one fixed positive sample size. -/
theorem upper_eight_at (t : ℕ) (ht : 0 < t)
    (piece : ∀ S : Finset (Point 8), S.card = t → ∃ A : Set (Point 8),
      A.Infinite ∧ IsPreconnected A ∧ A ⊆ closure₂ ↑S) : UpperEight := by
  let occurs := fun (F : Pattern) (v : ℝ) => 0 < v ∧
    ∃ S : Fin F.m → Finset (Point 8), (∀ i, (S i).card = t) ∧ F.box (fun i => ↑(S i)) v
  apply upper_from_patterns Pattern.m Pattern.b occurs _ _ Cover.ellipse_cover_bound
  · intro ε he
    obtain ⟨N,hN⟩ := denseBoxAt t ht ε he
    refine ⟨N,?_⟩
    intro P hP v hv excess
    obtain ⟨F,S,_,size,_,box,dense⟩ := hN P hP v hv excess
    exact ⟨F,⟨hv,S,size,box⟩,dense⟩
  · rintro F v ⟨hv,S,size,box⟩ L _
    choose A inf conn sub using fun i => piece (S i) (size i)
    have extended := F.extendBox box sub
    have each (i : Fin F.m) : ∃ ell : Ellipse, ∀ x ∈ A i, ell.contains x := by
      obtain ⟨e,j,rfl⟩ := F.occupied i
      exact connectedEllipseInput (fun a => A (F.vertex e a)) (fun a => ⟨inf _,conn _⟩)
        v hv (extended e) j
    choose ell cover using each
    exact ⟨ell,F.resample A v inf extended ell cover L⟩

/-- For all sufficiently large n, every n-point set and every positive
Gram value have at most (1/256 + ε)n⁴ unordered tetrahedra at that value. -/
theorem upper_eight : UpperEight :=
  upper_eight_at (5^8+1) (by decide) (fun S h => large_quadratic_piece S (by rw [h]; omega))

end ThreePeaks.Proof
