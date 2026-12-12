module

public import EndpointCount
public import EndpointIsolation
public import EndpointEquations
public import CoverSupport
public import DenseFinish

@[expose] public section

/-! A direct proof at the original sample size of 4375. This needs only
the totally disconnected case, without an external bound on Betti numbers. -/
namespace ThreePeaks.Proof
open MvPolynomial Critical

theorem quadraticComponentInput : QuadraticComponentInput := by
  intro S size
  obtain ⟨F,_,deg,eq⟩ := closure₂_finite_system ↑S
  have Z : closure₂ ↑S = {x | eval x (energy F) = 0} := by
    rw [eq]
    exact Set.ext fun x => (energy_zero F x).symm
  have zero (x) (hx : x ∈ S) : eval x (energy F) = 0 := by
    change x ∈ {y | eval y (energy F) = 0}
    rw [← Z]
    exact fun p _ h => h x hx
  rw [Z]
  by_contra small
  obtain ⟨t,_,a,ha,ends⟩ := isolate_endpoints _ _ (continuous_eval (energy F))
    (continuous_eval fourth) (energy_nonneg F) fourth_nonneg S zero small
  obtain ⟨δ,pos,lt,bound⟩ := endpoint_count (2 * S.card) (endpointPoly (energy F) t)
    (endpoint_degree _ (energy_deg F deg) t) a ha
  obtain ⟨T,card,conditions⟩ := ends δ pos lt
  have h := bound T card (fun x hx =>
    endpoint_eq _ t δ x (conditions x hx).1 (conditions x hx).2)
  rw [card,size] at h
  norm_num at h

/-- The original four-input proof, with every premise discharged. -/
theorem upper_eight_original : UpperEight :=
  unrestricted_upper_conditional denseBoxExtraction quadraticComponentInput
    connectedEllipseInput Cover.ellipse_cover_bound

end ThreePeaks.Proof
