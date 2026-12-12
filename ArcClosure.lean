module

public import ArcCritical
public import DenseCritical
public import ComponentIsolation

@[expose] public section

/-! A larger threshold removes the need for an external component theorem.
This is a sufficient condition for an infinite preconnected piece. It is
not the sharp Betti number estimate. -/
namespace ThreePeaks.Proof
open MvPolynomial Critical

theorem large_quadratic_piece (S : Finset (Point 8)) (size : 5^8 < S.card) :
    ∃ A : Set (Point 8), A.Infinite ∧ IsPreconnected A ∧ A ⊆ closure₂ ↑S := by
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
  obtain ⟨ε,pos,T,card,mins⟩ := isolate_minima _ _ (continuous_eval (energy F))
    (continuous_eval perturb) (energy_nonneg F) perturb_nonneg S zero small
  have bound := critical_count T (remainder (energy F) ε)
    (remainder_degree _ (energy_deg F deg) ε) (fun x hx => fifth _ ε pos x (mins x hx))
  exact size.not_ge (card ▸ bound)

end ThreePeaks.Proof
