module

public import ThreePeaks

@[expose] public section

/-! Finite quadratic incidence estimates. -/
namespace ThreePeaks.Power
open MvPolynomial Finset
open scoped Classical
noncomputable section

def dim (d : ℕ) := Module.finrank ℝ (restrictTotalDegree (Fin d) ℝ 2)

/-- An intersection of zero sets of quadratics, possibly with infinitely many equations. -/
def ClosedQuad {d : ℕ} (R : Point d → Prop) : Prop :=
  ∀ x, ¬R x → ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ 2 ∧
    (∀ y, R y → eval y p = 0) ∧ eval x p ≠ 0

def Sparse {d : ℕ} (P : Finset (Point d)) (S : ↥P → Finset (Point d)) (K : ℕ) : Prop :=
  ∀ R : Point d → Prop, ClosedQuad R →
    K * (univ.filter fun x : ↥P => R x.val ∧ ∃ y ∈ S x, ¬R y).card ≤ 2*P.card

def Partition : Prop :=
  ∀ (d t K : ℕ) (P : Finset (Point d)), 0 < t → 0 < K →
    t * K^(dim d + 1) ≤ P.card →
    ∃ S : ↥P → Finset (Point d), (∀ x, t ≤ (S x).card) ∧ Sparse P S K

def Full {d r : ℕ} {P : Finset (Point d)} (S : ↥P → Finset (Point d))
    (R : (Fin r → Point d) → Prop) (x : Fin r → ↥P) : Prop :=
  ∀ y : Fin r → Point d, (∀ i, y i ∈ S (x i)) → R y

def ScarceBoxes : Prop :=
  ∀ (d r K : ℕ) (P : Finset (Point d)) (S : ↥P → Finset (Point d)),
    Sparse P S K → ∀ R : (Fin r → Point d) → Prop,
    (∀ (x : Fin r → Point d) (i : Fin r), ClosedQuad (fun p => R (Function.update x i p))) →
    K * (univ.filter fun x : Fin r → ↥P =>
      R (fun i => (x i).val) ∧ ¬Full S R x).card ≤ 2*r*P.card^r

end
end ThreePeaks.Power
