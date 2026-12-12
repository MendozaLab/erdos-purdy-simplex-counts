module

public import Mathlib

@[expose] public section

/-! Simplex counts. Each named conjecture is a proposition.
The determinant uses edge coordinates, so the volume parameter below is
the square of factorial-scaled volume. Positive values parametrize the
same counts as positive volumes. -/
namespace ThreePeaks
noncomputable section
open scoped Classical BigOperators
abbrev Point (d : ℕ) := Fin d → ℝ

def gramValue {d j : ℕ} (p : Point d) (q : Fin j → Point d) : ℝ :=
  Matrix.det (fun i l : Fin j => ∑ a : Fin d, (q i a - p a) * (q l a - p a))

def simplexSets {d : ℕ} (j : ℕ) (P : Finset (Point d)) (v : ℝ) :
    Finset (Finset (Point d)) := by
  classical
  exact (P.powersetCard (j+1)).filter fun S =>
    ∃ (p : Point d) (q : Fin j → Point d),
      S = insert p (Finset.univ.image q) ∧ gramValue p q = v

def simplexCount {d : ℕ} (j : ℕ) (P : Finset (Point d)) (v : ℝ) : ℕ :=
  (simplexSets j P v).card

/-- The image of the unit circle under an injective affine map into 8-space.
The two vectors may include the semiaxis lengths and need not be orthogonal. -/
structure Ellipse where
  center : Point 8
  u : Point 8
  w : Point 8
  independent : ∀ a b : ℝ, (∀ i, a * u i + b * w i = 0) → a = 0 ∧ b = 0

def Ellipse.contains (e : Ellipse) (p : Point 8) : Prop :=
  ∃ a b : ℝ, a^2 + b^2 = 1 ∧ ∀ i, p i = e.center i + a * e.u i + b * e.w i

def EllipseCoverBound : Prop :=
  ∀ (k : ℕ) (E : Fin k → Ellipse) (P : Finset (Point 8)),
    (∀ p ∈ P, ∃ i, (E i).contains p) → ∀ v : ℝ, 0 < v →
      (simplexCount 3 P v : ℝ) ≤ (P.card : ℝ)^4 / 256 +
        (2/3 : ℝ) * (k : ℝ) * (P.card : ℝ)^3

def SharpCoefficient (j d : ℕ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∀ (P : Finset (Point d)), P.card = n → ∀ v : ℝ, 0 < v →
      (simplexCount j P v : ℝ) ≤ (c + ε) * (n : ℝ)^(j+1)) ∧
    (∃ (P : Finset (Point d)) (v : ℝ), P.card = n ∧ 0 < v ∧
      (c - ε) * (n : ℝ)^(j+1) ≤ (simplexCount j P v : ℝ))

def SixDimensionalTriangles : Prop := SharpCoefficient 2 6 (1/27)
def EightDimensionalTetrahedra : Prop := SharpCoefficient 3 8 (1/256)
end
end ThreePeaks
