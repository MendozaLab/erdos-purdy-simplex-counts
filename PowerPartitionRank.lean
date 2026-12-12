module

public import PowerBase

@[expose] public section

/-!
# Rank of a finite sample under quadratic evaluation

Intersecting a sample with a quadratic zero set strictly lowers its
rank whenever a point is lost. We measure rank by the codimension
of the space of degree-at-most-two polynomials vanishing on the sample.
-/

namespace ThreePeaks.Power
open MvPolynomial Finset Module
open scoped Classical
noncomputable section

variable {d : ℕ} {P : Finset (Point d)}

def vanishing (B : Finset ↥P) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  restrictTotalDegree (Fin d) ℝ 2 ⊓
    ⨅ x ∈ B, LinearMap.ker ((aeval x.val : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ).toLinearMap)

private theorem mem_vanishing (B : Finset ↥P) (p : MvPolynomial (Fin d) ℝ) :
    p ∈ vanishing B ↔ p.totalDegree ≤ 2 ∧ ∀ x ∈ B, eval x.val p = 0 := by
  simp only [vanishing,Submodule.mem_inf,mem_restrictTotalDegree,
    Submodule.mem_iInf,LinearMap.mem_ker]
  rfl

private theorem vanishing_le (B : Finset ↥P) :
    vanishing B ≤ restrictTotalDegree (Fin d) ℝ 2 := inf_le_left

def quadRank (B : Finset ↥P) : ℕ := dim d - finrank ℝ (vanishing B)

theorem quadRank_le (B : Finset ↥P) : quadRank B ≤ dim d := Nat.sub_le _ _

theorem quadRank_mono {A B : Finset ↥P} (sub : A ⊆ B) : quadRank A ≤ quadRank B := by
  have rev : vanishing B ≤ vanishing A := by
    intro p hp
    obtain ⟨deg,zero⟩ := (mem_vanishing B p).mp hp
    exact (mem_vanishing A p).mpr ⟨deg,fun x hx => zero x (sub hx)⟩
  let _ := Submodule.finiteDimensional_of_le (vanishing_le A)
  exact Nat.sub_le_sub_left (Submodule.finrank_mono rev) _

theorem quadRank_drop (B : Finset ↥P) (R : Point d → Prop) (closed : ClosedQuad R)
    (miss : ∃ x ∈ B, ¬ R x.val) : quadRank (B.filter fun x => R x.val) < quadRank B := by
  let C := B.filter fun x => R x.val
  have strict : vanishing B < vanishing C := by
    refine lt_of_le_not_ge ?_ ?_
    · intro p hp
      obtain ⟨deg,zero⟩ := (mem_vanishing B p).mp hp
      exact (mem_vanishing C p).mpr ⟨deg,fun x hx => zero x (mem_filter.mp hx).1⟩
    · intro back
      obtain ⟨x,hx,no⟩ := miss
      obtain ⟨p,deg,zero,nz⟩ := closed _ no
      have hp : p ∈ vanishing C :=
        (mem_vanishing C p).mpr ⟨deg,fun y hy => zero _ (mem_filter.mp hy).2⟩
      exact nz (((mem_vanishing B p).mp (back hp)).2 x hx)
  let _ := Submodule.finiteDimensional_of_le (vanishing_le C)
  have inc := Submodule.finrank_lt_finrank_of_lt strict
  have cap : finrank ℝ (vanishing C) ≤ dim d := Submodule.finrank_mono (vanishing_le C)
  change dim d - finrank ℝ (vanishing C) < dim d - finrank ℝ (vanishing B)
  omega

end
end ThreePeaks.Power
