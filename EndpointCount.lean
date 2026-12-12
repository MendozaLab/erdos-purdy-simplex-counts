module

public import EndpointReduction

@[expose] public section

/-!
# Bounding the endpoint sample

A finite set with n points has interpolation polynomials of degree at
most n. Applying generic monomial reduction at this degree bounds its
cardinality by the size of the exponent box, namely 4 times 3 to the
seventh power. The parameter can be chosen before the sample.
-/

namespace ThreePeaks.Proof
open MvPolynomial Finset Endpoint
open scoped Classical BigOperators
noncomputable section

namespace Endpoint

/-- A product of at most one linear separator per sample point. -/
private theorem interpolate (S : Finset (Point 8)) (a : ↥S) :
    ∃ q : Quad, q.totalDegree ≤ S.card ∧ ∀ x : ↥S,
      ev S q x = if x = a then 1 else 0 := by
  have sep (b : ↥S) : ∃ q : Quad, q.totalDegree ≤ 1 ∧
      eval a.val q = 1 ∧ (b ≠ a → eval b.val q = 0) := by
    by_cases h : b = a
    · exact ⟨1,by simp,map_one _,fun h' => (h' h).elim⟩
    have ne : ∃ i, a.val i ≠ b.val i := by
      by_contra! hv
      exact h (Subtype.ext (funext hv).symm)
    obtain ⟨i,hi⟩ := ne
    refine ⟨C (a.val i - b.val i)⁻¹ * (X i - C (b.val i)),?_,?_,?_⟩
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      exact (totalDegree_sub _ _).trans (by simp)
    · simp [sub_ne_zero.mpr hi]
    · intro _
      simp
  choose p deg good zero using sep
  refine ⟨∏ b, p b, ?_, ?_⟩
  · apply (totalDegree_finsetProd univ p).trans
    exact (sum_le_sum (fun b _ => deg b)).trans (by simp)
  intro x
  rw [ev_apply,map_prod]
  split
  · subst x
    exact prod_eq_one (fun b _ => good b)
  · rename_i hx
    exact prod_eq_zero (mem_univ x) (zero x hx)

/-- The evaluations of the box monomials span all functions on S. -/
theorem count_of_span (S : Finset (Point 8))
    (mem : ∀ q : Quad, q.totalDegree ≤ S.card → ev S q ∈ box S) :
    S.card ≤ 4 * 3^7 := by
  have full : box S = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro f
    choose q hq h using interpolate S
    have eq : f = ∑ a : ↥S, f a • ev S (q a) := by
      funext x
      simp [Finset.sum_apply,h]
    rw [eq]
    exact (box S).sum_mem (fun a _ => (box S).smul_mem _ (mem _ (hq a)))
  have size : Fintype.card Index = 4 * 3^7 := by
    rw [Fintype.card_pi,Fin.prod_univ_succ]
    simp [bound]
  unfold box at full
  simpa only [Module.finrank_pi,Fintype.card_coe,size] using finrank_le_of_span_eq_top full

end Endpoint

/-- Every nonempty open interval contains a single parameter bounding
all n-point sets of simultaneous roots of the endpoint equations. -/
theorem endpoint_count_interval (n : ℕ) (p : Fin 8 → Quad)
    (deg : ∀ i, (p i).totalDegree ≤ if i = 0 then 4 else 3) (b a : ℝ) (hba : b < a) :
    ∃ δ : ℝ, b < δ ∧ δ < a ∧ ∀ S : Finset (Point 8), S.card = n →
      (∀ x ∈ S, ∀ i : Fin 8, δ * x i ^ (if i = 0 then 4 else 3) = eval x (p i)) →
        S.card ≤ 4 * 3^7 := by
  obtain ⟨δ,pos,lt,h⟩ := generic_span_interval n p deg b a hba
  refine ⟨δ,pos,lt,?_⟩
  rintro S rfl rel
  exact count_of_span S (h S rel)

/-- A generic, arbitrarily small positive parameter bounds all n-point
sets of simultaneous roots of the endpoint equations. -/
theorem endpoint_count (n : ℕ) (p : Fin 8 → Quad)
    (deg : ∀ i, (p i).totalDegree ≤ if i = 0 then 4 else 3) (a : ℝ) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ < a ∧ ∀ S : Finset (Point 8), S.card = n →
      (∀ x ∈ S, ∀ i : Fin 8, δ * x i ^ (if i = 0 then 4 else 3) = eval x (p i)) →
        S.card ≤ 4 * 3^7 :=
  endpoint_count_interval n p deg 0 a ha

end
end ThreePeaks.Proof
