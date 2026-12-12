module

public import ThirdPeakProof

@[expose] public section

/-!
The diagonal fifth powers give a finite-dimensional bound without invoking
a general theorem about real algebraic varieties. Work on the finite set S
itself. Evaluations of all polynomials on S lie in the span of the monomials
in the exponent box. Conversely every function on S has a polynomial lift.
-/
namespace ThreePeaks.Proof
open MvPolynomial Finset
open scoped Classical BigOperators
noncomputable section

/-- A single basis vector of the real function space on a finite point set.
Each other point can be separated by a single linear polynomial. -/
private theorem point_poly (S : Finset (Point 8)) (a : ↥S) :
    ∃ q : Quad, ∀ x : ↥S, eval x.val q = if x = a then 1 else 0 := by
  have sep (b : ↥S) : ∃ q : Quad, eval a.val q = 1 ∧ (b ≠ a → eval b.val q = 0) := by
    by_cases h : b = a
    · exact ⟨1, map_one _,fun h' => (h' h).elim⟩
    have ne : ∃ i, a.val i ≠ b.val i := by
      by_contra! hv
      exact h (Subtype.ext (funext hv).symm)
    obtain ⟨i,hi⟩ := ne
    refine ⟨C (a.val i - b.val i)⁻¹ * (X i - C (b.val i)),?_,?_⟩
    · simp [sub_ne_zero.mpr hi]
    · intro _
      simp
  choose p good zero using sep
  refine ⟨∏ b, p b, ?_⟩
  intro x
  rw [map_prod]
  split
  · subst x
    exact prod_eq_one (fun b _ => good b)
  · rename_i hx
    exact prod_eq_zero (mem_univ x) (zero x hx)

/-- On a finite set polynomial restrictions span every real-valued function. -/
private theorem span_top_of_eval (S : Finset (Point 8)) (V : Submodule ℝ (↥S → ℝ))
    (mem : ∀ q : Quad, (fun x : ↥S => eval x.val q) ∈ V) : V = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro f
  choose q h using point_poly S
  have eq : f = ∑ a : ↥S, f a • (fun x : ↥S => eval x.val (q a)) := by
    funext x
    simp [Finset.sum_apply, h]
  rw [eq]
  exact V.sum_mem (fun a _ => V.smul_mem _ (mem _))

private def boxVector (S : Finset (Point 8)) (e : Fin 8 → Fin 5) (x : ↥S) : ℝ :=
  eval x.val (monomial (Finsupp.equivFunOnFinite.symm (fun i => (e i).val)) 1)

/-- Strong induction on total degree reduces every monomial outside the
box by a relation with strictly smaller degree on its right-hand side. -/
private theorem box_span (S : Finset (Point 8)) (p : Fin 8 → Quad)
    (deg : ∀ i, (p i).totalDegree ≤ 3)
    (rel : ∀ x ∈ S, ∀ i, (x i)^5 = MvPolynomial.eval x (p i)) :
    Submodule.span ℝ (Set.range (boxVector S)) = ⊤ := by
  let V := Submodule.span ℝ (Set.range (boxVector S))
  let ev := fun (q : Quad) (x : ↥S) => eval x.val q
  apply span_top_of_eval
  intro q
  change ev q ∈ V
  induction q using (measure (fun f : Quad => f.totalDegree)).wf.induction with
  | h q ih =>
    have expand : ev q = ∑ d ∈ q.support, ev (monomial d (q.coeff d)) := by
      funext x
      simp only [Finset.sum_apply, ev]
      rw [← map_sum,← as_sum]
    rw [expand]
    apply V.sum_mem
    intro d hd
    let c := q.coeff d
    by_cases small : ∀ i, d i < 5
    · let e : Fin 8 → Fin 5 := fun i => ⟨d i,small i⟩
      have eq : ev (monomial d c) = c • boxVector S e := by
        funext x
        have d_eq : Finsupp.equivFunOnFinite.symm (fun i => (e i).val) = d :=
          Finsupp.equivFunOnFinite.symm_apply_apply d
        simp [ev,boxVector,d_eq,eval_monomial]
      change ev (monomial d c) ∈ V
      rw [eq]
      exact V.smul_mem c (Submodule.subset_span (Set.mem_range_self e))
    push Not at small
    obtain ⟨i,hi⟩ := small
    let r := d - Finsupp.single i 5
    have fac : r + Finsupp.single i 5 = d :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    have rank : (r.sum fun _ e => e) + 5 ≤ q.totalDegree := by
      have h := le_totalDegree hd
      rw [← fac,Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl] at h
      exact h
    have reduce : ev (monomial d c) = ev (monomial r c * p i) := by
      funext x
      simp only [ev]
      rw [← fac,monomial_add_single,map_mul,map_pow,eval_X,rel x.val x.property,map_mul]
    change ev (monomial d c) ∈ V
    rw [reduce]
    apply ih
    change (monomial r c * p i).totalDegree < q.totalDegree
    have hr : (monomial r c).totalDegree ≤ (r.sum fun _ e => e) :=
      totalDegree_monomial_le r c
    exact (totalDegree_mul _ _).trans_lt ((Nat.add_le_add hr (deg i)).trans_lt (by omega))

/-- Uniform bound for every finite family of simultaneous roots of
the gradient equations arising after a diagonal sixth-power perturbation. -/
theorem critical_count (S : Finset (Point 8)) (p : Fin 8 → Quad)
    (deg : ∀ i, (p i).totalDegree ≤ 3)
    (rel : ∀ x ∈ S, ∀ i, (x i)^5 = MvPolynomial.eval x (p i)) :
    S.card ≤ 5^8 := by
  simpa only [Module.finrank_pi,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin]
    using finrank_le_of_span_eq_top (box_span S p deg rel)

end
end ThreePeaks.Proof
