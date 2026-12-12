module

public import ThirdPeakProof

@[expose] public section

/-!
# A generic diagonal perturbation

Use monomial replacement as an endomorphism of polynomials of degree at
most n. Even when a replacement preserves total degree, we may avoid the
finitely many eigenvalues of this endomorphism. At any other parameter,
evaluation on the common roots lands in the span of the exponent box.
-/

namespace ThreePeaks.Proof.Endpoint
open MvPolynomial
open scoped Classical BigOperators
noncomputable section

def bound (i : Fin 8) : ℕ := if i = 0 then 4 else 3
abbrev Index := (i : Fin 8) → Fin (bound i)

def boxVector (S : Finset (Point 8)) (e : Index) (x : ↥S) : ℝ :=
  eval x.val (monomial (Finsupp.equivFunOnFinite.symm (fun i => (e i).val)) 1)

def box (S : Finset (Point 8)) := Submodule.span ℝ (Set.range (boxVector S))

def ev (S : Finset (Point 8)) : Quad →ₗ[ℝ] (↥S → ℝ) :=
  LinearMap.pi fun x => (aeval x.val).toLinearMap

theorem ev_apply (S : Finset (Point 8)) (q : Quad) (x : ↥S) :
    ev S q x = eval x.val q := rfl

def Roots (p : Fin 8 → Quad) (δ : ℝ) (S : Finset (Point 8)) : Prop :=
  ∀ x ∈ S, ∀ i, δ * x i ^ bound i = eval x (p i)

/-- Each monomial can be replaced without increasing total degree.
Its discrepancy on the roots comes from an in-box monomial or vanishes. -/
private theorem replacement (p : Fin 8 → Quad) (deg : ∀ i, (p i).totalDegree ≤ bound i)
    (d : Fin 8 →₀ ℕ) :
    ∃ q : Quad, q.totalDegree ≤ (d.sum fun _ e => e) ∧
      ∀ δ S, Roots p δ S → ev S (q - δ • monomial d 1) ∈ box S := by
  by_cases small : ∀ i, d i < bound i
  · refine ⟨0,by simp,?_⟩
    intro δ S _
    let e : Index := fun i => ⟨d i,small i⟩
    have eq : ev S (monomial d 1) = boxVector S e := by
      funext x
      have h : Finsupp.equivFunOnFinite.symm (fun i => (e i).val) = d :=
        Finsupp.equivFunOnFinite.symm_apply_apply d
      rw [ev_apply,boxVector,h]
    rw [zero_sub,map_neg,map_smul,eq]
    exact (box S).neg_mem ((box S).smul_mem _ (Submodule.subset_span (Set.mem_range_self e)))
  push Not at small
  obtain ⟨i,hi⟩ := small
  let r := d - Finsupp.single i (bound i)
  have fac : r + Finsupp.single i (bound i) = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  refine ⟨monomial r 1 * p i, ?_, ?_⟩
  · apply (totalDegree_mul _ _).trans
    rw [← fac,Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
    exact Nat.add_le_add (totalDegree_monomial_le _ _) (deg i)
  intro δ S rel
  have z : ev S (monomial r 1 * p i - δ • monomial d 1) = 0 := by
    funext x
    rw [ev_apply,map_sub,smul_eval,← fac,monomial_add_single,map_mul,map_mul,map_pow,
      eval_X,← rel x.val x.property]
    change _ = (0:ℝ)
    ring
  rw [z]
  exact (box S).zero_mem

/-- The replacement map is chosen before the roots or the perturbation
parameter. The bound n is the degree needed for interpolation. -/
theorem generic_span_interval (n : ℕ) (p : Fin 8 → Quad) (deg : ∀ i, (p i).totalDegree ≤ bound i)
    (b a : ℝ) (hba : b < a) :
    ∃ δ : ℝ, b < δ ∧ δ < a ∧ ∀ S, Roots p δ S →
      ∀ q : Quad, q.totalDegree ≤ n → ev S q ∈ box S := by
  choose r dr hr using replacement p deg
  let basis := basisMonomials (Fin 8) ℝ
  let T : Module.End ℝ Quad := basis.constr ℝ r
  have onMon (d : Fin 8 →₀ ℕ) : T (monomial d 1) = r d := basis.constr_basis ℝ r d
  let V := restrictTotalDegree (Fin 8) ℝ n
  have stable : V ≤ V.comap T := by
    change restrictTotalDegree (Fin 8) ℝ n ≤ V.comap T
    rw [restrictTotalDegree,restrictSupport_eq_span,Submodule.span_le]
    rintro _ ⟨d,hd,rfl⟩
    change T (monomial d 1) ∈ restrictTotalDegree (Fin 8) ℝ n
    rw [onMon,mem_restrictTotalDegree]
    exact (dr d).trans hd
  let U : Module.End ℝ V := T.restrict (fun _ hx => stable hx)
  obtain ⟨δ,⟨pos,lt⟩,avoid⟩ := (Set.Ioo_infinite hba).exists_notMem_finite U.finite_hasEigenvalue
  have surj : Function.Surjective ⇑(U - δ • (1 : Module.End ℝ V)) := by
    apply LinearMap.surjective_of_injective
    rw [← LinearMap.ker_eq_bot, ← Module.End.eigenspace_def]
    exact not_ne_iff.mp avoid
  refine ⟨δ,pos,lt,?_⟩
  intro S roots
  have all : ⊤ ≤ (box S).comap ((ev S).comp (T - δ • (1 : Module.End ℝ Quad))) := by
    rw [← basis.span_eq,Submodule.span_le]
    rintro _ ⟨d,rfl⟩
    change ev S (T (monomial d 1) - δ • monomial d 1) ∈ box S
    rw [onMon]
    exact hr d δ S roots
  intro q hq
  obtain ⟨w,hw⟩ := surj ⟨q,(mem_restrictTotalDegree _ _ _).mpr hq⟩
  have eq : T w.val - δ • w.val = q := congrArg Subtype.val hw
  rw [← eq]
  exact all (show w.val ∈ (⊤ : Submodule ℝ Quad) from Submodule.mem_top)

/-- Specialization to positive parameters arbitrarily close to zero. -/
theorem generic_span (n : ℕ) (p : Fin 8 → Quad) (deg : ∀ i, (p i).totalDegree ≤ bound i)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ < a ∧ ∀ S, Roots p δ S →
      ∀ q : Quad, q.totalDegree ≤ n → ev S q ∈ box S :=
  generic_span_interval n p deg 0 a ha

end
end ThreePeaks.Proof.Endpoint
