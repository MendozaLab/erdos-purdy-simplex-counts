module

public import ThirdPeakProof

@[expose] public section

/-! The degree-four fiber bound on an arbitrary affine ellipse. The complex unit
parameter is global. Multiplication by z² clears all negative exponents, so
the root count includes the point a real rational chart would omit. -/
namespace ThreePeaks.Proof.Cover
noncomputable section
open scoped Classical
open Polynomial

abbrev Pt := Point 8

private def liftCoord (e : Ellipse) (i : Fin 8) : ℂ[X] :=
  C (e.center i : ℂ) * X +
    C ((e.u i : ℂ) / 2) * (X^2 + 1) -
    C (Complex.I * (e.w i : ℂ) / 2) * (X^2 - 1)

private lemma liftCoord_degree (e : Ellipse) (i : Fin 8) :
    (liftCoord e i).natDegree ≤ 2 := by
  refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
  · refine (natDegree_add_le ..).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le ..).trans (by simp)
    · exact (natDegree_C_mul_le ..).trans ((natDegree_add_le ..).trans (by simp))
  · exact (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans (by simp))

private lemma liftCoord_eval (e : Ellipse) (p : Pt) (a b : ℝ) (h : a^2+b^2=1)
    (hp : ∀ i, p i = e.center i + a * e.u i + b * e.w i) (i : Fin 8) :
    (liftCoord e i).eval (a+b*Complex.I) = (a+b*Complex.I)*(p i : ℂ) := by
  simp only [liftCoord, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, hp,
    Complex.ofReal_add, Complex.ofReal_mul]
  have q : ((a:ℂ)+b*Complex.I)*((a:ℂ)-b*Complex.I) = 1 := by
    rw [← sq_sub_sq, mul_pow, Complex.I_sq]
    have hh : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast h
    linear_combination hh
  linear_combination (-(e.u i : ℂ) / 2 - Complex.I * (e.w i : ℂ) / 2) * q -
    ((a:ℂ)+b*Complex.I)*b*(e.w i : ℂ) * Complex.I_sq

private def lifted (e : Ellipse) (p : Quad) : ℂ[X] :=
  ∑ d ∈ p.support, C ((p.coeff d : ℝ) : ℂ) *
    (X^(2 - ∑ i ∈ d.support, d i) * ∏ i ∈ d.support, (liftCoord e i)^(d i))

private theorem lifted_degree (e : Ellipse) (p : Quad) (hp : p.totalDegree ≤ 2) :
    (lifted e p).natDegree ≤ 4 := by
  apply natDegree_sum_le_of_forall_le
  intro d hd
  have hd₂ : (∑ i ∈ d.support, d i) ≤ 2 := (MvPolynomial.le_totalDegree hd).trans hp
  have bd : (∏ i ∈ d.support, (liftCoord e i)^d i).natDegree ≤
      2 * ∑ i ∈ d.support, d i := by
    rw [Finset.mul_sum]
    refine (natDegree_prod_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [mul_comm]
    exact (natDegree_pow_le ..).trans (Nat.mul_le_mul_left _ (liftCoord_degree e i))
  refine (natDegree_C_mul_le ..).trans ((natDegree_mul_le ..).trans ?_)
  rw [natDegree_X_pow]
  omega

private theorem lifted_eval (e : Ellipse) (p : Quad) (hdp : p.totalDegree ≤ 2)
    (x : Pt) (a b : ℝ) (h : a^2+b^2=1)
    (hx : ∀ i, x i = e.center i + a * e.u i + b * e.w i) :
    (lifted e p).eval (a+b*Complex.I) =
      ((a:ℂ)+b*Complex.I)^2 * (MvPolynomial.eval x p : ℂ) := by
  rw [lifted,eval_finsetSum,MvPolynomial.eval_eq,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd₂ : (∑ i ∈ d.support, d i) ≤ 2 := (MvPolynomial.le_totalDegree hd).trans hdp
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_prod,liftCoord_eval e x a b h hx,
    mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Complex.ofReal_mul,
    Complex.ofReal_prod,Complex.ofReal_pow]
  rw [← mul_assoc (_ ^ (2 - _)), ← pow_add,Nat.sub_add_cancel hd₂]
  ring

private lemma parameter_ne (a b : ℝ) (h : a^2+b^2=1) : (a:ℂ)+b*Complex.I ≠ 0 := by
  intro eq
  have ha := congrArg Complex.re eq
  have hb := congrArg Complex.im eq
  simp at ha hb
  simp [ha,hb] at h

/-- A nonidentity quadratic cuts out at most four points of an affine ellipse. -/
theorem fiber_le (e : Ellipse) (f : Pt → ℝ) (h : Slice₂ f)
    (bad : ¬∀ x, e.contains x → f x = 0) (S : Finset Pt)
    (pts : ∀ x ∈ S, e.contains x ∧ f x = 0) : S.card ≤ 4 := by
  obtain ⟨p,dp,hp⟩ := h
  have nz : lifted e p ≠ 0 := by
    intro hz
    apply bad
    intro x hx
    obtain ⟨a,b,hab,he⟩ := hx
    have hv := lifted_eval e p dp x a b hab he
    rw [hz,eval_zero,hp] at hv
    have hf := (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero _ (parameter_ne a b hab))
    exact_mod_cast hf
  choose a b unit rep using fun x : ↥S => (pts x x.2).1
  let z := fun x : ↥S => (a x:ℂ)+b x*Complex.I
  have inj : Function.Injective z := by
    intro x y he
    have ha : a x = a y := by simpa [z] using congrArg Complex.re he
    have hb : b x = b y := by simpa [z] using congrArg Complex.im he
    exact Subtype.ext (funext fun i => by rw [rep x i,rep y i,ha,hb])
  let T := Finset.univ.image z
  have card : T.card = S.card := by simp [T, Finset.card_image_of_injective _ inj]
  rw [← card]
  apply le_trans _ (lifted_degree e p dp)
  apply card_le_degree_of_subset_roots
  intro t ht
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (show t ∈ T from ht)
  rw [mem_roots nz,IsRoot]
  exact (lifted_eval e p dp x _ _ (unit x) (rep x)).trans (by rw [hp,(pts x x.2).2];simp)

end
end ThreePeaks.Proof.Cover
