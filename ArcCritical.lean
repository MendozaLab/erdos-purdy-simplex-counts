module

public import ComponentMilnor

@[expose] public section

/-! Replace an external component estimate by a perturbation adapted to bounded
degree. The first-order equations of the perturbed quartic express all fifth
powers in terms of polynomials of degree at most three. -/

namespace ThreePeaks.Proof.Critical
open MvPolynomial
noncomputable section

def line (x : Point 8) (i : Fin 8) (t : ℝ) : Point 8 :=
  fun j => if j = i then x j + t else x j

@[simp] theorem line_zero (x : Point 8) (i : Fin 8) : line x i 0 = x := by
  ext j
  simp [line]

theorem line_cont (x : Point 8) (i : Fin 8) : Continuous (line x i) := by
  apply continuous_pi
  intro j
  by_cases h : j=i <;> simp [line,h] <;> fun_prop

theorem eval_deriv (q : Quad) (x : Point 8) (i : Fin 8) :
    HasDerivAt (fun t => eval (line x i t) q) (eval x (pderiv i q)) 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using (hasDerivAt_const (0 : ℝ) c)
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    have hX : HasDerivAt (fun t => line x i t j) (eval x (pderiv i (X j))) 0 := by
      by_cases eq : j=i
      · subst j
        simpa [line] using (hasDerivAt_id' (0:ℝ)).const_add (x i)
      · rw [pderiv_X_of_ne eq, map_zero]
        simpa [line, eq] using (hasDerivAt_const (0:ℝ) (x j))
    simp only [pderiv_mul,map_add,map_mul,eval_X]
    simpa only [line_zero] using! hp.mul hX

theorem stationary (q : Quad) (x : Point 8)
    (h : IsLocalMin (fun y => eval y q) x) (i : Fin 8) : eval x (pderiv i q) = 0 := by
  have hm : IsLocalMin (fun y => eval y q) (line x i 0) := by simpa
  exact (hm.comp_continuous (line_cont x i).continuousAt).hasDerivAt_eq_zero (eval_deriv q x i)

theorem degree (q : Quad) (hq : q.totalDegree ≤ 4) (i : Fin 8) :
    (pderiv i q).totalDegree ≤ 3 := by
  apply Finset.sup_le
  intro m hm
  have h : m + Finsupp.single i 1 ∈ q.support := by
    rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have step := (le_totalDegree h).trans hq
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index
    (by rfl)] at step
  exact Nat.le_of_succ_le_succ step

def energy (F : Finset Quad) : Quad := ∑ p ∈ F, p^2
def perturb : Quad := ∑ i : Fin 8, (X i)^6

theorem energy_deg (F : Finset Quad) (h : ∀ p ∈ F, p.totalDegree ≤ 2) :
    (energy F).totalDegree ≤ 4 := by
  apply (totalDegree_finsetSum F (fun p => p^2)).trans
  exact Finset.sup_le fun p hp => (totalDegree_pow p 2).trans (Nat.mul_le_mul_left 2 (h p hp))

theorem energy_nonneg (F : Finset Quad) (x : Point 8) : 0 ≤ eval x (energy F) := by
  simp only [energy,map_sum,map_pow]
  exact Finset.sum_nonneg fun p _ => sq_nonneg _

theorem energy_zero (F : Finset Quad) (x : Point 8) :
    eval x (energy F) = 0 ↔ x ∈ quadZeroSet F := by
  simp only [energy,map_sum,map_pow,Finset.sum_eq_zero_iff_of_nonneg
    (fun p _ => sq_nonneg (eval x p)),sq_eq_zero_iff]
  rfl

theorem perturb_nonneg (x : Point 8) : 0 ≤ eval x perturb := by
  simp only [perturb,map_sum,map_pow,eval_X]
  exact Finset.sum_nonneg fun i _ => by positivity

theorem perturb_deriv (i : Fin 8) (x : Point 8) :
    eval x (pderiv i perturb) = 6 * (x i)^5 := by
  rw [perturb,map_sum,Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    rw [pderiv_pow,pderiv_X_of_ne ne,mul_zero]
  · simp

def remainder (q : Quad) (ε : ℝ) (i : Fin 8) : Quad :=
  C (-(6*ε)⁻¹) * pderiv i q

theorem remainder_degree (q : Quad) (hq : q.totalDegree ≤ 4) (ε : ℝ) (i : Fin 8) :
    (remainder q ε i).totalDegree ≤ 3 := by
  unfold remainder
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  exact degree q hq i

theorem fifth (q : Quad) (ε : ℝ) (he : 0 < ε) (x : Point 8)
    (minimum : IsLocalMin (fun y => eval y q + ε * eval y perturb) x) (i : Fin 8) :
    (x i)^5 = eval x (remainder q ε i) := by
  have h := stationary (q + C ε * perturb) x (by simpa only [map_add,map_mul,eval_C]) i
  rw [map_add,pderiv_C_mul,map_add,map_mul,eval_C,perturb_deriv] at h
  rw [remainder,map_mul,eval_C,neg_mul,← div_eq_inv_mul]
  field_simp
  linarith

end
end ThreePeaks.Proof.Critical
