module

public import ArcCritical

@[expose] public section

/-! The two extrema of the first coordinate on a small sublevel give one
quartic equation and seven cubic equations. This proof includes singular levels. -/
namespace ThreePeaks.Proof.Critical
open MvPolynomial
noncomputable section

def fourth : Quad := ∑ i : Fin 8, (X i)^4

theorem fourth_nonneg (x : Point 8) : 0 ≤ eval x fourth := by
  simp only [fourth,map_sum,map_pow,eval_X]
  exact Finset.sum_nonneg fun i _ => by positivity

private theorem fourth_deriv (i : Fin 8) (x : Point 8) :
    eval x (pderiv i fourth) = 4 * (x i)^3 := by
  rw [fourth,map_sum,Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    rw [pderiv_pow,pderiv_X_of_ne ne,mul_zero]
  · simp

private theorem slice_stationary (q : Quad) (x : Point 8)
    (h : IsLocalMinOn (fun y => eval y q) {y : Point 8 | y 0 = x 0} x)
    (i : Fin 8) (hi : i ≠ 0) : eval x (pderiv i q) = 0 := by
  have hm : IsLocalMinOn (fun y => eval y q) {y : Point 8 | y 0 = x 0} (line x i 0) :=
    by simpa
  have hs : (Set.univ : Set ℝ) ⊆ line x i ⁻¹' {y | y 0 = x 0} := by
    intro t _
    change line x i t 0 = x 0
    simp [line,Ne.symm hi]
  exact (isLocalMinOn_univ_iff.mp (hm.comp_continuousOn hs (line_cont x i).continuousOn
    (Set.mem_univ _))).hasDerivAt_eq_zero (eval_deriv q x i)

def cubic (q : Quad) (i : Fin 8) : Quad := C (-(4:ℝ)⁻¹) * pderiv i q

def endpointPoly (q : Quad) (t : ℝ) (i : Fin 8) : Quad :=
  if i = 0 then C t - q - ∑ j ∈ Finset.univ.erase (0 : Fin 8), X j * cubic q j
  else cubic q i

theorem endpoint_degree (q : Quad) (hq : q.totalDegree ≤ 4) (t : ℝ) (i : Fin 8) :
    (endpointPoly q t i).totalDegree ≤ if i = 0 then 4 else 3 := by
  have hc (j : Fin 8) : (cubic q j).totalDegree ≤ 3 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C, zero_add]
    exact degree q hq j
  unfold endpointPoly
  split
  · apply (totalDegree_sub ..).trans
    refine max_le ((totalDegree_sub ..).trans (max_le ?_ hq)) ?_
    · simp
    apply (totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro j _
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X]
    exact Nat.add_le_add_left (hc j) 1
  · exact hc _

theorem endpoint_eq (q : Quad) (t δ : ℝ) (x : Point 8)
    (level : eval x q + δ * eval x fourth = t)
    (hm : IsLocalMinOn (fun y => eval y q + δ * eval y fourth) {y : Point 8 | y 0 = x 0} x)
    (i : Fin 8) : δ * x i ^ (if i = 0 then 4 else 3 : ℕ) = eval x (endpointPoly q t i) := by
  have hc (j : Fin 8) (hj : j ≠ 0) : δ * x j ^ 3 = eval x (cubic q j) := by
    have h := slice_stationary (q + C δ * fourth) x (by simpa only [map_add,map_mul,eval_C]) j hj
    rw [map_add,pderiv_C_mul,map_add,map_mul,eval_C,fourth_deriv] at h
    rw [cubic,map_mul,eval_C]
    linarith
  by_cases hi : i = 0
  · subst i
    simp only [endpointPoly,ite_true,map_sub,eval_C,map_sum,map_mul,eval_X]
    have sum : (∑ j ∈ Finset.univ.erase (0 : Fin 8), x j * eval x (cubic q j)) =
        δ * ∑ j ∈ Finset.univ.erase (0 : Fin 8), x j ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← hc j (Finset.mem_erase.mp hj).1]
      ring
    rw [sum]
    simp only [fourth,map_sum,map_pow,eval_X] at level
    rw [← Finset.add_sum_erase _ (fun j => x j ^ 4) (Finset.mem_univ (0 : Fin 8))] at level
    linarith
  · simpa only [endpointPoly,ite_eq_right hi] using hc i hi

end
end ThreePeaks.Proof.Critical
