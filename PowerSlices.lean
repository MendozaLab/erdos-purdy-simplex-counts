module

public import PowerBase
public import LhotseGram

@[expose] public section

namespace ThreePeaks.Power
open MvPolynomial Lhotse
open ThreePeaks.Proof (Slice₂ gram_separate tetraGram)

private theorem closed8 (g : Point 8 → ℝ) (v : ℝ) (hp : Slice₂ (fun x => g x - v)) :
    ClosedQuad (fun x => g x = v) := by
  obtain ⟨p,h,ev⟩ := hp
  intro x hx
  simp only at ev
  exact ⟨p,h,fun y hy => (ev y).trans (sub_eq_zero.mpr hy),
    by rw [ev]; exact sub_ne_zero.mpr hx⟩

theorem slices8 (v : ℝ) (x : Fin 4 → Point 8) (i : Fin 4) :
    ClosedQuad (fun p => let y := Function.update x i p;
                          tetraGram (y 0) (y 1) (y 2) (y 3) = v) := by
  obtain ⟨a,b,c,d⟩ := gram_separate v
  fin_cases i
  · simpa [Function.update] using closed8 (fun p => tetraGram p (x 1) (x 2) (x 3)) v (a _ _ _)
  · simpa [Function.update] using closed8 (fun p => tetraGram (x 0) p (x 2) (x 3)) v (b _ _ _)
  · simpa [Function.update] using closed8 (fun p => tetraGram (x 0) (x 1) p (x 3)) v (c _ _ _)
  · simpa [Function.update] using closed8 (fun p => tetraGram (x 0) (x 1) (x 2) p) v (d _ _ _)

private theorem last (a b : Point 6) (v : ℝ) : ClosedQuad (fun x => triGram a b x = v) := by
  let q : Fin 6 → MvPolynomial (Fin 6) ℝ := fun i => X i - C (a i)
  let l := ∑ i, C ((b-a) i) * q i
  let s := ∑ i, (q i)^2
  let f := C (dotProduct (b-a) (b-a)) * s - l^2 - C v
  have hq (i) : (q i).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
  have hl : l.totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hq i)
  have hs : s.totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_pow _ 2).trans (by have := hq i; omega)
  have hf : f.totalDegree ≤ 2 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hs)
    · exact (totalDegree_pow _ _).trans (by omega)
  have ev (x) : eval x f = triGram a b x - v := by
    simp [triGram_eq, f, l, q, s, dotProduct, pow_two, Pi.sub_apply]
  intro x hx
  exact ⟨f,hf,fun y hy => (ev y).trans (sub_eq_zero.mpr hy),
    by rw [ev]; exact sub_ne_zero.mpr hx⟩

theorem slices6 (v : ℝ) (x : Fin 3 → Point 6) (i : Fin 3) :
    ClosedQuad (fun p => let y := Function.update x i p;
                          triGram (y 0) (y 1) (y 2) = v) := by
  fin_cases i
  · have e (p) : triGram p (x 1) (x 2) = triGram (x 1) (x 2) p := by rw [swapBase,swapLast]
    simpa [Function.update,e] using last (x 1) (x 2) v
  · have e (p) : triGram (x 0) p (x 2) = triGram (x 0) (x 2) p := by rw [swapLast]
    simpa [Function.update,e] using last (x 0) (x 2) v
  · simpa [Function.update] using last (x 0) (x 1) v

theorem dim6 :
    dim 6 = 28 := by
  let mon : Set (Fin 6 →₀ ℕ) := {d | (d.sum fun _ e => e) ≤ 2}
  let level : ℕ → Finset (Fin 6 →₀ ℕ) := fun n =>
    (Finset.univ : Finset (Fin 6)).finsuppAntidiag n
  have levels : mon = ↑((Finset.range 3).biUnion level) := by
    ext d
    change (d.sum fun _ e => e) ≤ 2 ↔ d ∈ (Finset.range 3).biUnion level
    rw [Finset.mem_biUnion]
    constructor
    · intro hd
      exact ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hd),
        Finset.mem_finsuppAntidiag'.mpr ⟨rfl, Finset.subset_univ _⟩⟩
    · rintro ⟨n, hn, hit⟩
      rw [(Finset.mem_finsuppAntidiag'.mp hit).1]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have disj : (↑(Finset.range 3) : Set ℕ).PairwiseDisjoint level := by
    intro i _ j _ ne
    refine Finset.disjoint_left.mpr ?_
    intro d hi hj
    exact ne ((Finset.mem_finsuppAntidiag'.mp hi).1.symm.trans
      (Finset.mem_finsuppAntidiag'.mp hj).1)
  calc
    _ = Nat.card mon := Module.finrank_eq_nat_card_basis
      (MvPolynomial.basisRestrictSupport ℝ mon)
    _ = 28 := by
      rw [levels, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_biUnion disj]
      simp only [level, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
        Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_zero]
      decide

end ThreePeaks.Power
