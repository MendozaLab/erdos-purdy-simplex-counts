module

public import ThirdPeakUpper
public import LowerEight

@[expose] public section

/-! Sharp leading coefficient for unordered equal-volume tetrahedra in ℝ⁸.
The main statement is the original proposition in ThreePeaks.lean.
The last two results specialize its Gram parameter to positive volume. -/
namespace ThreePeaks.Proof

theorem eight_dimensional_tetrahedra : EightDimensionalTetrahedra := by
  intro ε he
  obtain ⟨N,hu⟩ := upper_eight ε he
  obtain ⟨M,hl⟩ := lower_eight ε he
  refine ⟨max N M,?_⟩
  intro n hn
  refine ⟨?_,hl n ((le_max_right N M).trans hn)⟩
  intro P hP v hv
  have h := hu P (by rw [hP]; exact (le_max_left N M).trans hn) v hv
  simpa only [hP] using h

/-- The squared, factorial-scaled parameter ranges over all positive reals. -/
theorem exists_volume_parameter (v : ℝ) (hv : 0 < v) :
    ∃ V : ℝ, 0 < V ∧ 36 * V^2 = v := by
  refine ⟨Real.sqrt v / 6, by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt hv.le]
  ring

/-- Explicit volume parameterization. The lower witness uses volume 1/3. -/
theorem sharp_at_positive_volumes :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∀ P : Finset (Point 8), P.card = n → ∀ V : ℝ, 0 < V →
      (simplexCount 3 P (36 * V^2) : ℝ) ≤ (1/256 + ε) * (n : ℝ)^4) ∧
    (∃ P : Finset (Point 8), P.card = n ∧
      (n / 4)^4 ≤ simplexCount 3 P (36 * (1/3 : ℝ)^2)) := by
  intro ε he
  obtain ⟨N,hu⟩ := upper_eight ε he
  refine ⟨N,?_⟩
  intro n hn
  refine ⟨?_,?_⟩
  · intro P hP V hV
    have h := hu P (hP.symm ▸ hn) (36 * V^2) (by positivity)
    simpa only [hP] using h
  · norm_num
    exact Lenz.lower n

end ThreePeaks.Proof
