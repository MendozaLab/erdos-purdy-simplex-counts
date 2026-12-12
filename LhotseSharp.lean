module

public import LhotseClosure
public import LhotseDense
public import LhotseLower

@[expose] public section

/-! A real-variable proof of the sharp six-dimensional coefficient.
All geometric objects and densities use the original unordered Gram count. -/
namespace ThreePeaks.Lhotse

theorem pattern_bound6 (F : Pattern) (S : Fin F.m → Finset (Point 6)) (v : ℝ) (hv : 0 < v)
    (size : ∀ i, 4375 ≤ (S i).card) (box : F.box (fun i => ↑(S i)) v) : 27*F.b ≤ F.m^3 :=
  pattern_bound F (uncovered F S v hv size box)

theorem upper_six : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ P : Finset (Point 6), N ≤ P.card → ∀ v : ℝ, 0 < v →
    (simplexCount 2 P v : ℝ) ≤ (1/27 + ε)*(P.card:ℝ)^3 := by
  intro ε he
  obtain ⟨N,extract⟩ := denseAt 4375 (by decide) ε he
  refine ⟨N,?_⟩
  intro P hP v hv
  by_contra! excess
  obtain ⟨F,S,_,size,_,box,h⟩ := extract P hP v hv excess
  exact h.not_ge (pattern_bound6 F S v hv (fun i => (size i).ge) box)

theorem six_dimensional_triangles : SixDimensionalTriangles := by
  intro ε he
  obtain ⟨N,hu⟩ := upper_six ε he
  obtain ⟨M,hl⟩ := lower_six ε he
  refine ⟨max N M,?_⟩
  intro n hn
  refine ⟨?_,hl n ((le_max_right N M).trans hn)⟩
  intro P hP v hv
  have h := hu P (by rw [hP]; exact (le_max_left N M).trans hn) v hv
  simpa only [hP] using h

end ThreePeaks.Lhotse
