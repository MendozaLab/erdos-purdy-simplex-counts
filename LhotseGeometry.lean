module

public import LhotseBase
public import LhotseGeometryPair

@[expose] public section

/-!
# Four pair-covered slots require at least eight dimensions

Each pair may use a different fixed witness. Orthogonality concerns only
the direction spans, so the six pairwise statements can be combined.
-/

namespace ThreePeaks.Lhotse
open ThreePeaks.Proof ThreePeaks.Proof.Arc Module
open scoped RealInnerProductSpace
noncomputable section

private theorem areaGram_coordinates (z x y : Point 6) :
    areaGram (WithLp.toLp 2 z) (WithLp.toLp 2 x) (WithLp.toLp 2 y) = triGram z x y := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
    dotProduct (![x,y] i - z) (![x,y] j - z)
  change _ = M.det
  rw [Matrix.det_fin_two]
  simp only [areaGram, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    WithLp.ofLp_sub, star_trivial, M, Matrix.cons_val_zero,
    Matrix.cons_val_one, dotProduct_comm]
  ring

/-- Each pair may independently choose both its witness and its positive Gram level. -/
theorem no_four_levels (U : Fin 4 → Set (Point 6))
    (good : ∀ i, (U i).Infinite ∧ IsPreconnected (U i))
    (cover : ∀ i j, i ≠ j → ∃ v : ℝ, 0 < v ∧ ∃ z : Point 6,
      ∀ x ∈ U i, ∀ y ∈ U j, triGram z x y = v) : False := by
  let X : Fin 4 → Set (EuclideanSpace ℝ (Fin 6)) := fun i => WithLp.toLp 2 '' U i
  have inf (i) : (X i).Infinite := (good i).1.image (WithLp.toLp_injective 2).injOn
  have con (i) : IsPreconnected (X i) :=
    (good i).2.image (WithLp.toLp 2) (PiLp.continuous_toLp 2 _).continuousOn
  have pair (i j : Fin 4) (ne : i ≠ j) :
      dirs (X i) ⟂ dirs (X j) ∧ 2 ≤ finrank ℝ (dirs (X i)) := by
    obtain ⟨v,hv,z,vol⟩ := cover i j ne
    have eq : ∀ x ∈ X i, ∀ y ∈ X j, areaGram (WithLp.toLp 2 z) x y = v := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact (areaGram_coordinates z x y).trans (vol x hx y hy)
    have orth := pair_orthogonal (by simp) (con i) (con j) hv eq
    exact ⟨orth,(pair_section (inf j) orth eq).lower (inf i)⟩
  have ort (i j : Fin 4) (ne : i ≠ j) := (pair i j ne).1
  have low (i j : Fin 4) (ne : i ≠ j) := (pair i j ne).2
  have sep : Disjoint (dirs (X 0)) (dirs (X 1)) :=
    (dirs (X 1)).orthogonal_disjoint.symm.mono_left (ort 0 1 (by decide)).le
  have two := Submodule.finrank_sup_add_finrank_inf_eq (dirs (X 0)) (dirs (X 1))
  rw [sep.eq_bot,finrank_bot,add_zero] at two
  have cap := three_blocks (dirs (X 0) ⊔ dirs (X 1)) (dirs (X 2)) (dirs (X 3)) ⊤
    (sup_le (ort 0 2 (by decide)).le (ort 1 2 (by decide)).le)
    (sup_le (ort 0 3 (by decide)).le (ort 1 3 (by decide)).le)
    (ort 2 3 (by decide)).le le_top
  rw [finrank_top,finrank_euclideanSpace_fin,two] at cap
  have d₀ := low 0 1 (by decide)
  have d₁ := low 1 0 (by decide)
  have d₂ := low 2 3 (by decide)
  have d₃ := low 3 2 (by decide)
  omega

theorem no_four : NoFour := by
  intro U good v hv cover
  exact no_four_levels U good fun i j ne => ⟨v,hv,cover i j ne⟩

end
end ThreePeaks.Lhotse
