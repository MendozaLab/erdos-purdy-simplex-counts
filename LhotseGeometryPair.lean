module

public import ArcFace

@[expose] public section

/-!
# A pair of connected sets with a common triangle witness

When all triangles with the fixed vertex z have the same positive
Gram determinant, one of the two radii about z is constant. Connectedness
fixes the sign of each corresponding inner product. The two chord spans
are therefore orthogonal. Projecting away one suitable radius in the
other set gives a sphere section of the first set.
-/

namespace ThreePeaks.Lhotse
open ThreePeaks.Proof ThreePeaks.Proof.Arc Module
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def areaGram (z x y : E) : ℝ := ‖x-z‖^2 * ‖y-z‖^2 - (inner ℝ (x-z) (y-z))^2

private lemma orth_of_equal_radius {X Y : Set E} {z : E} {v : ℝ}
    (cx : IsPreconnected X)
    (vol : ∀ x ∈ X, ∀ y ∈ Y, areaGram z x y = v)
    (rad : ∀ x ∈ X, ∀ t ∈ X, ‖x-z‖^2 = ‖t-z‖^2) : dirs X ⟂ dirs Y := by
  have per (x) (hx : x ∈ X) (t) (ht : t ∈ X) (y) (hy : y ∈ Y) :
      inner ℝ (x-t) (y-z) = 0 := by
    rw [show x-t = (x-z)-(t-z) by abel,inner_sub_left,sub_eq_zero]
    apply constant_of_square X cx (fun p => inner ℝ (p-z) (y-z)) (by fun_prop)
      (‖x-z‖^2 * ‖y-z‖^2 - v) _ x hx t ht
    intro p hp
    have h := vol p hp y hy
    rw [areaGram,rad p hp x hx] at h
    linarith
  apply ortho
  rintro ⟨x,hx,t,ht,y,hy,u,hu,h⟩
  apply h
  rw [show y-u = (y-z)-(u-z) by abel,inner_sub_right,
    per x hx t ht y hy,per x hx t ht u hu,sub_zero]

theorem pair_orthogonal [FiniteDimensional ℝ E] (dim : finrank ℝ E ≤ 7)
    {X Y : Set E} {z : E} {v : ℝ}
    (cx : IsPreconnected X) (cy : IsPreconnected Y) (hv : 0 < v)
    (vol : ∀ x ∈ X, ∀ y ∈ Y, areaGram z x y = v) : dirs X ⟂ dirs Y := by
  let f : E → E := fun x => x-z
  have cont : Continuous f := continuous_id.sub continuous_const
  rcases fixed_face_passivity dim (f '' X) (f '' Y) (cx.image f cont.continuousOn)
      (cy.image f cont.continuousOn) v hv (by
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        exact vol x hx y hy) with h|h
  · exact orth_of_equal_radius cx vol fun x hx t ht => h _ ⟨x,hx,rfl⟩ _ ⟨t,ht,rfl⟩
  · apply Submodule.IsOrtho.symm
    refine orth_of_equal_radius (z := z) (v := v) cy ?_
      (fun y hy t ht => h _ ⟨y,hy,rfl⟩ _ ⟨t,ht,rfl⟩)
    intro y hy x hx
    rw [areaGram,mul_comm,real_inner_comm]
    exact vol x hx y hy

/-- A chord of the second set has a nonzero pairing with at least one
of its two endpoint radii. Orthogonality then excludes that radius from
the first chord span, making projection injective there. -/
theorem pair_section {X Y : Set E} {z : E} {v : ℝ} (iy : Y.Infinite)
    (orth : dirs X ⟂ dirs Y) (vol : ∀ x ∈ X, ∀ y ∈ Y, areaGram z x y = v) :
    Section X := by
  obtain ⟨a,ha,b,hb,ne⟩ := iy.nontrivial
  have sel : ∃ y ∈ Y, inner ℝ (y-z) (a-b) ≠ 0 := by
    by_contra! bad
    apply (show inner ℝ (a-b) (a-b) ≠ 0 from inner_self_ne_zero.mpr (sub_ne_zero.mpr ne))
    calc
      inner ℝ (a-b) (a-b) = inner ℝ ((a-z)-(b-z)) (a-b) := by rw [sub_sub_sub_cancel_right]
      _ = 0 := by rw [inner_sub_left,bad a ha,bad b hb,sub_zero]
  obtain ⟨y,hy,hit⟩ := sel
  have hn : y-z ≠ 0 := by intro h; exact hit (by rw [h,inner_zero_left])
  refine ⟨dropLine (unitEdge (y-z)),z,v / ‖y-z‖^2,?_,?_⟩
  · intro h hm zero
    obtain ⟨r,hr⟩ := drop_zero zero
    have hper := orth.inner_eq hm (chord ha hb)
    rw [hr,real_inner_smul_left] at hper
    rw [hr,(mul_eq_zero.mp hper).resolve_right hit,zero_smul]
  intro x hx
  have h0 := norm_ne_zero_iff.mpr hn
  rw [projected_norm hn,eq_div_iff (pow_ne_zero 2 h0)]
  simp only [cut,unitEdge,real_inner_self_eq_norm_sq,real_inner_smul_right]
  calc
    _ = areaGram z x y := by unfold areaGram; field_simp
    _ = v := vol x hx y hy

end
end ThreePeaks.Lhotse
