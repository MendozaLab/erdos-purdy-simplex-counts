module

public import MovingEdge

@[expose] public section

namespace ThreePeaks.Proof
open scoped RealInnerProductSpace
noncomputable section
abbrev V := EuclideanSpace ℝ (Fin 8)
def vec (p : Point 8) : V := WithLp.toLp 2 p
def turnU (u w : V) (t : ℝ) := Real.cos t • u + Real.sin t • w
def turnW (u w : V) (t : ℝ) := (-Real.sin t) • u + Real.cos t • w

theorem orthogonal_turn (u w : V) :
    ∃ t : ℝ, inner ℝ (turnU u w t) (turnW u w t)=0 := by
  let f := fun t => inner ℝ (turnU u w t) (turnW u w t)
  have cf : Continuous f := by unfold f turnU turnW; fun_prop
  have f₀ : f 0=inner ℝ u w := by simp [f,turnU,turnW]
  have fπ : f (Real.pi/2) = -inner ℝ u w := by simp [f,turnU,turnW,real_inner_comm w u]
  have pick (a b : ℝ) (ha : f a ≤ 0) (hb : 0 ≤ f b) : ∃ t, f t=0 := by
    obtain ⟨t,_,h⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ a) (Set.mem_univ b)
      cf.continuousOn (show (0:ℝ) ∈ Set.Icc (f a) (f b) from ⟨ha,hb⟩)
    exact ⟨t,h⟩
  rcases le_total (inner ℝ u w) 0 with h|h
  · exact pick 0 _ (by rwa [f₀]) (by rw [fπ]; linarith)
  · exact pick _ 0 (by rw [fπ]; linarith) (by rwa [f₀])

theorem nonzero_axis (e : Ellipse) (a b : ℝ) (unit : a^2+b^2=1) :
    a • vec e.u + b • vec e.w ≠ 0 := by
  intro h
  have ⟨ha,hb⟩ := e.independent a b (fun i => congrArg (fun p : V => p i) h)
  simp [ha,hb] at unit

def phase (c u w : V) (t : ℝ) := c + Real.cos t • u + Real.sin t • w

theorem phase_ends (c u w : V) : Endpoints c u w (Set.range (phase c u w)) := by
  refine ⟨⟨0,by simp [phase]⟩,⟨Real.pi,by simp [phase,sub_eq_add_neg]⟩,
    ⟨Real.pi/2,by simp [phase]⟩,⟨-(Real.pi/2),by simp [phase,sub_eq_add_neg]⟩⟩

theorem phase_contains (e : Ellipse) (t s : ℝ) :
    e.contains (WithLp.ofLp (phase (vec e.center) (turnU (vec e.u) (vec e.w) t)
      (turnW (vec e.u) (vec e.w) t) s)) := by
  refine ⟨Real.cos (s+t), Real.sin (s+t), Real.cos_sq_add_sin_sq _,?_⟩
  intro i
  change e.center i + (Real.cos s * (Real.cos t * e.u i + Real.sin t * e.w i)) +
    Real.sin s * (-Real.sin t * e.u i + Real.cos t * e.w i) = _
  rw [Real.cos_add,Real.sin_add]
  ring

/-- Roundness expressed in the affine ellipse's original coordinates. -/
def EllipseRound (e : Ellipse) : Prop :=
  ‖vec e.u‖=‖vec e.w‖ ∧ inner ℝ (vec e.u) (vec e.w)=0

/-- On a round affine ellipse every boundary point is at one positive
radius from the given center. -/
theorem ellipse_round_radius (e : Ellipse) (h : EllipseRound e) :
    ∃ r : ℝ, 0<r ∧ ∀ p, e.contains p → ‖vec p - vec e.center‖=r := by
  have positive : 0<‖vec e.u‖ := norm_pos_iff.mpr (by
    simpa using nonzero_axis e 1 0 (by norm_num))
  refine ⟨_,positive,?_⟩
  intro p hp
  obtain ⟨a,b,unit,eq⟩ := hp
  have repr : vec p - vec e.center = a • vec e.u + b • vec e.w := by
    ext i
    change p i-e.center i = a*e.u i+b*e.w i
    rw [eq i]; ring
  rw [repr]
  have sq : ‖a • vec e.u + b • vec e.w‖^2 = ‖vec e.u‖^2 := by
    rw [norm_add_sq_real]
    simp only [real_inner_smul_left,real_inner_smul_right,h.2,mul_zero,add_zero,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← h.1]
    linear_combination ‖vec e.u‖^2 * unit
  nlinarith [norm_nonneg (a • vec e.u + b • vec e.w)]

private theorem undo_turn (u w : V) (t : ℝ) (ort : inner ℝ (turnU u w t) (turnW u w t)=0)
    (round : ‖turnU u w t‖=‖turnW u w t‖) : ‖u‖=‖w‖ ∧ inner ℝ u w=0 := by
  let A := turnU u w t
  let B := turnW u w t
  have unit := Real.cos_sq_add_sin_sq t
  have hu : u = Real.cos t • A - Real.sin t • B := by
    dsimp [A,B,turnU,turnW]
    simp only [smul_add,smul_smul,sub_eq_add_neg,neg_add_rev,← neg_smul]
    match_scalars <;> nlinarith
  have hw : w = Real.sin t • A + Real.cos t • B := by
    dsimp [A,B,turnU,turnW]
    simp only [smul_add,smul_smul]
    match_scalars <;> nlinarith
  have r : ‖A‖=‖B‖ := round
  have o : inner ℝ A B=0 := ort
  have o' : inner ℝ B A=0 := (real_inner_comm ..).trans o
  have h (a b c d : ℝ) :
      inner ℝ (a • A+b • B) (c • A+d • B) = (a*c+b*d)*‖B‖^2 := by
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      o,o',real_inner_self_eq_norm_sq,r]
    ring
  rw [sub_eq_add_neg,← neg_smul] at hu
  constructor
  · have q : ‖u‖^2=‖w‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,hu,hw,h,h]
      ring
    nlinarith [norm_nonneg u,norm_nonneg w]
  · rw [hu,hw,h]; ring

theorem ellipse_slot (e : Ellipse) : ∃ S : Slot V,
    IsPreconnected S.points ∧ (∀ x ∈ S.points, e.contains (WithLp.ofLp x)) ∧
      (S.Round → EllipseRound e) := by
  obtain ⟨t,ort⟩ := orthogonal_turn (vec e.u) (vec e.w)
  let a := turnU (vec e.u) (vec e.w) t
  let b := turnW (vec e.u) (vec e.w) t
  let f := phase (vec e.center) a b
  have cf : Continuous f := by unfold f phase; fun_prop
  refine ⟨⟨Set.range f,vec e.center,a,b,ort,norm_pos_iff.mpr
    (nonzero_axis e _ _ (Real.cos_sq_add_sin_sq t)),norm_pos_iff.mpr
    (nonzero_axis e _ _ (by nlinarith [Real.cos_sq_add_sin_sq t])),
    phase_ends ..⟩,isPreconnected_range cf,?_,undo_turn _ _ t ort⟩
  rintro _ ⟨s,rfl⟩
  exact phase_contains e t s

/-- Two circles in the original affine-ellipse language. The only additional
hypothesis beyond a positive target is its constancy on the full product. -/
theorem two_circles_on_ellipses (F : Fin 4 → Ellipse) (v : ℝ) (hv : 0<v)
    (box : ∀ p : Fin 4 → Point 8, (∀ i, (F i).contains (p i)) →
      tetraGram (p 0) (p 1) (p 2) (p 3)=v) :
    ∃ i j : Fin 4, i≠j ∧ EllipseRound (F i) ∧ EllipseRound (F j) := by
  choose S conn sub transfer using fun i => ellipse_slot (F i)
  obtain ⟨i,j,ne,hi,hj⟩ := two_circles_of_tetraGram S conn v hv
    (fun p hp => box p (fun i => sub i _ (hp i)))
  exact ⟨i,j,ne,transfer i hi,transfer j hj⟩
end
end ThreePeaks.Proof
