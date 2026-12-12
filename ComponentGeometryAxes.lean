module

public import EllipseCircles
public import ArcSphere

@[expose] public section

/-!
# The orthogonal coordinates contributed by each ellipse

Each ellipse contributes its minor axis, and each circle contributes both
axes. One passive endpoint at any single opposite edge suffices to show
orthogonality of these chosen directions for a pair of labels.
-/

namespace ThreePeaks.Proof.Cover

open scoped RealInnerProductSpace
noncomputable section

abbrev Ambient := EuclideanSpace ℝ (Fin 8)

/-- Principal axes ordered by decreasing length. -/
structure Frame (e : Ellipse) where
  u : Ambient
  w : Ambient
  ort : inner ℝ u w = 0
  major : ‖w‖ ≤ ‖u‖
  upos : 0 < ‖u‖
  wpos : 0 < ‖w‖
  onCurve : ∀ t, e.contains (WithLp.ofLp (phase (vec e.center) u w t))

theorem frame_exists (e : Ellipse) : Nonempty (Frame e) := by
  let a := vec e.u
  let b := vec e.w
  obtain ⟨t, h⟩ := orthogonal_turn a b
  have axes : ∃ s, inner ℝ (turnU a b s) (turnW a b s) = 0 ∧
      ‖turnW a b s‖ ≤ ‖turnU a b s‖ := by
    rcases le_total ‖turnW a b t‖ ‖turnU a b t‖ with le|le
    · exact ⟨t,h,le⟩
    have u : turnU a b (t+Real.pi/2) = turnW a b t := by
      simp [turnU, turnW, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have w : turnW a b (t+Real.pi/2) = -turnU a b t := by
      simp [turnU, turnW, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, add_comm]
    refine ⟨t+Real.pi/2, ?_⟩
    rw [u,w,inner_neg_right,real_inner_comm,h,neg_zero,norm_neg]
    exact ⟨rfl,le⟩
  obtain ⟨s,ort,maj⟩ := axes
  exact ⟨⟨_,_,ort,maj,norm_pos_iff.mpr (nonzero_axis e _ _ (Real.cos_sq_add_sin_sq s)),
    norm_pos_iff.mpr (nonzero_axis e _ _ (by nlinarith [Real.cos_sq_add_sin_sq s])),
    phase_contains e s⟩⟩

namespace Frame

variable {e : Ellipse} (F : Frame e)

def points : Set Ambient := Set.range (phase (vec e.center) F.u F.w)

theorem conn : IsPreconnected F.points :=
  isPreconnected_range (by unfold phase; fun_prop)

theorem ends : Endpoints (vec e.center) F.u F.w F.points := phase_ends ..

theorem inf : F.points.Infinite := by
  apply F.conn.infinite_of_nontrivial
  refine ⟨_, F.ends.1, _, F.ends.2.1, ?_⟩
  intro h
  have eq : F.u = -F.u := add_left_cancel (by simpa only [sub_eq_add_neg] using h)
  apply (norm_pos_iff.mp F.upos)
  have hi := congrArg (fun a => inner ℝ F.u a) eq
  simp only [inner_neg_right,real_inner_self_eq_norm_sq] at hi
  exact norm_eq_zero.mp (by nlinarith [F.upos])

/-- The chord span is exactly the span of the two nonzero orthogonal axes. -/
theorem rk : Module.finrank ℝ (Arc.dirs F.points) = 2 := by
  let axis : Fin 2 → Ambient := ![F.u,F.w]
  let U := Submodule.span ℝ (Set.range axis)
  have nz : ∀ i, axis i ≠ 0 := by
    intro i
    fin_cases i
    · exact norm_pos_iff.mp F.upos
    · exact norm_pos_iff.mp F.wpos
  have orth : Pairwise fun i j => inner ℝ (axis i) (axis j) = 0 := by
    intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact F.ort
    · exact (real_inner_comm ..).trans F.ort
    · exact (ne rfl).elim
  have inU (x : Ambient) (hx : x ∈ F.points) : x - vec e.center ∈ U := by
    obtain ⟨s,rfl⟩ := hx
    rw [phase, show vec e.center + Real.cos s • F.u + Real.sin s • F.w -
      vec e.center = Real.cos s • F.u + Real.sin s • F.w by abel]
    exact U.add_mem (U.smul_mem _ (Submodule.subset_span ⟨0,rfl⟩))
      (U.smul_mem _ (Submodule.subset_span ⟨1,rfl⟩))
  have eq : Arc.dirs F.points = U := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact sub_sub_sub_cancel_right x y (vec e.center) ▸ U.sub_mem (inU x hx) (inU y hy)
    · have chord (a : Ambient) (hp : vec e.center + a ∈ F.points)
          (hm : vec e.center - a ∈ F.points) : a ∈ Arc.dirs F.points := by
        have h := (Arc.dirs F.points).smul_mem (1/2:ℝ) (Arc.chord hp hm)
        rwa [show (1/2:ℝ) • (vec e.center + a - (vec e.center - a)) = a by module] at h
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact chord _ F.ends.1 F.ends.2.1
      · exact chord _ F.ends.2.2.1 F.ends.2.2.2
  rw [eq]
  exact (finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero nz orth)).trans
    (Fintype.card_fin 2)

theorem sub : ∀ x ∈ F.points, e.contains (WithLp.ofLp x) := by
  rintro _ ⟨s,rfl⟩
  exact F.onCurve s

theorem equal (r : EllipseRound e) : ‖F.u‖ = ‖F.w‖ := by
  obtain ⟨k,_,hk⟩ := ellipse_round_radius e r
  have val (p : Ambient) (hp : p ∈ F.points) : ‖p-vec e.center‖ = k :=
    hk _ (F.sub _ hp)
  have a := val _ F.ends.1
  have b := val _ F.ends.2.2.1
  rw [add_sub_cancel_left] at a b
  exact a.trans b.symm

/-- Two pairs of antipodal diagonal points give the cross term by polarization. -/
theorem diagonal (p d : Ambient) (k : ℝ)
    (h : ∀ x ∈ F.points, lineValue p d x=k) :
    inner ℝ F.u d * inner ℝ F.w d = 0 := by
  let c := vec e.center
  let t := Real.sqrt 2 / 2
  have ht : 0 < t := by unfold t; positivity
  let a := t • F.u + t • F.w
  let b := t • F.u - t • F.w
  have ends : Endpoints c a b F.points := by
    refine ⟨⟨Real.pi/4, ?_⟩, ⟨Real.pi/4 + Real.pi, ?_⟩, ⟨-(Real.pi/4),?_⟩,
      ⟨-(Real.pi/4)+Real.pi, ?_⟩⟩ <;>
      simp [phase,c,a,b,t,Real.sin_add_pi,Real.cos_add_pi,
        Real.sin_pi_div_four,Real.cos_pi_div_four,sub_eq_add_neg] <;> abel
  have sq : ‖a‖^2 = ‖b‖^2 := by
    simp only [a,b,norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,
      real_inner_smul_right,F.ort,mul_zero,add_zero,sub_zero]
  have bal := passive_balance c a b p d k (h _ ends.1) (h _ ends.2.1)
    (h _ ends.2.2.1) (h _ ends.2.2.2)
  rw [sq,sub_self,zero_mul] at bal
  simp only [a,b,inner_add_left,inner_sub_left,real_inner_smul_left] at bal
  apply (mul_eq_zero.mp (show (4*t^2) * (inner ℝ F.u d * inner ℝ F.w d) = 0 from ?_)).resolve_left
    (by positivity)
  linear_combination -bal

/-- Include the major axis only on circles. -/
def selected (a : Ambient) := a = F.w ∨ (a = F.u ∧ EllipseRound e)

theorem antipodes (a : Ambient) (ha : F.selected a) :
    vec e.center+a ∈ F.points ∧ vec e.center-a ∈ F.points := by
  rcases ha with rfl|⟨rfl,_⟩
  · exact F.ends.2.2
  · exact ⟨F.ends.1,F.ends.2.1⟩

theorem perpendicular (p d : Ambient)
    (k : ℝ) (h : ∀ x ∈ F.points, lineValue p d x=k)
    (a : Ambient) (ha : F.selected a) : inner ℝ a d = 0 := by
  have bal := passive_balance _ _ _ p d k (h _ F.ends.1) (h _ F.ends.2.1)
    (h _ F.ends.2.2.1) (h _ F.ends.2.2.2)
  have minor : inner ℝ F.w d = 0 := by
    rcases mul_eq_zero.mp (F.diagonal p d k h) with zu|zw
    · have nonneg : 0 ≤ (‖F.u‖^2-‖F.w‖^2)*‖d‖^2 := mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) F.major _)) (sq_nonneg _)
      rw [bal,zu] at nonneg
      nlinarith
    · exact zw
  rcases ha with rfl|⟨rfl,hr⟩
  · exact minor
  · rw [F.equal hr,sub_self,zero_mul,minor] at bal
    nlinarith

end Frame
end
end ThreePeaks.Proof.Cover
