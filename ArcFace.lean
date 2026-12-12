module

public import ArcSphere
public import MovingEdge

@[expose] public section

/-! A face chosen by a mixed difference gives a positive definite
quadratic on the whole moving direction space, even with translated slots. -/
namespace ThreePeaks.Proof.Arc
open scoped RealInnerProductSpace
open Module
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def dropLine (e : E) : E →ₗ[ℝ] E where
  toFun := foot e
  map_add' := by intros; simp only [foot, inner_add_left,add_smul]; abel
  map_smul' := by intros; simp only [foot,real_inner_smul_left,smul_sub,smul_smul,
    RingHom.id_apply]

theorem drop_zero {d h : E} (zero : dropLine (unitEdge d) h = 0) :
    ∃ a : ℝ, h = a • d := by
  have key := sub_eq_zero.mp (show h-inner ℝ h (unitEdge d) • unitEdge d = 0 from zero)
  exact ⟨_,key.trans (smul_smul ..)⟩

theorem projected_norm {d : E} (hn : d ≠ 0) (q : E) :
    ‖dropLine (unitEdge d) q‖^2 = cut (unitEdge d) q q := by
  rw [← real_inner_self_eq_norm_sq]
  exact foot_inner (unit_edge_norm hn) _ _

theorem gram_height (w z y x : E) (hn : z-w ≠ 0) :
    let L := dropLine (unitEdge (z-w))
    let b := L (y-w)
    let a := L (x-w)
    edgeGram w z y x = ‖z-w‖^2 * (‖b‖^2 * ‖a‖^2 - (inner ℝ b a)^2) := by
  dsimp only
  rw [edge_decomp w z y x hn,projected_norm hn,projected_norm hn]
  rw [show inner ℝ (dropLine (unitEdge (z-w)) (y-w))
      (dropLine (unitEdge (z-w)) (x-w)) = _ from foot_inner (unit_edge_norm hn) (y-w) (x-w)]

theorem chord_lift (X Y : Set E) (L : E →ₗ[ℝ] E)
    (h : ∀ x ∈ X, ∀ a ∈ X, ∀ y ∈ Y, ∀ b ∈ Y, inner ℝ (L (x-a)) (L (y-b)) = 0) :
    ∀ u ∈ dirs X, ∀ v ∈ dirs Y, inner ℝ (L u) (L v) = 0 := by
  intro u hu v hv
  induction hu using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x,hx,a,ha,rfl⟩ := ht
    induction hv using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨y,hy,b,hb,rfl⟩ := hs
      exact h x hx a ha y hy b hb
    | zero => simp
    | add a b _ _ ia ib => rw [map_add,inner_add_right,ia,ib,add_zero]
    | smul r a _ ia => rw [map_smul,real_inner_smul_right,ia,mul_zero]
  | zero => simp
  | add a b _ _ ia ib => rw [map_add,inner_add_left,ia,ib,add_zero]
  | smul r a _ ia => rw [map_smul,real_inner_smul_left,ia,mul_zero]

theorem ortho {X Y : Set E} (h : ¬ Interacts X Y) : dirs X ⟂ dirs Y := by
  apply Submodule.isOrtho_iff_inner_eq.mpr
  intro x hx y hy
  exact chord_lift X Y LinearMap.id (fun a ha b hb c hc d hd =>
    by_contra fun nz => h ⟨a,ha,b,hb,c,hc,d,hd,nz⟩) x hx y hy

theorem project_pair {X Y : Set V} (cx : IsPreconnected X) (cy : IsPreconnected Y)
    {w z : V} (hn : z-w ≠ 0) {v : ℝ} (hv : 0 < v)
    (vol : ∀ x ∈ X, ∀ y ∈ Y, edgeGram w z x y = v) :
    let L := dropLine (unitEdge (z-w))
    ∀ u ∈ dirs X, ∀ t ∈ dirs Y, inner ℝ (L u) (L t) = 0 := by
  apply chord_lift
  intro a ha b hb c hc d hd
  change inner ℝ (foot _ _) (foot _ _) = 0
  rw [foot_inner (unit_edge_norm hn)]
  unfold cut
  apply sub_eq_zero.mpr
  rcases edge_passive (by simp [V]) X Y cx cy w z hn v hv vol with p|p
  · exact (chord_rank p ha hb hc hd).symm
  · rw [real_inner_comm (c-d) (a-b),mul_comm]
    exact (chord_rank p hc hd ha hb).symm

/-- Nonzero determinant on two tests. Taking the double difference removes
all offsets of the affine spans. -/
theorem choose_face {Z W : Set E} (iz : Z.Infinite) (iw : W.Infinite)
    (zw : ¬ Interacts Z W) (y : E) :
    ∃ z ∈ Z, ∃ w ∈ W, ∃ a ∈ dirs Z, ∃ b ∈ dirs W,
      inner ℝ a (z-w)*inner ℝ b (y-w) - inner ℝ b (z-w)*inner ℝ a (y-w) ≠ 0 := by
  obtain ⟨z,hz,t,ht,zt⟩ := iz.nontrivial
  obtain ⟨w,hw,u,hu,wu⟩ := iw.nontrivial
  let a := z-t
  let b := w-u
  have am : a ∈ dirs Z := chord hz ht
  have bm : b ∈ dirs W := chord hw hu
  by_contra! bad
  have h₁ := bad z hz w hw a am b bm
  have h₂ := bad t ht w hw a am b bm
  have h₃ := bad z hz u hu a am b bm
  have h₄ := bad t ht u hu a am b bm
  have eq : inner ℝ a (z-t)*inner ℝ b (w-u) -
      inner ℝ b (z-t)*inner ℝ a (w-u) = 0 := by
    simp only [inner_sub_right] at *
    linear_combination -h₁ + h₂ + h₃ - h₄
  have ab : inner ℝ a (w-u) = 0 := by_contra fun n => zw ⟨z,hz,t,ht,w,hw,u,hu,n⟩
  rw [ab,mul_zero,sub_zero] at eq
  exact (mul_ne_zero (inner_self_ne_zero.mpr (sub_ne_zero.mpr zt))
    (inner_self_ne_zero.mpr (sub_ne_zero.mpr wu))) eq

theorem kill_plane (a b d g h : E)
    (det : inner ℝ a d * inner ℝ b g - inner ℝ b d * inner ℝ a g ≠ 0)
    (ha : inner ℝ a h = 0) (hb : inner ℝ b h = 0)
    (kill : dropLine (unitEdge (dropLine (unitEdge d) g)) (dropLine (unitEdge d) h) = 0) :
    h = 0 := by
  obtain ⟨s,hs⟩ := drop_zero kill
  obtain ⟨r,hr⟩ := drop_zero (show dropLine (unitEdge d) (h - s • g) = 0 by
    rw [map_sub, map_smul,hs,sub_self])
  have e := sub_eq_iff_eq_add.mp hr
  rw [e, inner_add_right,real_inner_smul_right,real_inner_smul_right] at ha hb
  have r0 : r = 0 := (mul_eq_zero.mp (show r * (inner ℝ a d*inner ℝ b g -
      inner ℝ b d*inner ℝ a g) = 0 by
    linear_combination inner ℝ b g * ha - inner ℝ a g * hb)).resolve_right det
  have s0 : s = 0 := (mul_eq_zero.mp (show s * (inner ℝ a d*inner ℝ b g -
      inner ℝ b d*inner ℝ a g) = 0 by
    linear_combination inner ℝ a d * hb - inner ℝ b d * ha)).resolve_right det
  simpa [r0,s0] using e

/-- One face suffices for both injectivity and the section. The axes
of the opposing slots need not pass through a common center. -/
theorem faceSection {X Y Z W : Set V}
    (ix : X.Infinite) (iy : Y.Infinite) (iz : Z.Infinite) (iw : W.Infinite)
    (cx : IsPreconnected X) (cy : IsPreconnected Y)
    (xz : ¬ Interacts X Z) (xw : ¬ Interacts X W) (zw : ¬ Interacts Z W)
    {v : ℝ} (hv : 0 < v)
    (vol : ∀ w ∈ W, ∀ z ∈ Z, ∀ x ∈ X, ∀ y ∈ Y, edgeGram w z x y = v) :
    Section X ∧ Disjoint (dirs X) (dirs Y) := by
  obtain ⟨x₀,hx₀⟩ := ix.nonempty
  obtain ⟨y,hy⟩ := iy.nonempty
  obtain ⟨z,hz,w,hw,a,ha,b,hb,det⟩ := choose_face iz iw zw y
  have hn := edge_ne hv (vol w hw z hz x₀ hx₀ y hy)
  let L := dropLine (unitEdge (z-w))
  let q := L (y-w)
  let M := dropLine (unitEdge q)
  have inj (h) (hm : h ∈ dirs X) (zero : M (L h) = 0) : h = 0 :=
    kill_plane a b _ _ h det ((ortho xz).symm.inner_eq ha hm)
      ((ortho xw).symm.inner_eq hb hm) zero
  have main (x) (hx : x ∈ X) :
      ‖z-w‖^2 * (‖q‖^2 * ‖L (x-w)‖^2 - (inner ℝ q (L (x-w)))^2) = v :=
    (gram_height w z y x hn).symm.trans ((gram_swap_xy ..).trans (vol w hw z hz x hx y hy))
  have qne : q ≠ 0 := by
    intro h
    have v0 := main x₀ hx₀
    simp [h] at v0
    exact hv.ne v0
  constructor
  · refine ⟨M.comp L,w,v/(‖z-w‖^2*‖q‖^2),inj,?_⟩
    intro x hx
    have z0 := norm_ne_zero_iff.mpr hn
    have q0 := norm_ne_zero_iff.mpr qne
    rw [LinearMap.comp_apply, eq_div_iff (mul_ne_zero (pow_ne_zero 2 z0) (pow_ne_zero 2 q0))]
    rw [show ‖M (L (x-w))‖^2 = _ from projected_norm qne (L (x-w))]
    simp only [cut,unitEdge,real_inner_self_eq_norm_sq,real_inner_smul_right]
    rw [real_inner_comm q (L (x-w))]
    calc
      _ = ‖z-w‖^2 * (‖q‖^2 * ‖L (x-w)‖^2 - (inner ℝ q (L (x-w)))^2) := by
        field_simp
      _ = v := main x hx
  · apply Submodule.disjoint_def.mpr
    intro h hx hy'
    have h₀ : L h = 0 := inner_self_eq_zero.mp
      (project_pair cx cy hn hv (vol w hw z hz) h hx h hy')
    exact inj h hx (by rw [h₀,map_zero])

end
end ThreePeaks.Proof.Arc
