module

public import ArcRigidity
public import ComponentGeometryAxes
public import CoverPerm

@[expose] public section

/-! The five-label cap on actual affine ellipses, including translated centers. -/
namespace ThreePeaks.Proof.Cover
open scoped RealInnerProductSpace
open Arc
noncomputable section

private theorem choose_anchor {X Y : Set Ambient} (nx : X.Nonempty) (iy : Y.Infinite) :
    ∃ w ∈ X, ∃ z ∈ Y, z-w ∉ (dirs X ⊔ dirs Y)ᗮ := by
  by_contra! bad
  obtain ⟨w,hw⟩ := nx
  obtain ⟨z,hz,t,ht,ne⟩ := iy.nontrivial
  have hm : z-t ∈ dirs X ⊔ dirs Y := Submodule.mem_sup_right (chord hz ht)
  have eq : inner ℝ (z-t) (z-t) = 0 := by
    have h : inner ℝ (z-t) (z-w) = 0 := bad w hw z hz _ hm
    have g : inner ℝ (z-t) (t-w) = 0 := bad w hw t ht _ hm
    simp only [inner_sub_right] at h g ⊢
    linarith
  exact ne (sub_eq_zero.mp (inner_self_eq_zero.mp eq))

theorem five_cap (E : Fin 5 → Ellipse) (v : ℝ) (hv : 0 < v)
    (boxes : ∀ i j r s, anchored i j r s → Full E v i j r s) : False := by
  let F : ∀ i, Frame (E i) := fun i => Classical.choice (frame_exists (E i))
  let X := fun i => (F i).points
  have inf (i) : (X i).Infinite := (F i).inf
  have conn (i) : IsPreconnected (X i) := (F i).conn
  have prod (i j r s) (h : anchored i j r s) : Arc.Product (X i) (X j) (X r) (X s) v := by
    intro w hw z hz x hx y hy
    rw [gram_reverse y x z w, gram_swap_edge]
    exact (edgeGram_coordinates (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)
      (WithLp.ofLp w)).trans (boxes i j r s h _ ((F i).sub _ hx) _ ((F j).sub _ hy)
        _ ((F r).sub _ hz) _ ((F s).sub _ hw))
  apply five_label_templates (fun i => dirs (X i)) dimV.le (fun i => (F i).rk)
  · intro i j ne
    obtain ⟨r,s,h⟩ := (by decide : ∀ i j : Fin 5, i ≠ j → ∃ r s, anchored i j r s) i j ne
    exact transverse (inf _) (inf _) (inf _) (inf _) (conn _) (conn _) (conn _) (conn _)
      hv (prod i j r s h)
  · intro i j r s h notOrth
    have hit : Interacts (X i) (X j) := by_contra fun no => notOrth (ortho no)
    obtain ⟨ir,is',jr,js,rs⟩ := one_interacting_pair dimV _ _ _ _ (conn i) (conn j)
      (conn r) (conn s) (inf r).nonempty (inf s).nonempty hit v hv (prod i j r s h)
    exact ⟨ortho ir,ortho jr,ortho is',ortho js,ortho rs⟩
  · intro _
    obtain ⟨w,hw,z,hz,out⟩ := choose_anchor (inf 0).nonempty (inf 1)
    have hn : z-w ≠ 0 := by
      intro h
      apply out
      rw [h]
      exact Submodule.zero_mem _
    let L := dropLine (unitEdge (z-w))
    have inner0 (i j) (h : anchored i j 1 0) :
        (dirs (X i)).map L ⟂ (dirs (X j)).map L := by
      apply Submodule.isOrtho_iff_inner_eq.mpr
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact project_pair (conn i) (conn j) hn hv (prod i j 1 0 h w hw z hz) a ha b hb
    refine ⟨L,?_,inner0 2 3 (by decide),inner0 2 4 (by decide),inner0 3 4 (by decide)⟩
    apply Submodule.disjoint_def.mpr
    intro x hx hker
    obtain ⟨t,rfl⟩ := drop_zero (show L x = 0 from hker)
    by_cases ht : t = 0
    · rw [ht,zero_smul]
    · exact False.elim (out ((Submodule.smul_mem_iff _ ht).mp hx))
end
end ThreePeaks.Proof.Cover
