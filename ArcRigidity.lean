module

public import ArcFace

@[expose] public section

/-! The complete-product classification in real dimension eight. -/
namespace ThreePeaks.Proof.Arc
open scoped RealInnerProductSpace
open Module
noncomputable section

theorem dimV : finrank ℝ V = 8 := by simp [V]

theorem rank_sum {X Y Z W : Set V}
    (ix : X.Infinite) (iy : Y.Infinite) (iz : Z.Infinite) (iw : W.Infinite)
    (sx : Section X) (sy : Section Y) (sz : Section Z) (sw : Section W)
    (xy : Disjoint (dirs X) (dirs Y))
    (xz : ¬ Interacts X Z) (xw : ¬ Interacts X W) (yz : ¬ Interacts Y Z)
    (yw : ¬ Interacts Y W) (zw : ¬ Interacts Z W) :
    Covered X ∧ Covered Y ∧ Covered Z ∧ Covered W := by
  have pair := Submodule.finrank_sup_add_finrank_inf_eq (dirs X) (dirs Y)
  rw [xy.eq_bot,finrank_bot,add_zero] at pair
  have sum := three_blocks (dirs X ⊔ dirs Y) (dirs Z) (dirs W) ⊤
    (sup_le (ortho xz).le (ortho yz).le) (sup_le (ortho xw).le (ortho yw).le)
    (ortho zw).le le_top
  rw [finrank_top,dimV,pair] at sum
  have hx := sx.lower ix
  have hy := sy.lower iy
  have hz := sz.lower iz
  have hw := sw.lower iw
  exact ⟨sx.covered ix (by omega),sy.covered iy (by omega),
    sz.covered iz (by omega),sw.covered iw (by omega)⟩

def Product (X Y Z W : Set V) (v : ℝ) : Prop :=
  ∀ w ∈ W, ∀ z ∈ Z, ∀ x ∈ X, ∀ y ∈ Y, edgeGram w z x y = v

theorem Product.flip {X Y Z W : Set V} {v : ℝ} (h : Product X Y Z W v) :
    Product Y X Z W v := fun w hw z hz y hy x hx =>
  (gram_swap_xy ..).trans (h w hw z hz x hx y hy)

/-- This argument is also used when two templates share the same pair. -/
theorem transverse {X Y Z W : Set V}
    (ix : X.Infinite) (iy : Y.Infinite) (iz : Z.Infinite) (iw : W.Infinite)
    (cx : IsPreconnected X) (cy : IsPreconnected Y)
    (cz : IsPreconnected Z) (cw : IsPreconnected W)
    {v : ℝ} (hv : 0 < v) (vol : Product X Y Z W v) :
    Disjoint (dirs X) (dirs Y) := by
  by_cases hit : Interacts X Y
  · obtain ⟨xz,xw,_,_,zw⟩ := one_interacting_pair dimV X Y Z W cx cy cz cw
      iz.nonempty iw.nonempty hit v hv vol
    exact (faceSection ix iy iz iw cx cy xz xw zw hv vol).2
  · exact ((dirs Y).orthogonal_disjoint.symm).mono_left (ortho hit).le

theorem interacting {X Y Z W : Set V}
    (ix : X.Infinite) (iy : Y.Infinite) (iz : Z.Infinite) (iw : W.Infinite)
    (cx : IsPreconnected X) (cy : IsPreconnected Y)
    (cz : IsPreconnected Z) (cw : IsPreconnected W)
    (hit : Interacts X Y) {v : ℝ} (hv : 0 < v) (vol : Product X Y Z W v) :
    Covered X ∧ Covered Y ∧ Covered Z ∧ Covered W := by
  obtain ⟨xz,xw,yz,yw,zw⟩ := one_interacting_pair dimV X Y Z W cx cy cz cw
    iz.nonempty iw.nonempty hit v hv vol
  obtain ⟨sx,dis⟩ := faceSection ix iy iz iw cx cy xz xw zw hv vol
  have sy := (faceSection iy ix iz iw cy cx yz yw zw hv vol.flip).1
  have dist := interacting_opposite_distance dimV X Y Z W cx cy cz cw hit v hv vol
  obtain ⟨z,hz⟩ := iz.nonempty
  obtain ⟨w,hw⟩ := iw.nonempty
  have sz : Section Z := ⟨LinearMap.id,w,‖z-w‖^2,fun _ _ h => h,
    fun t ht => dist t ht w hw z hz w hw⟩
  have sw : Section W := by
    refine ⟨LinearMap.id,z,‖z-w‖^2,fun _ _ h => h,?_⟩
    intro u hu
    rw [LinearMap.id_apply,norm_sub_rev]
    exact dist z hz u hu z hz w hw
  exact rank_sum ix iy iz iw sx sy sz sw dis xz xw yz yw zw

theorem classify (X : Fin 4 → Set V)
    (inf : ∀ i, (X i).Infinite) (conn : ∀ i, IsPreconnected (X i))
    (v : ℝ) (hv : 0<v) (vol : ∀ p : Fin 4 → V, (∀ i, p i ∈ X i) →
      edgeGram (p 0) (p 1) (p 2) (p 3)=v) : ∀ i, Covered (X i) := by
  classical
  have box (i j k l : Fin 4) (h : [i,j,k,l].Nodup) : Product (X k) (X l) (X j) (X i) v := by
    intro w hw z hz x hx y hy
    have nd := h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_false_eq_true,
      and_true, not_or, or_false] at h
    let p (t : Fin 4) := if t=i then w else if t=j then z else if t=k then x else y
    have cover : ∀ t : Fin 4, t=i ∨ t=j ∨ t=k ∨ t=l := by omega
    have pi : p i=w := by simp [p]
    have pj : p j=z := by simp [p,Ne.symm h.1.1]
    have pk : p k=x := by simp [p,Ne.symm h.1.2.1,Ne.symm h.2.1.1]
    have pl : p l=y := by simp [p,Ne.symm h.1.2.2,Ne.symm h.2.1.2,Ne.symm h.2.2]
    have mem (t : Fin 4) : p t ∈ X t := by
      rcases cover t with rfl|rfl|rfl|rfl
      · rwa [pi]
      · rwa [pj]
      · rwa [pk]
      · rwa [pl]
    simpa only [pi,pj,pk,pl] using (reordered p i j k l nd).trans (vol p mem)
  by_cases anyPair : ∃ i j : Fin 4, i≠j ∧ Interacts (X i) (X j)
  · obtain ⟨i,j,ij,hit⟩ := anyPair
    obtain ⟨k,l,nd⟩ := (by decide : ∀ i j : Fin 4, i≠j → ∃ k l, [k,l,i,j].Nodup) i j ij
    obtain ⟨hi,hj,hl,hk⟩ := interacting (inf i) (inf j) (inf l) (inf k)
      (conn i) (conn j) (conn l) (conn k) hit hv (box k l i j nd)
    intro t
    have cover : t=i ∨ t=j ∨ t=k ∨ t=l := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
        not_false_eq_true,and_true,not_or,or_false] at nd
      omega
    rcases cover with rfl|rfl|rfl|rfl <;> assumption
  · have no (i j : Fin 4) (ne : i ≠ j) : ¬ Interacts (X i) (X j) :=
      fun h => anyPair ⟨i,j,ne,h⟩
    have sectionAt (i j k l : Fin 4) (nd : [l,k,i,j].Nodup) :=
      faceSection (inf i) (inf j) (inf k) (inf l) (conn i) (conn j)
        (no i k (by simp at nd; omega)) (no i l (by simp at nd; omega))
        (no k l (by simp at nd; omega)) hv (box l k i j nd)
    obtain ⟨s₀,d⟩ := sectionAt 0 1 2 3 (by decide)
    obtain ⟨a,b,c,d'⟩ := rank_sum (inf 0) (inf 1) (inf 2) (inf 3) s₀
      (sectionAt 1 0 2 3 (by decide)).1 (sectionAt 2 3 0 1 (by decide)).1
      (sectionAt 3 2 0 1 (by decide)).1 d (no _ _ (by decide)) (no _ _ (by decide))
      (no _ _ (by decide)) (no _ _ (by decide)) (no _ _ (by decide))
    intro t
    fin_cases t <;> assumption
end
end ThreePeaks.Proof.Arc

namespace ThreePeaks.Proof
/-- Classification on the exact sets, topology and determinant used by
the density argument. No ellipse or smoothness hypothesis is required. -/
theorem connectedEllipseInput : ConnectedEllipseInput := by
  intro U prop v hv box
  let f : Point 8 → Arc.V := WithLp.toLp 2
  have fi : Function.Injective f := (WithLp.equiv 2 (Point 8)).symm.injective
  have fc : Continuous f := by unfold f; fun_prop
  let X (i : Fin 4) := f '' U i
  have vol (p : Fin 4 → Arc.V) (hp : ∀ i, p i ∈ X i) :
      edgeGram (p 0) (p 1) (p 2) (p 3)=v := by
    have mem (i : Fin 4) : WithLp.ofLp (p i) ∈ U i := by
      obtain ⟨q,hq,h⟩ := hp i
      rw [← h]
      exact hq
    exact (edgeGram_coordinates (WithLp.ofLp (p 0)) (WithLp.ofLp (p 1))
      (WithLp.ofLp (p 2)) (WithLp.ofLp (p 3))).trans
        (box _ _ _ _ (mem 0) (mem 1) (mem 2) (mem 3))
  intro i
  obtain ⟨e,he⟩ := Arc.classify X (fun j => (prop j).1.image fi.injOn)
    (fun j => (prop j).2.image f fc.continuousOn) v hv vol i
  exact ⟨e,fun x hx => he (f x) ⟨x,hx,rfl⟩⟩
end ThreePeaks.Proof
