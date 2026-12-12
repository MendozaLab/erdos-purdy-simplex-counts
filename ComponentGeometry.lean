module

public import ComponentGeometryAxes
public import CoverPerm

@[expose] public section

/-! The support of a pair-covered family of full products uses at most
eight orthogonal coordinates, counting circle labels twice. -/
namespace ThreePeaks.Proof.Cover
open scoped RealInnerProductSpace Classical
noncomputable section

private theorem passive_orthogonal {e f : Ellipse} (F : Frame e) (G : Frame f)
    (w z : Ambient) (hn : z-w ≠ 0) (pas : passiveAt F.points G.points w (unitEdge (z-w)))
    (a b : Ambient) (ha : F.selected a) (hb : G.selected b) :
    inner ℝ a b = 0 := by
  obtain ⟨k,h⟩ := passive_line ⟨_, F.ends.1⟩ hn pas
  have per := F.perpendicular w (z-w) k h a ha
  obtain ⟨ap,am⟩ := F.antipodes a ha
  obtain ⟨bp,bm⟩ := G.antipodes b hb
  have rank := chord_rank pas ap am bp bm
  rw [show vec e.center + a - (vec e.center - a) = a+a by abel,
    show vec f.center + b - (vec f.center - b) = b+b by abel] at rank
  simp only [unitEdge, inner_add_left, inner_add_right, real_inner_smul_right,
    per, mul_zero, add_zero, zero_mul] at rank
  linarith

theorem full_orthogonal {k : ℕ} {E : Fin k → Ellipse} {v : ℝ} (hv : 0 < v)
    {i j r s : Fin k} (full : Full E v i j r s) (F : Frame (E i)) (G : Frame (E j))
    (a b : Ambient) (ha : F.selected a) (hb : G.selected b) :
    inner ℝ a b = 0 := by
  let z := vec (E r).center + vec (E r).u
  let w := vec (E s).center + vec (E s).u
  have hz : (E r).contains (WithLp.ofLp z) :=
    ⟨1,0,by norm_num, fun t => by simp [z,vec]⟩
  have hw : (E s).contains (WithLp.ofLp w) :=
    ⟨1,0,by norm_num, fun t => by simp [w,vec]⟩
  have vol : ∀ x ∈ F.points, ∀ y ∈ G.points, edgeGram w z x y = v := by
    intro x hx y hy
    rw [gram_reverse y x z w, gram_swap_edge]
    exact (edgeGram_coordinates (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)
      (WithLp.ofLp w)).trans (full _ (F.sub x hx) _ (G.sub y hy) _ hz _ hw)
  have hn := edge_ne hv (vol _ F.ends.1 _ G.ends.1)
  rcases edge_passive (by simp [Ambient]) F.points G.points F.conn G.conn w z hn v hv vol
    with pas|pas
  · exact passive_orthogonal F G w z hn pas a b ha hb
  · rw [real_inner_comm]
    exact passive_orthogonal G F w z hn pas b a hb ha

/-- Count one minor axis per label plus a second axis for each circle. -/
theorem support_dimension (k : ℕ) (E : Fin k → Ellipse) (v : ℝ) (hv : 0 < v)
    (S : Finset (Fin k)) (cover : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∃ r ∈ S, ∃ s ∈ S, Full E v i j r s) :
    S.card + (S.filter fun i => EllipseRound (E i)).card ≤ 8 := by
  let F : ∀ i, Frame (E i) := fun i => Classical.choice (frame_exists (E i))
  let C := S.filter fun i => EllipseRound (E i)
  let axis : S ⊕ C → Ambient := Sum.elim (fun i => (F i).w) (fun i => (F i).u)
  have nz : ∀ t, axis t ≠ 0 := by
    rintro (i|i)
    · exact norm_pos_iff.mp (F i).wpos
    · exact norm_pos_iff.mp (F i).upos
  have sep {i j : Fin k} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
      {a b} (ha : (F i).selected a) (hb : (F j).selected b) : inner ℝ a b = 0 := by
    obtain ⟨r,_,s,_,box⟩ := cover i hi j hj ne
    exact full_orthogonal hv box (F i) (F j) _ _ ha hb
  have mixed (i : S) (j : C) : inner ℝ (F i).w (F j).u = 0 := by
    by_cases he : i.val = j.val
    · rw [he,real_inner_comm]
      exact (F j).ort
    · obtain ⟨hj,hr⟩ := Finset.mem_filter.mp j.prop
      exact sep i.prop hj he (.inl rfl) (.inr ⟨rfl,hr⟩)
  have orth : Pairwise fun x y => inner ℝ (axis x) (axis y) = 0 := by
    rintro (i|i) (j|j) ne
    · exact sep i.prop j.prop (fun h => ne (congrArg Sum.inl (Subtype.ext h))) (.inl rfl) (.inl rfl)
    · exact mixed i j
    · rw [real_inner_comm]
      exact mixed j i
    · obtain ⟨hi,ri⟩ := Finset.mem_filter.mp i.prop
      obtain ⟨hj,rj⟩ := Finset.mem_filter.mp j.prop
      exact sep hi hj (fun h => ne (congrArg Sum.inr (Subtype.ext h)))
        (.inr ⟨rfl,ri⟩) (.inr ⟨rfl,rj⟩)
  have cap := (linearIndependent_of_ne_zero_of_inner_eq_zero nz orth).fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at cap
  simpa only [Ambient, finrank_euclideanSpace_fin] using cap

end
end ThreePeaks.Proof.Cover
