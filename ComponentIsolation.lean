module

public import ComponentMilnor

@[expose] public section

/-!
# Local minima from a finite sample of a totally disconnected zero set

The zeros need not be isolated. Around each sampled point, take a clopen
piece of the compact local zero set and thicken it to an open set whose
boundary misses all zeros. Each small positive perturbation then has a
local minimum in this set. Strict nearest-sample regions distinguish the
minima, and a finite intersection chooses the same perturbation everywhere.
-/

namespace ThreePeaks.Proof
open Set Filter Topology
noncomputable section

theorem isolate_neighborhood {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {Z U : Set X} (closed : IsClosed Z)
    (td : IsTotallyDisconnected Z) (op : IsOpen U) {x : X} (hx : x ∈ Z) (hu : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsCompact (closure V) ∧
      ∀ y ∈ closure V \ V, y ∉ Z := by
  obtain ⟨K,comp,xint,ku⟩ := exists_compact_subset op hu
  let A := K ∩ Z
  have hc : IsCompact A := comp.inter_right closed
  have : CompactSpace A := isCompact_iff_compactSpace.mp hc
  have : TotallyDisconnectedSpace A :=
    totallyDisconnectedSpace_subtype_iff.mpr (fun t ht => td t (ht.trans inter_subset_right))
  let a : A := ⟨x, interior_subset xint, hx⟩
  obtain ⟨C,cl,ha,inside⟩ := exists_isClopen_mem_of_isOpen
    (isOpen_interior.preimage (continuous_subtype_val : Continuous ((↑) : A → X)))
    (show a ∈ ((↑) : A → X) ⁻¹' interior K from xint)
  let B : Set X := ((↑) : A → X) '' C
  let D : Set X := ((↑) : A → X) '' Cᶜ
  have compact : IsCompact B := cl.1.isCompact.image continuous_subtype_val
  have dc : IsClosed D := (cl.2.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have sub : B ⊆ interior K \ D := by
    rintro _ ⟨b,hb,rfl⟩
    refine ⟨inside hb, ?_⟩
    rintro ⟨c,hc,eq⟩
    exact hc ((Subtype.ext eq : c=b).symm ▸ hb)
  obtain ⟨V,vo,bv,vk,vc⟩ := exists_open_between_and_isCompact_closure compact
    (isOpen_interior.sdiff dc) sub
  refine ⟨V,vo,bv ⟨a,ha,rfl⟩,fun y hy => ku (interior_subset (vk (subset_closure hy)).1),
    vc,?_⟩
  rintro y ⟨cy,ny⟩ yz
  let b : A := ⟨y,interior_subset (vk cy).1,yz⟩
  have hb : b ∈ C := by
    by_contra nb
    exact (vk cy).2 ⟨b,nb,rfl⟩
  exact ny (bv ⟨b,hb,rfl⟩)

private theorem minimum_in_neighborhood {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] {f g : X → ℝ}
    (cf : Continuous f) (cg : Continuous g) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (td : IsTotallyDisconnected {x | f x = 0})
    {U : Set X} (op : IsOpen U) {x : X} (hx : f x = 0) (hu : x ∈ U) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ y ∈ U, IsLocalMin (fun p => f p + ε*g p) y := by
  obtain ⟨V,vo,xv,vu,compact,nz⟩ := isolate_neighborhood
    (isClosed_eq cf continuous_const) td op hx hu
  have gap : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ y ∈ closure V \ V, ε*g x < f y := by
    rcases (closure V \ V).eq_empty_or_nonempty with hempty|hne
    · simp [hempty]
    obtain ⟨z,hz,least⟩ := (compact.diff vo).exists_isMinOn hne cf.continuousOn
    have fpos : 0 < f z := lt_of_le_of_ne (hf z) (Ne.symm (nz z hz))
    have ct : Continuous (fun ε : ℝ => ε*g x) := continuous_id.mul continuous_const
    have bound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε*g x < f z :=
      (ct.continuousWithinAt.tendsto.eventually
        (gt_mem_nhds (show (0:ℝ)*g x < f z by simpa using fpos)))
    exact bound.mono (fun _ h y hy => h.trans_le (least hy))
  filter_upwards [gap, self_mem_nhdsWithin] with ε he hp
  obtain ⟨y,hy,hm⟩ := compact.exists_isLocalMin_mem_open subset_closure
    (cf.add (continuous_const.mul cg : Continuous (fun p => ε*g p))).continuousOn
    (subset_closure xv) (fun z hz => by
      change f x + ε*g x < f z + ε*g z
      rw [hx,zero_add]
      exact (he z hz).trans_le (le_add_of_nonneg_right (mul_nonneg (le_of_lt hp) (hg z)))) vo
  exact ⟨y,vu hy,hm⟩

/-- One positive perturbation has distinct ambient local minima in the
strict nearest-sample neighborhoods of all the prescribed zeros. -/
theorem isolate_minima (f g : Point 8 → ℝ) (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (S : Finset (Point 8))
    (zero : ∀ x ∈ S, f x = 0)
    (small : ¬∃ A : Set (Point 8), A.Infinite ∧ IsPreconnected A ∧ A ⊆ {x | f x = 0}) :
    ∃ ε : ℝ, 0<ε ∧ ∃ T : Finset (Point 8), T.card = S.card ∧
      ∀ x ∈ T, IsLocalMin (fun p => f p + ε*g p) x := by
  classical
  have td : IsTotallyDisconnected {x | f x = 0} := by
    intro A sub pre x hx y hy
    by_contra ne
    exact small ⟨A,pre.infinite_of_nontrivial ⟨x,hx,y,hy,ne⟩,pre,sub⟩
  let U (x : S) : Set (Point 8) := ⋂ y : S, ⋂ (_ : x ≠ y),
    {p | dist p x.val < dist p y.val}
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : S, ∃ y ∈ U x, IsLocalMin (fun p => f p + ε*g p) y := by
    refine eventually_all.mpr (fun x => minimum_in_neighborhood cf cg hf hg td ?_
      (zero _ x.prop) ?_)
    · refine isOpen_iInter_of_finite (fun y => isOpen_iInter_of_finite (fun _ => ?_))
      exact isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
    · refine mem_iInter.mpr (fun y => mem_iInter.mpr (fun ne => ?_))
      change dist x.val x.val < dist x.val y.val
      rw [dist_self]
      exact dist_pos.mpr (fun h => ne (Subtype.ext h))
  obtain ⟨ε,he,hpos⟩ := (ev.and self_mem_nhdsWithin).exists
  choose m near localMin using he
  have inj : Function.Injective m := by
    intro x y h
    by_contra ne
    have a : dist (m x) x.val < dist (m x) y.val := mem_iInter.mp (mem_iInter.mp (near x) y) ne
    have b : dist (m y) y.val < dist (m y) x.val := mem_iInter.mp (mem_iInter.mp (near y) x) (Ne.symm ne)
    rw [h] at a
    exact a.not_ge b.le
  refine ⟨ε,hpos,Finset.univ.image m,?_,?_⟩
  · simp [Finset.card_image_of_injective _ inj]
  · intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact localMin x

end
end ThreePeaks.Proof
