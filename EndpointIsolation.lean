module

public import ComponentIsolation

@[expose] public section

/-!
# Two slice minima per zero

Fix a level below the positive boundary gaps of disjoint neighborhoods
of the sampled zeros. For all sufficiently small positive perturbations,
the sublevel in each closed neighborhood has two distinct extremes in
coordinate zero. Each extreme lies on the level and minimizes the
perturbed function locally in its coordinate slice. No regularity
hypothesis on the level is needed.
-/

namespace ThreePeaks.Proof
open Set Filter Topology
noncomputable section

def endpointHeight (side : Bool) (p : Point 8) : ℝ :=
  if side then p 0 else -p 0

private lemma taller (side : Bool) {U : Set (Point 8)} (op : IsOpen U)
    {x : Point 8} (hx : x ∈ U) : ∃ y ∈ U, endpointHeight side x < endpointHeight side y := by
  have h : (fun p : Point 8 => p 0) '' U ∈ 𝓝 (x 0) :=
    (isOpenMap_eval (X := fun _ : Fin 8 => ℝ) 0 _ op).mem_nhds (mem_image_of_mem _ hx)
  cases side
  · have l : (fun p : Point 8 => p 0) '' U ∈ 𝓝[<] (x 0) :=
      mem_nhdsWithin_of_mem_nhds h
    obtain ⟨_,⟨y,hy,rfl⟩,lt⟩ := Filter.nonempty_of_mem (inter_mem l self_mem_nhdsWithin)
    exact ⟨y,hy,neg_lt_neg lt⟩
  · have r : (fun p : Point 8 => p 0) '' U ∈ 𝓝[>] (x 0) :=
      mem_nhdsWithin_of_mem_nhds h
    obtain ⟨_,⟨y,hy,rfl⟩,lt⟩ := Filter.nonempty_of_mem (inter_mem r self_mem_nhdsWithin)
    exact ⟨y,hy,lt⟩

lemma slice_min {V : Set (Point 8)} (op : IsOpen V) (comp : IsCompact (closure V))
    {F : Point 8 → ℝ} (cf : Continuous F) {x : Point 8} (xv : x ∈ V) {t : ℝ}
    (below : F x < t) (gap : ∀ p ∈ closure V \ V, t < F p) (side : Bool) :
    ∃ y ∈ V, endpointHeight side x < endpointHeight side y ∧ F y = t ∧
      IsLocalMinOn F {p : Point 8 | p 0 = y 0} y := by
  have ch : Continuous (endpointHeight side) := by
    cases side
    · exact (continuous_apply 0).neg
    · exact continuous_apply 0
  let K := closure V ∩ {p | F p ≤ t}
  have ck : IsCompact K := comp.inter_right (isClosed_le cf continuous_const)
  obtain ⟨y,hy,top⟩ := ck.exists_isMaxOn ⟨x,subset_closure xv,below.le⟩ ch.continuousOn
  have vy : y ∈ V := by
    by_contra h
    exact (gap y ⟨hy.1,h⟩).not_ge hy.2
  have strict (p) (pv : p ∈ V) (lt : F p < t) : endpointHeight side p < endpointHeight side y := by
    obtain ⟨q,⟨qv,qt⟩,better⟩ := taller side
      (op.inter (isOpen_lt cf (continuous_const (y := t)))) (show p ∈ _ from ⟨pv,lt⟩)
    exact better.trans_le (top (show q ∈ K from ⟨subset_closure qv,(show F q < t from qt).le⟩))
  have bound (p : Point 8) (pv : p ∈ V) (same : p 0 = y 0) : t ≤ F p := by
    by_contra! lt
    have h := strict p pv lt
    simp [endpointHeight,same] at h
  refine ⟨y,vy,strict x xv below,le_antisymm hy.2 (bound _ vy rfl),?_⟩
  change ∀ᶠ p in 𝓝[{p : Point 8 | p 0 = y 0}] y, F y ≤ F p
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (op.mem_nhds vy)]
    with p hp pv
  exact hy.2.trans (bound p pv hp)

private lemma endpoints_in_neighborhood {f g : Point 8 → ℝ} (cf : Continuous f)
    (cg : Continuous g) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (td : IsTotallyDisconnected {x | f x = 0})
    {U : Set (Point 8)} (op : IsOpen U) {x : Point 8} (hx : f x = 0) (hu : x ∈ U) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ side : Bool,
      ∃ y ∈ U, endpointHeight side x < endpointHeight side y ∧ f y + δ*g y = t ∧
        IsLocalMinOn (fun p => f p + δ*g p) {p : Point 8 | p 0 = y 0} y := by
  obtain ⟨V,vo,xv,vu,compact,nz⟩ := isolate_neighborhood
    (isClosed_eq cf continuous_const) td op hx hu
  have gap : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ closure V \ V, t < f y := by
    rcases (closure V \ V).eq_empty_or_nonempty with hempty|hne
    · simp [hempty]
    obtain ⟨z,hz,least⟩ := (compact.diff vo).exists_isMinOn hne cf.continuousOn
    have fpos : 0 < f z := lt_of_le_of_ne (hf z) (Ne.symm (nz z hz))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds fpos)] with t ht
    exact fun y hy => lt_of_lt_of_le ht (least hy)
  filter_upwards [gap, self_mem_nhdsWithin] with t ht pos
  have ct : Continuous (fun δ : ℝ => δ*g x) := continuous_id.mul continuous_const
  have sm : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ*g x < t :=
    ct.continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (show (0:ℝ)*g x < t by simpa using (show 0 < t from pos)))
  filter_upwards [sm, self_mem_nhdsWithin] with δ hd dp
  intro side
  obtain ⟨y,yv,h⟩ := slice_min vo compact
    (cf.add (continuous_const.mul cg : Continuous (fun p => δ*g p))) xv
    (show f x + δ*g x < t by rwa [hx,zero_add])
    (fun p hp => (ht p hp).trans_le (le_add_of_nonneg_right (mul_nonneg (le_of_lt dp) (hg p))))
    side
  exact ⟨y,vu yv,h⟩

/-- For a single positive level, every sufficiently small positive perturbation
has two different slice minima on that level for each sampled zero. -/
theorem isolate_endpoints (f g : Point 8 → ℝ) (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (S : Finset (Point 8))
    (zero : ∀ x ∈ S, f x = 0)
    (small : ¬∃ A : Set (Point 8), A.Infinite ∧ IsPreconnected A ∧ A ⊆ {x | f x = 0}) :
    ∃ t : ℝ, 0 < t ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ T : Finset (Point 8), T.card = 2 * S.card ∧ ∀ x ∈ T, f x + δ * g x = t ∧
        IsLocalMinOn (fun p => f p + δ*g p) {p : Point 8 | p 0 = x 0} x := by
  classical
  have td : IsTotallyDisconnected {x | f x = 0} := by
    intro A sub pre x hx y hy
    by_contra ne
    exact small ⟨A,pre.infinite_of_nontrivial ⟨x,hx,y,hy,ne⟩,pre,sub⟩
  let U (x : S) : Set (Point 8) := ⋂ y : S, ⋂ (_ : x ≠ y),
    {p | dist p x.val < dist p y.val}
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x : S, ∀ side : Bool,
      ∃ y ∈ U x, endpointHeight side x.val < endpointHeight side y ∧ f y + δ*g y = t ∧
        IsLocalMinOn (fun p => f p + δ*g p) {p : Point 8 | p 0 = y 0} y := by
    simp only [eventually_all]
    intro x
    have op : IsOpen (U x) := by
      refine isOpen_iInter_of_finite (fun y => isOpen_iInter_of_finite (fun _ => ?_))
      exact isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
    have mem : x.val ∈ U x := by
      refine mem_iInter.mpr (fun y => mem_iInter.mpr (fun ne => ?_))
      change dist x.val x.val < dist x.val y.val
      rw [dist_self]
      exact dist_pos.mpr (fun h => ne (Subtype.ext h))
    simpa only [eventually_all] using
      (endpoints_in_neighborhood cf cg hf hg td op (zero _ x.prop) mem)
  obtain ⟨t,ht,tp⟩ := (ev.and self_mem_nhdsWithin).exists
  obtain ⟨δ₀,dp,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  refine ⟨t,tp,δ₀,dp,?_⟩
  intro δ pos lt
  choose m near side onLevel localMin using sub (show δ ∈ Ioo 0 δ₀ from ⟨pos,lt⟩)
  let pts (a : Bool × S) := m a.2 a.1
  have inj : Function.Injective pts := by
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    change m x b = m y c at h
    have eq : x = y := by
      by_contra ne
      have a : dist (m x b) x.val < dist (m x b) y.val :=
        mem_iInter.mp (mem_iInter.mp (near x b) y) ne
      have d : dist (m y c) y.val < dist (m y c) x.val :=
        mem_iInter.mp (mem_iInter.mp (near y c) x) (Ne.symm ne)
      rw [h] at a
      exact a.not_ge d.le
    subst y
    have hb := side x b
    have hc := side x c
    rw [h] at hb
    cases b <;> cases c <;> first | rfl | (simp [endpointHeight] at hb hc; exact (hb.not_ge hc.le).elim)
  refine ⟨Finset.univ.image pts,?_,?_⟩
  · simp [Finset.card_image_of_injective _ inj]
  · intro y hy
    obtain ⟨⟨b,x⟩,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨onLevel x b,localMin x b⟩

end
end ThreePeaks.Proof
