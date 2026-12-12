module

public import ThreePeaks

@[expose] public section

namespace ThreePeaks.Proof
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Four principal-axis endpoints suffice to test roundness on a sphere. -/
theorem sphere_axes (r u w : E) (k : ℝ)
    (hu : ‖r + u‖^2 = k) (hu' : ‖r - u‖^2 = k)
    (hw : ‖r + w‖^2 = k) (hw' : ‖r - w‖^2 = k) : ‖u‖ = ‖w‖ := by
  rw [norm_add_sq_real] at hu hw
  rw [norm_sub_sq_real] at hu' hw'
  nlinarith [norm_nonneg u, norm_nonneg w]

def Endpoints (c u w : E) (S : Set E) :=
  c + u ∈ S ∧ c - u ∈ S ∧ c + w ∈ S ∧ c - w ∈ S

private theorem round_of_constant (c u w p : E) (S : Set E) (h : Endpoints c u w S)
    (k : ℝ) (hs : ∀ x ∈ S, ‖x-p‖^2 = k) : ‖u‖ = ‖w‖ := by
  apply sphere_axes (c-p) u w k
  · convert hs _ h.1 using 2; abel_nf
  · convert hs _ h.2.1 using 2; abel_nf
  · convert hs _ h.2.2.1 using 2; abel_nf
  · convert hs _ h.2.2.2 using 2; abel_nf

/-- Passive noncircle in the orthogonal branch. Both opposite principal-axis
pairs have equal lengths. Axis projection and passive identity are hypotheses. -/
theorem two_circles_of_passive_axis (Z W : Set E) (cz uz vz cw uw vw a : E)
    (hz : Endpoints cz uz vz Z) (hw : Endpoints cw uw vw W)
    (s b : ℝ) (hs : s ≠ 0)
    (projection : ∀ z ∈ Z, ∀ w ∈ W, inner ℝ a (z-w) = b)
    (axis : ∀ z ∈ Z, ∀ w ∈ W, (inner ℝ a (z-w))^2 = s^2 * ‖z-w‖^2) :
    ‖uz‖ = ‖vz‖ ∧ ‖uw‖ = ‖vw‖ := by
  have dist (z) (h : z ∈ Z) (w) (h' : w ∈ W) : ‖z-w‖^2 = b^2/s^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hs)).2
    rw [mul_comm, ← axis z h w h', projection z h w h']
  constructor
  · exact round_of_constant cz uz vz (cw+uw) Z hz _ (fun z h => dist z h _ hw.1)
  · apply round_of_constant cw uw vw (cz+uz) W hw (b^2/s^2)
    intro w h
    rw [norm_sub_rev]
    exact dist _ hz.1 w h

/-- Scaled squared distance to the line through w with direction d. -/
def lineValue (w d x : E) : ℝ := ‖d‖^2 * ‖x-w‖^2 - (inner ℝ (x-w) d)^2

/-- Comparing opposite endpoints cancels translations and first harmonics. -/
theorem passive_balance (c u v w d : E) (k : ℝ)
    (h₁ : lineValue w d (c+u) = k) (h₂ : lineValue w d (c-u) = k)
    (h₃ : lineValue w d (c+v) = k) (h₄ : lineValue w d (c-v) = k) :
    (‖u‖^2-‖v‖^2)*‖d‖^2 = (inner ℝ u d)^2 - (inner ℝ v d)^2 := by
  unfold lineValue at *
  rw [show c+u-w = (c-w)+u by abel, norm_add_sq_real, inner_add_left] at h₁
  rw [show c-u-w = (c-w)-u by abel, norm_sub_sq_real, inner_sub_left] at h₂
  rw [show c+v-w = (c-w)+v by abel, norm_add_sq_real, inner_add_left] at h₃
  rw [show c-v-w = (c-w)-v by abel, norm_sub_sq_real, inner_sub_left] at h₄
  simp only [inner_sub_left] at h₁ h₂ h₃ h₄
  linear_combination (h₁+h₂-h₃-h₄)/2

/-- Orthogonal branch directly from line-passivity and fixed projections
of opposite differences onto the two principal axes of one noncircle. -/
theorem two_circles_of_line_passivity (X Z W : Set E) (c u v cz uz vz cw uw vw : E)
    (hx : Endpoints c u v X) (hz : Endpoints cz uz vz Z) (hw : Endpoints cw uw vw W)
    (unequal : ‖u‖ ≠ ‖v‖) (b₁ b₂ : ℝ)
    (proj₁ : ∀ z ∈ Z, ∀ w ∈ W, inner ℝ u (z-w) = b₁)
    (proj₂ : ∀ z ∈ Z, ∀ w ∈ W, inner ℝ v (z-w) = b₂)
    (passive : ∀ z ∈ Z, ∀ w ∈ W, ∃ k, ∀ x ∈ X, lineValue w (z-w) x = k) :
    ‖uz‖ = ‖vz‖ ∧ ‖uw‖ = ‖vw‖ := by
  have nz : ‖u‖^2-‖v‖^2 ≠ 0 := by
    intro h
    exact unequal (by nlinarith [norm_nonneg u, norm_nonneg v])
  have dist (z) (zmem : z ∈ Z) (w) (wmem : w ∈ W) :
      ‖z-w‖^2 = (b₁^2-b₂^2)/(‖u‖^2-‖v‖^2) := by
    obtain ⟨k,h⟩ := passive z zmem w wmem
    have bal := passive_balance c u v w (z-w) k (h _ hx.1) (h _ hx.2.1)
      (h _ hx.2.2.1) (h _ hx.2.2.2)
    rw [proj₁ z zmem w wmem, proj₂ z zmem w wmem] at bal
    exact (eq_div_iff nz).mpr ((mul_comm ..).trans bal)
  constructor
  · exact round_of_constant cz uz vz (cw+uw) Z hz _ (fun z h => dist z h _ hw.1)
  · apply round_of_constant cw uw vw (cz+uz) W hw ((b₁^2-b₂^2)/(‖u‖^2-‖v‖^2))
    intro w h
    rw [norm_sub_rev]
    exact dist _ hz.1 w h


structure Slot (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  points : Set E
  center : E
  u : E
  w : E
  orthogonal : inner ℝ u w = 0
  positiveU : 0 < ‖u‖
  positiveW : 0 < ‖w‖
  ends : Endpoints center u w points

def Slot.Round (X : Slot E) := ‖X.u‖ = ‖X.w‖

private theorem round_pair (Z W : Slot E) (k : ℝ)
    (dist : ∀ z ∈ Z.points, ∀ w ∈ W.points, ‖z-w‖^2 = k) : Z.Round ∧ W.Round := by
  constructor
  · exact round_of_constant _ _ _ _ _ Z.ends k (fun z h => dist z h _ W.ends.1)
  · apply round_of_constant _ _ _ (Z.center+Z.u) _ W.ends k
    intro w h
    rw [norm_sub_rev]
    exact dist _ Z.ends.1 w h

/-- With fixed axis projections, a passive nonround slot determines the
opposite squared length, independently of which opposite points were used. -/
private theorem length_of_passive (X : Slot E) (hn : ¬X.Round) (z w : E)
    (a b : ℝ) (ha : inner ℝ X.u (z-w) = a) (hb : inner ℝ X.w (z-w) = b)
    (hp : ∃ k, ∀ x ∈ X.points, lineValue w (z-w) x = k) :
    ‖z-w‖^2 = (a^2-b^2)/(‖X.u‖^2-‖X.w‖^2) := by
  obtain ⟨k,h⟩ := hp
  have bal := passive_balance _ _ _ _ _ k (h _ X.ends.1) (h _ X.ends.2.1)
    (h _ X.ends.2.2.1) (h _ X.ends.2.2.2)
  rw [ha,hb] at bal
  apply (eq_div_iff ?_).2 ((mul_comm ..).trans bal)
  intro he
  apply hn
  unfold Slot.Round
  nlinarith [norm_nonneg X.u, norm_nonneg X.w]

/-- The passive slot may switch on every moving edge. Connectedness forces
one opposite length when both candidate slots are nonround with fixed projections. -/
theorem round_pair_of_switching_passivity (X Y Z W : Slot E)
    (nx : ¬X.Round) (ny : ¬Y.Round)
    (cz : IsPreconnected Z.points) (cw : IsPreconnected W.points)
    (a b c d : ℝ)
    (proj : ∀ z ∈ Z.points, ∀ w ∈ W.points,
      inner ℝ X.u (z-w) = a ∧ inner ℝ X.w (z-w) = b ∧
      inner ℝ Y.u (z-w) = c ∧ inner ℝ Y.w (z-w) = d)
    (pass : ∀ z ∈ Z.points, ∀ w ∈ W.points,
      (∃ k, ∀ x ∈ X.points, lineValue w (z-w) x = k) ∨
      (∃ k, ∀ y ∈ Y.points, lineValue w (z-w) y = k)) : Z.Round ∧ W.Round := by
  let f (p : E × E) : ℝ := ‖p.1-p.2‖^2
  let S := Z.points ×ˢ W.points
  have hc : IsPreconnected (f '' S) := (cz.prod cw).image f (by fun_prop)
  have hf : (f '' S).Finite := by
    apply (Set.toFinite { (a^2-b^2)/(‖X.u‖^2-‖X.w‖^2),
      (c^2-d^2)/(‖Y.u‖^2-‖Y.w‖^2) }).subset
    rintro _ ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩
    obtain ⟨ha,hb,hc',hd⟩ := proj z hz w hw
    rcases pass z hz w hw with hx | hy
    · exact Or.inl (length_of_passive X nx z w a b ha hb hx)
    · exact Or.inr (length_of_passive Y ny z w c d hc' hd hy)
  have one := hc.isDiscrete_iff_subsingleton.mp hf.isDiscrete
  apply round_pair Z W (f (Z.center+Z.u,W.center+W.u))
  intro z hz w hw
  exact one ⟨(z,w),⟨hz,hw⟩,rfl⟩ ⟨_,⟨Z.ends.1,W.ends.1⟩,rfl⟩

/-- Conclusions about the passive endpoint used in the orthogonal case. -/
def PassiveOpposite (X Z W : Slot E) : Prop :=
  (∃ a b : ℝ, ∀ z ∈ Z.points, ∀ w ∈ W.points,
    inner ℝ X.u (z-w) = a ∧ inner ℝ X.w (z-w) = b) ∧
  ∀ z ∈ Z.points, ∀ w ∈ W.points, ∃ k, ∀ x ∈ X.points, lineValue w (z-w) x = k

private theorem round_from_passive {X Z W : Slot E} (nonround : ¬X.Round)
    (pass : PassiveOpposite X Z W) : Z.Round ∧ W.Round := by
  obtain ⟨⟨a,b,h⟩,p⟩ := pass
  exact two_circles_of_line_passivity _ _ _ _ _ _ _ _ _ _ _ _ X.ends Z.ends W.ends
    nonround a b (fun z hz w hw => (h z hz w hw).1) (fun z hz w hw => (h z hz w hw).2) p

/-- Four-slot conclusion given the two precise geometric branches.
In the first branch only a constant cross-distance is assumed. -/
theorem two_circle_template (X : Fin 4 → Slot E)
    (branches :
      (∃ k l : Fin 4, k ≠ l ∧ ∃ d : ℝ,
        ∀ z ∈ (X k).points, ∀ w ∈ (X l).points, ‖z-w‖^2 = d) ∨
      (∀ i j k l : Fin 4, [i,j,k,l].Nodup →
        PassiveOpposite (X i) (X k) (X l) ∨ PassiveOpposite (X j) (X k) (X l))) :
    ∃ i j : Fin 4, i ≠ j ∧ (X i).Round ∧ (X j).Round := by
  classical
  rcases branches with ⟨k,l,h,d,dist⟩ | passive
  · exact ⟨k,l,h,round_pair _ _ d dist⟩
  · by_contra none
    have force (i j k l : Fin 4) (distinct : [i,j,k,l].Nodup) (kl : k ≠ l)
        (hi : ¬(X i).Round) (hj : ¬(X j).Round) : False := by
      rcases passive i j k l distinct with p | p
      · exact none ⟨k,l,kl,round_from_passive hi p⟩
      · exact none ⟨k,l,kl,round_from_passive hj p⟩
    by_cases h₀ : (X 0).Round
    · apply force 1 2 0 3 (by decide) (by decide)
      · exact fun h => none ⟨0,1,by decide,h₀,h⟩
      · exact fun h => none ⟨0,2,by decide,h₀,h⟩
    · by_cases h₁ : (X 1).Round
      · apply force 0 2 1 3 (by decide) (by decide) h₀
        exact fun h => none ⟨1,2,by decide,h₁,h⟩
      · exact force 0 1 2 3 (by decide) (by decide) h₀ h₁

section Dimensions
variable [FiniteDimensional ℝ E]

/-- Rank of three pairwise orthogonal blocks inside any carrier. -/
theorem three_blocks (A B C K : Submodule ℝ E) (ab : A ≤ Bᗮ)
    (ac : A ≤ Cᗮ) (bc : B ≤ Cᗮ) (inside : A ⊔ B ⊔ C ≤ K) :
    Module.finrank ℝ A + Module.finrank ℝ B + Module.finrank ℝ C ≤ Module.finrank ℝ K := by
  have h₁ : Disjoint A B := (B.orthogonal_disjoint.symm).mono_left ab
  have h₂ : Disjoint (A ⊔ B) C := (C.orthogonal_disjoint.symm).mono_left (sup_le ac bc)
  have e₁ := Submodule.finrank_sup_add_finrank_inf_eq A B
  have e₂ := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ B) C
  rw [h₁.eq_bot, finrank_bot, add_zero] at e₁
  rw [h₂.eq_bot, finrank_bot, add_zero] at e₂
  rw [← e₁, ← e₂]
  exact Submodule.finrank_mono inside

/-- Handles both the 4+2+4 interacting blocks and the three projected
two-planes in a carrier of dimension at most four. -/
theorem five_label_obstruction (A B C K : Submodule ℝ E) (ab : A ≤ Bᗮ)
    (ac : A ≤ Cᗮ) (bc : B ≤ Cᗮ) (inside : A ⊔ B ⊔ C ≤ K)
    (ranks :
      (Module.finrank ℝ A = 4 ∧ Module.finrank ℝ B = 2 ∧ Module.finrank ℝ C = 4 ∧
        Module.finrank ℝ K ≤ 8) ∨
      (Module.finrank ℝ A = 2 ∧ Module.finrank ℝ B = 2 ∧ Module.finrank ℝ C = 2 ∧
        Module.finrank ℝ K ≤ 4)) : False := by
  have := three_blocks A B C K ab ac bc inside
  rcases ranks with h | h <;> omega
end Dimensions


/-- Projected principal axes of lengths A>B have equal projected lengths and
zero cross term. x,y are the direction cosines of the opposite unit line. -/
theorem passive_axis_cosines {A B x y : ℝ} (pos : 0 < B) (major : B < A)
    (cross : x*y = 0) (equal : A^2*(1-x^2) = B^2*(1-y^2)) :
    y = 0 ∧ x^2 = 1-B^2/A^2 := by
  have big : B^2 < A^2 := by nlinarith [mul_pos (sub_pos.mpr major) (show 0 < A+B by linarith)]
  have hy : y = 0 := by
    rcases mul_eq_zero.mp cross with hx | hy
    · subst x
      nlinarith [sq_nonneg (B*y)]
    · exact hy
  refine ⟨hy, ?_⟩
  have nz : A ≠ 0 := by linarith
  rw [hy] at equal
  field_simp
  nlinarith

section Five
open scoped InnerProductSpace
variable [FiniteDimensional ℝ E]

/-- The two interacting-anchor cases after relabeling. P,Q and S,T
are transverse pairs. Orthogonality across the three blocks is sufficient. -/
theorem interacting_five (P Q R S T : Submodule ℝ E)
    (dims : ∀ U ∈ [P,Q,R,S,T], Module.finrank ℝ U = 2)
    (pq : Disjoint P Q) (st : Disjoint S T)
    (pr : P ⟂ R) (qr : Q ⟂ R)
    (ps : P ⟂ S) (pt : P ⟂ T) (qs : Q ⟂ S) (qt : Q ⟂ T)
    (rs : R ⟂ S) (rt : R ⟂ T) (dim : Module.finrank ℝ E ≤ 8) : False := by
  have hp := dims P (by simp)
  have hq := dims Q (by simp)
  have hr := dims R (by simp)
  have hs := dims S (by simp)
  have ht := dims T (by simp)
  have d₁ := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have d₂ := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [pq.eq_bot, finrank_bot, add_zero, hp, hq] at d₁
  rw [st.eq_bot, finrank_bot, add_zero, hs, ht] at d₂
  apply five_label_obstruction (P ⊔ Q) R (S ⊔ T) ⊤
  · exact (Submodule.isOrtho_sup_left.mpr ⟨pr,qr⟩).le
  · exact (Submodule.isOrtho_sup_left.mpr ⟨Submodule.isOrtho_sup_right.mpr ⟨ps,pt⟩,
      Submodule.isOrtho_sup_right.mpr ⟨qs,qt⟩⟩).le
  · exact (Submodule.isOrtho_sup_right.mpr ⟨rs,rt⟩).le
  · exact le_top
  · left
    exact ⟨d₁, hr, d₂, by simpa using dim⟩

/-- Remaining anchor case. f is the chosen projection restricted to the
outer carrier K. Injectivity and orthogonality of the images are explicit. -/
theorem projected_five (K : Submodule ℝ E) (P Q R : Submodule ℝ K) (f : K →ₗ[ℝ] E)
    (inj : Function.Injective f) (hk : Module.finrank ℝ K ≤ 4)
    (hp : Module.finrank ℝ P = 2) (hq : Module.finrank ℝ Q = 2) (hr : Module.finrank ℝ R = 2)
    (pq : P.map f ⟂ Q.map f) (pr : P.map f ⟂ R.map f) (qr : Q.map f ⟂ R.map f) : False := by
  apply five_label_obstruction (P.map f) (Q.map f) (R.map f) (LinearMap.range f) pq.le pr.le qr.le
  · exact sup_le (sup_le (LinearMap.map_le_range) (LinearMap.map_le_range)) (LinearMap.map_le_range)
  · right
    exact ⟨(Submodule.equivMapOfInjective f inj P).finrank_eq.symm.trans hp,
      (Submodule.equivMapOfInjective f inj Q).finrank_eq.symm.trans hq,
      (Submodule.equivMapOfInjective f inj R).finrank_eq.symm.trans hr,
      (LinearMap.finrank_range_le f).trans hk⟩

/-- The three four-sets AB12, AB13, AB23 use labels 0 and 1 as anchors. -/
abbrev anchored (i j r s : Fin 5) :=
  [i,j,r,s].Nodup ∧ (0 : Fin 5) ∈ [i,j,r,s] ∧ (1 : Fin 5) ∈ [i,j,r,s]

/-- An interacting pair with an anchor belongs to two templates sharing a
third vertex. This finite index check makes the relabeling explicit. -/
private theorem anchor_completion : ∀ i j : Fin 5, i < 2 → i ≠ j →
    ∃ r s t : Fin 5, anchored i j r s ∧ anchored i j r t ∧ s ≠ t := by decide

/-- Five-label geometric obstruction from template-local facts. The no-anchor
projection hypothesis is invoked only when both anchors are orthogonal to
all other planes. -/
theorem five_label_templates (U : Fin 5 → Submodule ℝ E)
    (dim : Module.finrank ℝ E ≤ 8) (planes : ∀ i, Module.finrank ℝ (U i) = 2)
    (transverse : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (onePair : ∀ i j r s, anchored i j r s → ¬ (U i ⟂ U j) →
      (U i ⟂ U r) ∧ (U j ⟂ U r) ∧ (U i ⟂ U s) ∧ (U j ⟂ U s) ∧ (U r ⟂ U s))
    (project : (∀ i j : Fin 5, i < 2 → i ≠ j → U i ⟂ U j) →
      ∃ f : E →ₗ[ℝ] E, Disjoint (U 0 ⊔ U 1)ᗮ f.ker ∧
        ((U 2).map f ⟂ (U 3).map f) ∧ ((U 2).map f ⟂ (U 4).map f) ∧
        ((U 3).map f ⟂ (U 4).map f)) : False := by
  classical
  by_cases allOrth : ∀ i j : Fin 5, i < 2 → i ≠ j → U i ⟂ U j
  · obtain ⟨f,inj,o₂₃,o₂₄,o₃₄⟩ := project allOrth
    let K := (U 0 ⊔ U 1)ᗮ
    have within (i : Fin 5) (hi : 2 ≤ i) : U i ≤ K := by
      apply Submodule.IsOrtho.ge
      apply Submodule.isOrtho_sup_left.mpr
      exact ⟨allOrth 0 i (by decide) (by omega),allOrth 1 i (by decide) (by omega)⟩
    have size (i : Fin 5) (hi : 2 ≤ i) : Module.finrank ℝ ((U i).map f) = 2 := by
      have emb := LinearEquiv.ofInjective (f.domRestrict (U i))
        (LinearMap.injective_domRestrict_iff.mpr (inj.mono_left (within i hi)))
      rw [← LinearMap.range_domRestrict (U i) f]
      exact emb.finrank_eq.symm.trans (planes i)
    have anchor := Submodule.finrank_sup_add_finrank_inf_eq (U 0) (U 1)
    rw [(transverse 0 1 (by decide)).eq_bot, finrank_bot, add_zero,planes,planes] at anchor
    have complement := (U 0 ⊔ U 1).finrank_add_finrank_orthogonal
    have dk : Module.finrank ℝ K ≤ 4 := by dsimp [K]; omega
    apply five_label_obstruction _ _ _ (K.map f) o₂₃.le o₂₄.le o₃₄.le
    · exact sup_le (sup_le (Submodule.map_mono (within 2 (by decide)))
        (Submodule.map_mono (within 3 (by decide)))) (Submodule.map_mono (within 4 (by decide)))
    · exact Or.inr ⟨size 2 (by decide),size 3 (by decide),size 4 (by decide),
        (Submodule.finrank_map_le f K).trans dk⟩
  · push Not at allOrth
    obtain ⟨i,j,hi,ij,interact⟩ := allOrth
    obtain ⟨r,s,t,hrs,hrt,st⟩ := anchor_completion i j hi ij
    obtain ⟨ir,jr,is,js,rs⟩ := onePair i j r s hrs interact
    obtain ⟨_,_,it,jt,rt⟩ := onePair i j r t hrt interact
    apply interacting_five (U i) (U j) (U r) (U s) (U t) _ (transverse _ _ ij)
      (transverse _ _ st) ir jr is it js jt rs rt dim
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with h | h | h | h | h <;> subst T <;> apply planes

end Five


/-- The referee's eight-shift test, stated for any finite number of distinct
shifts. Differentiation is only in the scalar argument on an open set. -/
theorem sqrt_shift_independence {n : ℕ} (a b : Fin n → ℝ) (distinct : Function.Injective a)
    (I : Set ℝ) (op : IsOpen I) (inh : I.Nonempty) (pos : ∀ t ∈ I, ∀ i, 0 < t-a i)
    (relation : ∀ t ∈ I, ∑ i, b i * Real.sqrt (t-a i) = 0) : b = 0 := by
  have moment (k : ℕ) : ∀ t ∈ I, ∑ i, b i * (t-a i)^((1/2:ℝ)-(k:ℝ)) = 0 := by
    induction k with
    | zero => simpa [Real.sqrt_eq_rpow] using relation
    | succ k ih =>
      intro t ht
      let p : ℝ := 1/2-(k:ℝ)
      have dp (i : Fin n) : HasDerivAt (fun x : ℝ => b i * (x-a i)^p)
          (b i * (1*p*(t-a i)^(p-1))) t := by
        exact (((hasDerivAt_id t).sub_const (a i)).rpow_const (Or.inl (pos t ht i).ne')).const_mul _
      have loc : (fun x : ℝ => ∑ i, b i*(x-a i)^p) =ᶠ[nhds t] (fun _ => 0) :=
        Filter.mem_of_superset (op.mem_nhds ht) (fun x hx => ih x hx)
      have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => dp i)).deriv
      rw [loc.deriv_eq] at h
      simp only [deriv_const, one_mul] at h
      have fac : p * (∑ i, b i*(t-a i)^(p-1)) = 0 := by
        rw [Finset.mul_sum]
        convert h.symm using 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      have nz : p ≠ 0 := by
        dsimp [p]
        cases k <;> push_cast <;> linarith
      convert (mul_eq_zero.mp fac).resolve_left nz using 1
      push_cast
      simp only [p, sub_add_eq_sub_sub]
  obtain ⟨t,ht⟩ := inh
  let nodes := fun i => (t-a i)⁻¹
  let coeff := fun i => b i * (t-a i)^(1/2:ℝ)
  have ni : Function.Injective nodes := by
    intro i j h
    apply distinct
    have h' : t-a i = t-a j := inv_inj.mp h
    linarith
  have vm : coeff = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ni (by
    intro k
    have h := moment (k:ℕ) t ht
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    simp [coeff, nodes, Real.rpow_sub (pos t ht i), Real.rpow_natCast, div_eq_mul_inv, mul_assoc])
  funext i
  exact (mul_eq_zero.mp (congrFun vm i)).resolve_right (Real.rpow_pos_of_pos (pos t ht i) _).ne'

theorem ninth_value_strict {f g₀ g C h : ℝ} (cpos : 0 < C) (gpos : 0 < g₀)
    (lower : C ≤ f*g₀) (sep : g₀ < g) (identity : h^2 = f*g-C) : h ≠ 0 := by
  have fp : 0 < f := by by_contra! hf; nlinarith [mul_nonpos_of_nonpos_of_nonneg hf gpos.le]
  intro hz
  nlinarith [mul_pos fp (sub_pos.mpr sep)]

theorem seven_rank_dependence {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (d : Module.finrank ℝ V ≤ 7) (v : Fin 8 → V) :
    ∃ b : Fin 8 → ℝ, (∑ i, b i • v i) = 0 ∧ ∃ i, b i ≠ 0 := by
  apply Fintype.not_linearIndependent_iff.mp
  intro h
  have := h.fintype_card_le_finrank
  simp only [Fintype.card_fin] at this
  omega

/-- A continuous real function avoiding zero has a single sign on a connected slot. -/
private theorem sign_on {T : Type*} [TopologicalSpace T] {S : Set T}
    (conn : IsPreconnected S) (inh : S.Nonempty) {h : T → ℝ} (cont : ContinuousOn h S)
    (nz : ∀ x ∈ S, h x ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ x ∈ S, h x = s * |h x| := by
  obtain ⟨x,hx⟩ := inh
  have noCross (p q) (hp : p ∈ S) (hq : q ∈ S) (lo : h p ≤ 0) (hi : 0 ≤ h q) : False := by
    obtain ⟨u,hu,e⟩ := conn.intermediate_value hp hq cont (show (0:ℝ) ∈ Set.Icc (h p) (h q) from ⟨lo,hi⟩)
    exact nz u hu e
  rcases lt_or_gt_of_ne (nz x hx) with neg | pos
  · refine ⟨-1,by norm_num,?_⟩
    intro y hy
    have : h y < 0 := lt_of_not_ge (noCross x y hx hy neg.le)
    simp [abs_of_neg this]
  · refine ⟨1,one_ne_zero,?_⟩
    intro y hy
    have : 0 < h y := lt_of_not_ge (fun lo => noCross y x hy hx lo pos.le)
    simp [abs_of_pos this]

/-- Rank-seven fixed-face passivity on connected sets of projected vectors.
No ellipse or differentiability assumption on either slot. -/
theorem fixed_face_passivity [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E ≤ 7)
    (X Y : Set E) (cx : IsPreconnected X) (cy : IsPreconnected Y)
    (C : ℝ) (Cp : 0 < C)
    (gram : ∀ x ∈ X, ∀ y ∈ Y, ‖x‖^2*‖y‖^2-(inner ℝ x y)^2 = C) :
    (∀ x ∈ X, ∀ x' ∈ X, ‖x‖^2 = ‖x'‖^2) ∨
    (∀ y ∈ Y, ∀ y' ∈ Y, ‖y‖^2 = ‖y'‖^2) := by
  classical
  let f := fun x : E => ‖x‖^2
  have cont : Continuous f := continuous_norm.pow 2
  have vary (S : Set E) (h : ¬∀ x ∈ S, ∀ y ∈ S, f x = f y) :
      ∃ x ∈ S, ∃ y ∈ S, f x < f y := by
    push Not at h
    obtain ⟨x,hx,y,hy,ne⟩ := h
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨x,hx,y,hy,lt⟩
    · exact ⟨y,hy,x,hx,gt⟩
  by_contra bad
  rw [not_or] at bad
  have notX : ¬∀ x ∈ X, ∀ x' ∈ X, f x = f x' := by simpa [f] using bad.1
  have notY : ¬∀ y ∈ Y, ∀ y' ∈ Y, f y = f y' := by simpa [f] using bad.2
  obtain ⟨p,hp,q,hq,pq⟩ := vary X notX
  obtain ⟨u,hu,w,hw,uw⟩ := vary Y notY
  have gu : 0 < f u := by
    by_contra! le
    have eq : f u = 0 := le_antisymm le (sq_nonneg _)
    have h := gram p hp u hu
    change f p*f u-(inner ℝ p u)^2 = C at h
    rw [eq] at h
    nlinarith [sq_nonneg (inner ℝ p u)]
  let g := fun i : Fin 8 => f u + (f w-f u)*((i.val:ℝ)+1)/9
  have gt (i : Fin 8) : f u < g i := by
    dsimp [g]; nlinarith [mul_pos (sub_pos.mpr uw) (show 0 < (i.val:ℝ)+1 by positivity)]
  have gy (i : Fin 8) : g i ∈ f '' Y := by
    apply cy.intermediate_value hu hw cont.continuousOn
    constructor
    · exact (gt i).le
    · have hi : (i.val:ℝ) ≤ 7 := by exact_mod_cast (show i.val ≤ 7 by omega)
      dsimp [g]; nlinarith [mul_nonneg (sub_nonneg.mpr uw.le) (sub_nonneg.mpr hi)]
  choose y hy fy using gy
  have gp (i) := lt_trans gu (gt i)
  let a := fun i => C / g i
  have ai : Function.Injective a := by
    intro i j h
    have he := (div_eq_div_iff (gp i).ne' (gp j).ne').mp h
    have gg : g i = g j := by
      apply sub_eq_zero.mp
      have e : C*(g i-g j) = 0 := by linarith
      exact (mul_eq_zero.mp e).resolve_left Cp.ne'
    apply Fin.ext
    have cast : (i.val:ℝ) = j.val := by
      dsimp [g] at gg
      have e : (f w-f u)*((i.val:ℝ)-(j.val:ℝ)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr uw.ne'))
    exact_mod_cast cast
  have lower (x) (hx : x ∈ X) : C ≤ f x*f u := by
    have h := gram x hx u hu
    change f x*f u-(inner ℝ x u)^2 = C at h
    nlinarith [sq_nonneg (inner ℝ x u)]
  have ident (i) (x) (hx : x ∈ X) : (inner ℝ x (y i))^2 = f x*g i-C := by
    have h := gram x hx _ (hy i)
    change f x*f (y i)-(inner ℝ x (y i))^2 = C at h
    rw [fy i] at h
    linarith
  have nz (i) (x) (hx : x ∈ X) := ninth_value_strict Cp gu (lower x hx) (gt i) (ident i x hx)
  have above (i) (x) (hx : x ∈ X) : 0 < f x-a i := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (gp i)).mpr
    nlinarith [ident i x hx, sq_pos_of_ne_zero (nz i x hx)]
  choose sign hs signEq using fun i => sign_on cx ⟨p,hp⟩
    (show ContinuousOn (fun x => inner ℝ x (y i)) X from (continuous_id.inner continuous_const).continuousOn)
    (nz i)
  obtain ⟨b,dep,j,bj⟩ := seven_rank_dependence dim y
  let coeff := fun i => b i * (sign i * Real.sqrt (g i))
  have vanish : coeff = 0 := by
    apply sqrt_shift_independence a coeff ai (Set.Ioo (f p) (f q)) isOpen_Ioo (Set.nonempty_Ioo.mpr pq)
    · intro t ht i
      obtain ⟨x,hx,rfl⟩ := cx.intermediate_value hp hq cont.continuousOn ⟨ht.1.le,ht.2.le⟩
      exact above i x hx
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := cx.intermediate_value hp hq cont.continuousOn ⟨ht.1.le,ht.2.le⟩
      have h := congrArg (fun z => inner ℝ x z) dep
      simp only [inner_sum, real_inner_smul_right, inner_zero_right] at h
      convert h using 1
      apply Finset.sum_congr rfl
      intro i _
      have eq : (inner ℝ x (y i))^2 = g i*(f x-a i) := by
        rw [ident i x hx]
        dsimp [a]; field_simp [(gp i).ne']
      have root := congrArg Real.sqrt eq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (gp i).le] at root
      change b i*(sign i*Real.sqrt (g i))*_ = _
      calc
        _ = b i*(sign i*(Real.sqrt (g i)*Real.sqrt (f x-a i))) := by ring
        _ = _ := by rw [← root, ← signEq i x hx]
  have last := congrFun vanish j
  exact (mul_ne_zero bj (mul_ne_zero (hs j) (Real.sqrt_pos.mpr (gp j)).ne')) last


/-- Scalar Gram identity with the opposite edge as the first column. -/
theorem projectedGram_det (l a b f g h : ℝ) :
    Matrix.det !![l^2, l*a, l*b; l*a, a^2+f, a*b+h; l*b, a*b+h, b^2+g] =
      l^2*(f*g-h^2) := by
  simp [Matrix.det_fin_three]; ring

/-- A continuous dot product whose square is constant is itself constant
on a connected slot. The possible zero is handled separately. -/
theorem constant_of_square {T : Type*} [TopologicalSpace T] (S : Set T)
    (conn : IsPreconnected S) (h : T → ℝ) (cont : ContinuousOn h S) (k : ℝ)
    (sq : ∀ x ∈ S, (h x)^2 = k) : ∀ x ∈ S, ∀ y ∈ S, h x = h y := by
  intro x hx y hy
  by_cases z : k = 0
  · have a := sq x hx
    have b := sq y hy
    rw [z] at a b
    exact (eq_zero_of_pow_eq_zero a).trans (eq_zero_of_pow_eq_zero b).symm
  · have nz (p) (hp : p ∈ S) : h p ≠ 0 := by
      intro hpz
      apply z
      simpa [hpz] using (sq p hp).symm
    obtain ⟨sg,_,sign⟩ := sign_on conn ⟨x,hx⟩ cont nz
    have same := congrArg Real.sqrt ((sq x hx).trans (sq y hy).symm)
    simp only [Real.sqrt_sq_eq_abs] at same
    exact (sign x hx).trans ((congrArg (sg * ·) same).trans (sign y hy).symm)

theorem face_complement_dim [FiniteDimensional ℝ E] (d : Module.finrank ℝ E = 8)
    (v : E) (hv : v ≠ 0) : Module.finrank ℝ ((ℝ ∙ v)ᗮ : Submodule ℝ E) = 7 := by
  have h := (ℝ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv,d] at h
  omega

abbrev Quad := MvPolynomial (Fin 8) ℝ
def closure₂ (S : Set (Point 8)) : Set (Point 8) :=
  {x | ∀ p : Quad, p.totalDegree ≤ 2 → (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}

def Slice₂ (f : Point 8 → ℝ) :=
  ∃ p : Quad, p.totalDegree ≤ 2 ∧ ∀ x, MvPolynomial.eval x p = f x

private theorem extend_zero {S : Set (Point 8)} {f : Point 8 → ℝ} (h : Slice₂ f)
    (zero : ∀ y ∈ S, f y = 0) : ∀ x ∈ closure₂ S, f x = 0 := by
  obtain ⟨p, hp, ev⟩ := h
  intro x hx
  rw [← ev]
  exact hx p hp (fun y hy => (ev y).trans (zero y hy))

abbrev FourFunc := Point 8 → Point 8 → Point 8 → Point 8 → ℝ
def Separate₂ (f : FourFunc) :=
  (∀ y z w, Slice₂ (fun x => f x y z w)) ∧
  (∀ x z w, Slice₂ (fun y => f x y z w)) ∧
  (∀ x y w, Slice₂ (fun z => f x y z w)) ∧
  (∀ x y z, Slice₂ (fun w => f x y z w))

/-- All edges use the same label sets S and selected subsets A. Labels may
recur across edges. The target v is quantified outside the edge loop. -/
theorem shared_witness_transfer {ι : Type*} (S A : ι → Set (Point 8))
    (sub : ∀ i, A i ⊆ closure₂ (S i)) (edge : ι → ι → ι → ι → Prop)
    (g : FourFunc) (v : ℝ) (quad : Separate₂ (fun x y z w => g x y z w - v))
    (box : ∀ i j k l, edge i j k l → ∀ x ∈ S i, ∀ y ∈ S j, ∀ z ∈ S k, ∀ w ∈ S l,
      g x y z w = v) :
    ∀ i j k l, edge i j k l → ∀ x ∈ A i, ∀ y ∈ A j, ∀ z ∈ A k, ∀ w ∈ A l,
      g x y z w = v := by
  intro i j k l he x hx y hy z hz w hw
  apply sub_eq_zero.mp
  apply extend_zero (quad.2.2.2 x y z) _ w (sub l hw)
  intro d hd
  apply extend_zero (quad.2.2.1 x y d) _ z (sub k hz)
  intro c hc
  apply extend_zero (quad.2.1 x c d) _ y (sub j hy)
  intro b hb
  exact extend_zero (quad.1 b c d) (fun a ha => sub_eq_zero.mpr (box i j k l he a ha b hb c hc d hd)) x (sub i hx)

open Matrix MvPolynomial

private def expansion (a b d : Point 8) : ℝ :=
  (dotProduct a a * dotProduct b b - (dotProduct a b)^2) * dotProduct d d
  + (2 * dotProduct a b) * dotProduct a d * dotProduct b d
  - dotProduct a a * (dotProduct b d)^2 - dotProduct b b * (dotProduct a d)^2

def tetraGram (p q r x : Point 8) := gramValue p ![q,r,x]

private theorem expandGram (p q r x : Point 8) :
    tetraGram p q r x = expansion (q-p) (r-p) (x-p) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => dotProduct (![q,r,x] i - p) (![q,r,x] j - p)
  change M.det = _
  apply (Matrix.det_fin_three M).trans
  simp [M, expansion, dotProduct_comm]; ring

private theorem swapBase (p q r x : Point 8) : tetraGram p q r x = tetraGram q p r x := by
  simp only [expandGram, expansion, dotProduct_sub, dotProduct_comm]
  ring

private theorem swapLast (p q r x : Point 8) : tetraGram p q r x = tetraGram p q x r := by
  simp only [expandGram, expansion, dotProduct_comm]
  ring

private theorem swapMiddle (p q r x : Point 8) : tetraGram p q r x = tetraGram p r q x := by
  simp only [expandGram, expansion, dotProduct_comm]
  ring

private def coord (p : Point 8) (i : Fin 8) : Quad := X i - C (p i)
private def lin (a p : Point 8) : Quad := ∑ i, C (a i) * coord p i
private def sqDist (p : Point 8) : Quad := ∑ i, (coord p i)^2

private theorem degCoord (p : Point 8) (i : Fin 8) : (coord p i).totalDegree ≤ 1 := by
  exact (totalDegree_sub _ _).trans (by simp)
private theorem degLin (a p : Point 8) : (lin a p).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simpa using degCoord p i)
private theorem degSq (p : Point 8) : (sqDist p).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_pow _ 2).trans (by have := degCoord p i; omega)

private theorem lastQuad (p q r : Point 8) (v : ℝ) :
    Slice₂ (fun x => tetraGram p q r x - v) := by
  let a := q-p
  let b := r-p
  let u := lin a p
  let w := lin b p
  refine ⟨C (dotProduct a a * dotProduct b b - (dotProduct a b)^2) * sqDist p +
    C (2*dotProduct a b) * (u*w) - C (dotProduct a a) * w^2 -
    C (dotProduct b b) * u^2 - C v, ?_, ?_⟩
  · have hu := degLin a p
    have hw := degLin b p
    change u.totalDegree ≤ 1 at hu
    change w.totalDegree ≤ 1 at hw
    have hc (k : ℝ) (f : Quad) (h : f.totalDegree ≤ 2) :
        (C k*f).totalDegree ≤ 2 := (totalDegree_mul _ _).trans (by simpa using h)
    have square (f : Quad) (h : f.totalDegree ≤ 1) : (f^2).totalDegree ≤ 2 :=
      (totalDegree_pow _ _).trans (by omega)
    have sub₂ (f g : Quad) (hf : f.totalDegree ≤ 2) (hg : g.totalDegree ≤ 2) :
        (f-g).totalDegree ≤ 2 := (totalDegree_sub _ _).trans (max_le hf hg)
    apply sub₂ _ _ _ (by simp)
    apply sub₂ _ _ _ (hc _ _ (square _ hu))
    apply sub₂ _ _ _ (hc _ _ (square _ hw))
    exact (totalDegree_add _ _).trans (max_le (hc _ _ (degSq p))
      (hc _ _ ((totalDegree_mul _ _).trans (by omega))))
  · intro x
    simp [expandGram, expansion, sqDist, lin, coord, u, w, a, b, dotProduct, pow_two,
      Pi.sub_apply, mul_assoc]

theorem gram_separate (v : ℝ) : Separate₂ (fun p q r x => tetraGram p q r x - v) := by
  refine ⟨?_, ?_, ?_, fun p q r => lastQuad p q r v⟩
  · intro q r x
    convert lastQuad q r x v using 1
    ext p
    dsimp only
    rw [swapBase p q r x, swapMiddle q p r x, swapLast q r p x]
  · intro p r x
    convert lastQuad p r x v using 1
    ext q
    dsimp only
    rw [swapMiddle p q r x, swapLast p r q x]
  · intro p q x
    convert lastQuad p q x v using 1
    ext r
    dsimp only
    rw [swapLast p q r x]

theorem shared_gram_transfer {ι : Type*} (S A : ι → Set (Point 8))
    (sub : ∀ i, A i ⊆ closure₂ (S i)) (edge : ι → ι → ι → ι → Prop) (v : ℝ)
    (box : ∀ i j k l, edge i j k l → ∀ x ∈ S i, ∀ y ∈ S j, ∀ z ∈ S k, ∀ w ∈ S l,
      tetraGram x y z w = v) :
    ∀ i j k l, edge i j k l → ∀ x ∈ A i, ∀ y ∈ A j, ∀ z ∈ A k, ∀ w ∈ A l,
      tetraGram x y z w = v :=
  shared_witness_transfer S A sub edge tetraGram v (gram_separate v) box

/-- A pattern at the excess density threshold cannot survive resampling on
a bounded family of ellipse boundaries. Allow one extra sample for k=0. -/
theorem resampling_rounding (b k L : ℕ) (large : 171*k^4 < L)
    (bound : (b : ℝ)*L^4 ≤ ((k:ℝ)*L)^4/256 + (2/3:ℝ)*k*((k:ℝ)*L)^3) :
    256*b ≤ k^4 := by
  by_contra! h
  have gap : k^4+1 ≤ 256*b := h
  have gapR : (k:ℝ)^4+1 ≤ 256*(b:ℝ) := by exact_mod_cast gap
  have sizeR : 171*(k:ℝ)^4 < L := by exact_mod_cast large
  have pos : 0 < (L:ℝ) := lt_of_le_of_lt (by positivity) sizeR
  have scaled : ((b:ℝ)*L) * (L:ℝ)^3 ≤
      (((k:ℝ)^4*L)/256 + (2/3:ℝ)*k^4) * (L:ℝ)^3 := by
    convert bound using 1 <;> ring
  have cancel := (le_of_mul_le_mul_right scaled (pow_pos pos 3))
  nlinarith [mul_le_mul_of_nonneg_right gapR pos.le, pow_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) 4]

/-- Actual unordered finite-set bound, with explicit input contracts.
Extraction and ellipse resampling include the remaining geometric and
combinatorial work. This is only the upper half of SharpCoefficient. -/
def UpperEight : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset (Point 8), N ≤ P.card →
    ∀ v : ℝ, 0 < v → (simplexCount 3 P v : ℝ) ≤ (1/256 + ε)*(P.card:ℝ)^4

theorem upper_from_patterns {Pattern : Type*} (labels edges : Pattern → ℕ)
    (occurs : Pattern → ℝ → Prop)
    (extract : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset (Point 8), N ≤ P.card →
      ∀ v : ℝ, 0 < v → (1/256 + ε)*(P.card:ℝ)^4 < simplexCount 3 P v →
      ∃ F, occurs F v ∧ (labels F)^4 < 256*edges F)
    (sample : ∀ F v, occurs F v → ∀ L : ℕ, 0 < L →
      ∃ (ell : Fin (labels F) → Ellipse) (P : Finset (Point 8)),
        (∀ x ∈ P, ∃ i, (ell i).contains x) ∧ P.card = labels F * L ∧
        edges F * L^4 ≤ simplexCount 3 P v)
    (ellipses : EllipseCoverBound) : UpperEight := by
  intro ε he
  obtain ⟨N,hN⟩ := extract ε he
  refine ⟨N, ?_⟩
  intro P hp v hv
  by_contra! excess
  obtain ⟨F,hF,hb⟩ := hN P hp v hv excess
  let L := 171*(labels F)^4+1
  obtain ⟨ell,Q,cover,card,count⟩ := sample F v hF L (Nat.zero_lt_succ _)
  have e := ellipses _ ell Q cover v hv
  rw [card, Nat.cast_mul] at e
  have c : (edges F : ℝ)*L^4 ≤ simplexCount 3 Q v := by exact_mod_cast count
  exact (Nat.not_lt_of_ge (resampling_rounding _ _ L (Nat.lt_succ_self _) (c.trans e))) hb

/-- A simple 4-uniform pattern. Edge IDs distinguish unordered label sets. -/
structure Pattern where
  m : ℕ
  b : ℕ
  vertex : Fin b → Fin 4 ↪ Fin m
  occupied : ∀ i, ∃ e j, vertex e j = i
  unique : ∀ e f, Set.range (vertex e) = Set.range (vertex f) → e = f

def Pattern.box (F : Pattern) (S : Fin F.m → Set (Point 8)) (v : ℝ) : Prop :=
  ∀ e x y z w, x ∈ S (F.vertex e 0) → y ∈ S (F.vertex e 1) →
    z ∈ S (F.vertex e 2) → w ∈ S (F.vertex e 3) → tetraGram x y z w = v

theorem Pattern.extendBox (F : Pattern) {S A : Fin F.m → Set (Point 8)} {v : ℝ}
    (h : F.box S v) (sub : ∀ i, A i ⊆ closure₂ (S i)) : F.box A v := by
  let R := fun i j k l => ∃ e, F.vertex e 0 = i ∧ F.vertex e 1 = j ∧
    F.vertex e 2 = k ∧ F.vertex e 3 = l
  have orig : ∀ i j k l, R i j k l → ∀ x ∈ S i, ∀ y ∈ S j, ∀ z ∈ S k, ∀ w ∈ S l,
      tetraGram x y z w = v := by
    rintro i j k l ⟨e,rfl,rfl,rfl,rfl⟩ x hx y hy z hz w hw
    exact h e x y z w hx hy hz hw
  intro e x y z w hx hy hz hw
  exact shared_gram_transfer S A sub R v orig _ _ _ _ ⟨e,rfl,rfl,rfl,rfl⟩ x hx y hy z hz w hw

private theorem choosePoints {ι : Type*} [Fintype ι] (S : ι → Set (Point 8))
    (inf : ∀ i, (S i).Infinite) : ∃ f : ι ↪ Point 8, ∀ i, f i ∈ S i := by
  classical
  have step (I : Finset ι) : ∃ f : ι → Point 8, Set.InjOn f I ∧ ∀ i ∈ I, f i ∈ S i := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert a I ha ih =>
      obtain ⟨f,inj,mem⟩ := ih
      obtain ⟨x,hx,new⟩ := (inf a).exists_notMem_finset (I.image f)
      let g := Function.update f a x
      have old (i) (hi : i ∈ I) : g i = f i :=
        Function.update_of_ne (show i ≠ a by rintro rfl; exact ha hi) ..
      refine ⟨g, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.injOn_insert ha]
        constructor
        · intro i hi j hj eq
          exact inj hi hj (by simpa only [old i hi, old j hj] using eq)
        · rintro ⟨i,hi,eq⟩
          apply new
          refine Finset.mem_image.mpr ⟨i,hi,?_⟩
          rw [old i hi] at eq
          simpa [g] using eq
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simpa [g] using hx
        · rw [old i hi]; exact mem i hi
  obtain ⟨f,inj,mem⟩ := step Finset.univ
  exact ⟨⟨f, by simpa using inj⟩, fun i => mem i (Finset.mem_univ i)⟩

/-- Resampling infinite slots, even overlapping ones, and counting every
unordered transversal once via its set of label IDs. -/
theorem Pattern.resample (F : Pattern) (A : Fin F.m → Set (Point 8)) (v : ℝ)
    (inf : ∀ i, (A i).Infinite) (box : F.box A v)
    (ell : Fin F.m → Ellipse) (cover : ∀ i x, x ∈ A i → (ell i).contains x) (L : ℕ) :
    ∃ P : Finset (Point 8), (∀ x ∈ P, ∃ i, (ell i).contains x) ∧ P.card = F.m*L ∧
      F.b*L^4 ≤ simplexCount 3 P v := by
  classical
  obtain ⟨pts,mem⟩ := choosePoints (fun a : Fin F.m × Fin L => A a.1) (fun a => inf a.1)
  let P := Finset.univ.image pts
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i,cover i _ (mem (i,j))⟩
  · simp [P,Finset.card_image_of_injective _ pts.injective]
  let site (e : Fin F.b) (t : Fin 4 → Fin L) (i : Fin 4) := pts (F.vertex e i,t i)
  let sites (e : Fin F.b) (t : Fin 4 → Fin L) := Finset.univ.image (site e t)
  have vertexSet (e t) : sites e t ∈ simplexSets 3 P v := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powersetCard.mpr
      constructor
      · intro x hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image_of_mem pts (Finset.mem_univ _)
      · have inj : Function.Injective (site e t) := fun i j h =>
          (F.vertex e).injective (congrArg Prod.fst (pts.injective h))
        simp [sites, Finset.card_image_of_injective _ inj]
    · refine ⟨site e t 0, ![site e t 1,site e t 2,site e t 3], ?_, ?_⟩
      · ext x
        simp [sites, Fin.exists_fin_succ, eq_comm]
      · exact box e _ _ _ _ (mem (F.vertex e 0,t 0)) (mem (F.vertex e 1,t 1)) (mem (F.vertex e 2,t 2)) (mem (F.vertex e 3,t 3))
  let pack (z : Fin F.b × (Fin 4 → Fin L)) : ↥(simplexSets 3 P v) :=
    ⟨sites z.1 z.2,vertexSet _ _⟩
  have inj : Function.Injective pack := by
    rintro ⟨e,t⟩ ⟨f,u⟩ h
    have eq : sites e t = sites f u := congrArg Subtype.val h
    have matchPt {e f : Fin F.b} {t u : Fin 4 → Fin L}
        (eq : sites e t = sites f u) (i : Fin 4) :
        ∃ j, (F.vertex e i,t i) = (F.vertex f j,u j) := by
      have hi : site e t i ∈ sites f u := eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
      exact ⟨j,pts.injective hj.symm⟩
    have incl {e f : Fin F.b} {t u : Fin 4 → Fin L} (h : sites e t = sites f u) :
        Set.range (F.vertex e) ⊆ Set.range (F.vertex f) := by
      rintro _ ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := matchPt h i
      exact ⟨j,congrArg Prod.fst hj.symm⟩
    obtain rfl := F.unique e f (Set.Subset.antisymm (incl eq) (incl eq.symm))
    congr 1
    funext i
    obtain ⟨j,hj⟩ := matchPt eq i
    obtain rfl := (F.vertex e).injective (congrArg Prod.fst hj)
    exact congrArg Prod.snd hj
  simpa [simplexCount] using Fintype.card_le_of_injective pack inj

/-- A concrete 4375-fold blow-up with one target and disjoint vertex classes. -/
def Pattern.Occurs (F : Pattern) (v : ℝ) : Prop :=
  ∃ S : Fin F.m → Finset (Point 8), (∀ i, (S i).card = 4375) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ F.box (fun i => ↑(S i)) v

def DenseBoxExtraction : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset (Point 8), N ≤ P.card →
    ∀ v : ℝ, 0 < v → (1/256 + ε)*(P.card:ℝ)^4 < simplexCount 3 P v →
    ∃ (F : Pattern) (S : Fin F.m → Finset (Point 8)), (∀ i, S i ⊆ P) ∧
      (∀ i, (S i).card = 4375) ∧ (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      F.box (fun i => ↑(S i)) v ∧ F.m^4 < 256*F.b

def QuadraticComponentInput : Prop :=
  ∀ S : Finset (Point 8), S.card = 4375 → ∃ A : Set (Point 8),
    A.Infinite ∧ IsPreconnected A ∧ A ⊆ closure₂ ↑S

def ConnectedEllipseInput : Prop :=
  ∀ U : Fin 4 → Set (Point 8), (∀ i, (U i).Infinite ∧ IsPreconnected (U i)) →
    ∀ v : ℝ, 0 < v →
    (∀ x y z w, x ∈ U 0 → y ∈ U 1 → z ∈ U 2 → w ∈ U 3 → tetraGram x y z w = v) →
    ∀ i, ∃ ell : Ellipse, ∀ x ∈ U i, ell.contains x

/-- The unrestricted upper bound, with its four remaining mathematical
inputs stated on actual point sets, quadratic closures and ellipses. -/
theorem unrestricted_upper_conditional (extract : DenseBoxExtraction)
    (component : QuadraticComponentInput) (rigidity : ConnectedEllipseInput)
    (ellipses : EllipseCoverBound) : UpperEight := by
  apply upper_from_patterns Pattern.m Pattern.b (fun F v => 0 < v ∧ F.Occurs v) _ _ ellipses
  · intro ε he
    obtain ⟨N,hN⟩ := extract ε he
    refine ⟨N, ?_⟩
    intro P hp v hv ex
    obtain ⟨F,S,_,size,disj,box,dense⟩ := hN P hp v hv ex
    exact ⟨F,⟨hv,S,size,disj,box⟩,dense⟩
  · rintro F v ⟨hv,S,size,_,box⟩ L _
    choose A inf conn sub using fun i => component (S i) (size i)
    have extended := F.extendBox box sub
    have each (i : Fin F.m) : ∃ ell : Ellipse, ∀ x ∈ A i, ell.contains x := by
      obtain ⟨e,j,rfl⟩ := F.occupied i
      exact rigidity (fun a => A (F.vertex e a)) (fun a => ⟨inf _,conn _⟩)
        v hv (extended e) j
    choose ell cover using each
    exact ⟨ell,F.resample A v inf extended ell cover L⟩


end
end ThreePeaks.Proof
