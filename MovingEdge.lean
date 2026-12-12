module

public import ThirdPeakProof

@[expose] public section

namespace ThreePeaks.Proof
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three-edge Gram determinant, with the base at w. -/
def edgeGram (w z x y : E) : ℝ :=
  let d := z-w
  let a := x-w
  let b := y-w
  ‖d‖^2 * (‖a‖^2 * ‖b‖^2 - (inner ℝ a b)^2)
  + 2*(inner ℝ a b)*(inner ℝ a d)*(inner ℝ b d)
  - ‖a‖^2*(inner ℝ b d)^2 - ‖b‖^2*(inner ℝ a d)^2

def unitEdge (d : E) := ‖d‖⁻¹ • d

theorem unit_edge_norm {d : E} (hn : d ≠ 0) : ‖unitEdge d‖ = 1 := by
  simp [unitEdge, norm_smul, hn]

def cut (e a b : E) := inner ℝ a b - inner ℝ a e * inner ℝ b e

def foot (e a : E) : E := a - inner ℝ a e • e

theorem foot_inner {e : E} (he : ‖e‖ = 1) (a b : E) :
    inner ℝ (foot e a) (foot e b) = cut e a b := by
  simp only [foot, cut, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  rw [real_inner_comm e b]
  ring

theorem edge_decomp (w z x y : E) (hn : z-w ≠ 0) :
    let e := unitEdge (z-w)
    edgeGram w z x y = ‖z-w‖^2 * (cut e (x-w) (x-w)*cut e (y-w) (y-w) -
      (cut e (x-w) (y-w))^2) := by
  dsimp only
  simp only [edgeGram, cut, unitEdge, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hn]
  ring

/-- A passive slot has constant projected norm and constant projected
pairing against each individual opposite point. -/
def passiveAt (X Y : Set E) (w e : E) :=
  ∀ x ∈ X, ∀ x' ∈ X,
    cut e (x-w) (x-w) = cut e (x'-w) (x'-w) ∧
    ∀ y ∈ Y, cut e (x-w) (y-w) = cut e (x'-w) (y-w)

private theorem cut_comm (e a b : E) : cut e a b = cut e b a := by
  unfold cut
  rw [real_inner_comm a b, mul_comm]

private theorem passive_of_norm (X Y : Set E) (w e : E) (cx : IsPreconnected X)
    (C : ℝ) (gram : ∀ x ∈ X, ∀ y ∈ Y,
      cut e (x-w) (x-w)*cut e (y-w) (y-w)-(cut e (x-w) (y-w))^2=C)
    (norms : ∀ x ∈ X, ∀ t ∈ X, cut e (x-w) (x-w) = cut e (t-w) (t-w)) :
    passiveAt X Y w e := by
  intro x hx t ht
  refine ⟨norms x hx t ht, ?_⟩
  intro y hy
  apply constant_of_square X cx (fun p => cut e (p-w) (y-w)) (by unfold cut; fun_prop)
    (cut e (x-w) (x-w)*cut e (y-w) (y-w)-C) _ x hx t ht
  intro p hp
  have h := gram p hp y hy
  rw [norms p hp x hx] at h
  linarith

theorem edge_passive [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 8)
    (X Y : Set E) (cx : IsPreconnected X) (cy : IsPreconnected Y)
    (w z : E) (hn : z-w ≠ 0) (v : ℝ) (hv : 0<v)
    (vol : ∀ x ∈ X, ∀ y ∈ Y, edgeGram w z x y = v) :
    passiveAt X Y w (unitEdge (z-w)) ∨ passiveAt Y X w (unitEdge (z-w)) := by
  let e := unitEdge (z-w)
  have he : ‖e‖ = 1 := unit_edge_norm hn
  let K := (ℝ ∙ e)ᗮ
  let P (x : E) : K := ⟨foot e (x-w), by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    simp [foot, inner_sub_left, real_inner_smul_left, he]⟩
  have cont : Continuous P := by unfold P; apply Continuous.subtype_mk; unfold foot; fun_prop
  let C := v/‖z-w‖^2
  have pos : 0 < ‖z-w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have gram (x) (hx : x ∈ X) (y) (hy : y ∈ Y) :
      cut e (x-w) (x-w)*cut e (y-w) (y-w)-(cut e (x-w) (y-w))^2=C := by
    apply (eq_div_iff pos.ne').2
    rw [mul_comm, ← edge_decomp w z x y hn, vol x hx y hy]
  have eq (x y : E) : inner ℝ (P x) (P y) = cut e (x-w) (y-w) := foot_inner he _ _
  have sq (x : E) : ‖P x‖^2 = cut e (x-w) (x-w) := by
    rw [← real_inner_self_eq_norm_sq]; exact eq x x
  have rank : Module.finrank ℝ K ≤ 7 := (face_complement_dim dim e (by
    intro h; simp [h] at he)).le
  rcases fixed_face_passivity rank (P '' X) (P '' Y) (cx.image P cont.continuousOn)
      (cy.image P cont.continuousOn) C (div_pos hv pos) (by
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        rw [sq, sq, eq]; exact gram x hx y hy) with h | h
  · left; apply passive_of_norm X Y w e cx C gram
    intro x hx t ht
    simpa only [sq] using h _ ⟨x,hx,rfl⟩ _ ⟨t,ht,rfl⟩
  · right; apply passive_of_norm Y X w e cy C
    · intro y hy x hx
      rw [mul_comm, cut_comm e (y-w) (x-w)]; exact gram x hx y hy
    · intro x hx t ht
      simpa only [sq] using h _ ⟨x,hx,rfl⟩ _ ⟨t,ht,rfl⟩

/-- Equal quadratics on infinitely many real inputs have equal leading and
linear coefficients. Evaluating at 0, 1 and -1 avoids coefficient conventions. -/
private theorem parabola_unique (T : Set ℝ) (ht : T.Infinite) (A B D A' B' D' : ℝ)
    (agree : ∀ t ∈ T, A*t^2+B*t+D=A'*t^2+B'*t+D') : A=A' ∧ B=B' ∧ D=D' := by
  let p (a b d : ℝ) : Polynomial ℝ := Polynomial.C a * Polynomial.X^2 +
    Polynomial.C b * Polynomial.X + Polynomial.C d
  have eq := (p A B D).eq_of_infinite_eval_eq (p A' B' D') (ht.mono (by
    intro t h
    simpa [p] using agree t h))
  have ev (t : ℝ) := congrArg (Polynomial.eval t) eq
  have h₀ := ev 0
  have h₁ := ev 1
  have h₂ := ev (-1)
  simp [p] at h₀ h₁ h₂
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Interaction of the direction spans is witnessed by two actual chords. -/
def Interacts (X Y : Set E) :=
  ∃ x ∈ X, ∃ t ∈ X, ∃ y ∈ Y, ∃ u ∈ Y, inner ℝ (x-t) (y-u) ≠ 0

theorem interaction_swap {X Y : Set E} (h : Interacts X Y) : Interacts Y X := by
  obtain ⟨x,hx,t,ht,y,hy,u,hu,ne⟩ := h
  exact ⟨y,hy,u,hu,x,hx,t,ht,by rwa [real_inner_comm]⟩

private theorem probe_exists (X Y : Set E) (w : E) (cx : IsPreconnected X)
    (inter : Interacts X Y) :
    ∃ y ∈ Y, ((fun x => inner ℝ (x-w) (y-w)) '' X).Infinite := by
  obtain ⟨x,hx,t,ht,y,hy,u,hu,h⟩ := inter
  have pick : ∃ b ∈ Y, inner ℝ (x-w) (b-w) ≠ inner ℝ (t-w) (b-w) := by
    by_contra! no
    have e := no y hy
    have f := no u hu
    simp only [inner_sub_left,inner_sub_right] at e f h
    exact h (by linarith)
  obtain ⟨b,hb,diff⟩ := pick
  refine ⟨b,hb,(cx.image _ (by fun_prop)).infinite_of_nontrivial ?_⟩
  exact ⟨_,⟨x,hx,rfl⟩,_,⟨t,ht,rfl⟩,diff⟩

private theorem passive_parabola (X Y : Set E) (w e x₀ y : E)
    (hx : x₀ ∈ X) (hy : y ∈ Y) (pass : passiveAt X Y w e)
    (inf : ((fun x => inner ℝ (x-w) (y-w)) '' X).Infinite) :
    let b := inner ℝ (y-w) e
    let s := cut e (x₀-w) (y-w)
    let k := cut e (x₀-w) (x₀-w)
    b ≠ 0 ∧ ∀ x ∈ X, let t := inner ℝ (x-w) (y-w)
      ‖x-w‖^2 = (1/b^2)*t^2 + (-2*s/b^2)*t + (s^2/b^2 + k) := by
  dsimp only
  have prod (x) (hm : x ∈ X) := (pass x hm x₀ hx).2 y hy
  have nz : inner ℝ (y-w) e ≠ 0 := by
    intro zero
    apply inf
    apply (Set.finite_singleton (cut e (x₀-w) (y-w))).subset
    rintro _ ⟨x,hm,rfl⟩
    simpa [cut, zero] using prod x hm
  refine ⟨nz,?_⟩
  intro x hm
  have q := (pass x hm x₀ hx).1
  have l := prod x hm
  change inner ℝ (x-w) (y-w) - _ = cut e (x₀-w) (y-w) at l
  change inner ℝ (x-w) (x-w) - _ = cut e (x₀-w) (x₀-w) at q
  rw [real_inner_self_eq_norm_sq] at q
  rw [show inner ℝ (x-w) (y-w) = inner ℝ (x-w) e * inner ℝ (y-w) e +
      cut e (x₀-w) (y-w) by linarith,
    show ‖x-w‖^2 = inner ℝ (x-w) e ^2 + cut e (x₀-w) (x₀-w) by linarith]
  field_simp [nz]
  ring

theorem gram_swap_xy (w z x y : E) : edgeGram w z x y = edgeGram w z y x := by
  dsimp only [edgeGram]
  rw [real_inner_comm (x-w) (y-w)]
  ring

theorem gram_swap_edge (w z x y : E) : edgeGram w z x y = edgeGram z w x y := by
  unfold edgeGram
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_comm]
  ring

theorem edge_ne {w z x y : E} {v : ℝ} (hv : 0 < v) (h : edgeGram w z x y = v) :
    z-w ≠ 0 := by
  intro he
  simp [edgeGram,he] at h
  linarith

private def SameChordSquares (X : Set E) (e f : E) := ∀ a ∈ X, ∀ b ∈ X,
  (inner ℝ (a-b) e)^2 = (inner ℝ (a-b) f)^2

private theorem chord_probe {X Y : Set E} {w e : E} (p : passiveAt X Y w e)
    {a b y : E} (ha : a ∈ X) (hb : b ∈ X) (hy : y ∈ Y) :
    inner ℝ (a-b) e * inner ℝ (y-w) e = inner ℝ (a-b) (y-w) := by
  have h := (p a ha b hb).2 y hy
  simp only [cut,inner_sub_left] at h ⊢
  linarith

theorem chord_rank {X Y : Set E} {w e : E} (p : passiveAt X Y w e)
    {a b y u : E} (ha : a ∈ X) (hb : b ∈ X) (hy : y ∈ Y) (hu : u ∈ Y) :
    inner ℝ (a-b) e * inner ℝ (y-u) e = inner ℝ (a-b) (y-u) := by
  have h := chord_probe p ha hb hy
  have g := chord_probe p ha hb hu
  simp only [inner_sub_left,inner_sub_right] at h g ⊢
  linarith

private theorem transfer_square {a b c d : ℝ} (prod : a*b=c*d)
    (same : b^2=d^2) (hn : d ≠ 0) : a^2=c^2 := by
  have h := congrArg (fun t : ℝ => t^2) prod
  change (a*b)^2=(c*d)^2 at h
  rw [mul_pow,mul_pow,same] at h
  exact mul_right_cancel₀ (pow_ne_zero _ hn) h

private theorem length_on_branch [FiniteDimensional ℝ E] (X Y : Set E) (w z z' : E)
    (v : ℝ) (hv : 0<v) (cx : IsPreconnected X) (inter : Interacts X Y)
    (vol : ∀ x ∈ X, ∀ y ∈ Y, edgeGram w z x y = v)
    (vol' : ∀ x ∈ X, ∀ y ∈ Y, edgeGram w z' x y = v)
    (pass : passiveAt X Y w (unitEdge (z-w)))
    (pass' : passiveAt X Y w (unitEdge (z'-w))) :
    ‖z-w‖^2 = ‖z'-w‖^2 ∧ SameChordSquares X (unitEdge (z-w)) (unitEdge (z'-w)) ∧
      SameChordSquares Y (unitEdge (z-w)) (unitEdge (z'-w)) := by
  have interacting := inter
  obtain ⟨y,hy,inf⟩ := probe_exists X Y w cx inter
  obtain ⟨x,hx,_⟩ := inter
  let e := unitEdge (z-w)
  let f := unitEdge (z'-w)
  let B (u : E) := inner ℝ (y-w) u
  let S (u : E) := cut u (x-w) (y-w)
  let K (u : E) := cut u (x-w) (x-w)
  have ⟨ne,pe⟩ := passive_parabola X Y w e x y hx hy pass inf
  have ⟨nf,pf⟩ := passive_parabola X Y w f x y hx hy pass' inf
  have ⟨aa,bb,dd⟩ := parabola_unique _ inf (1/(B e)^2) (-2*S e/(B e)^2)
      ((S e)^2/(B e)^2+K e) (1/(B f)^2) (-2*S f/(B f)^2) ((S f)^2/(B f)^2+K f)
      (by rintro _ ⟨t,ht,rfl⟩; exact (pe t ht).symm.trans (pf t ht))
  have sameB : (B e)^2=(B f)^2 := by simpa using aa
  rw [sameB] at bb dd
  have den : (B f)^2 ≠ 0 := pow_ne_zero _ nf
  have sameS : S e = S f := by
    have hh := (div_left_inj' den).mp bb
    linarith
  rw [sameS] at dd
  have sameK : K e = K f := by linarith
  have calcGram (u : E) : cut u (y-w) (y-w) = ‖y-w‖^2-(B u)^2 := by
    simp [cut,B,pow_two]
  have h := vol x hx y hy
  have h' := vol' x hx y hy
  rw [edge_decomp _ _ _ _ (edge_ne hv h)] at h
  rw [edge_decomp _ _ _ _ (edge_ne hv h')] at h'
  change ‖z-w‖^2*(K e*cut e (y-w) (y-w)-(S e)^2)=v at h
  change ‖z'-w‖^2*(K f*cut f (y-w) (y-w)-(S f)^2)=v at h'
  rw [calcGram, sameK, sameB, sameS] at h
  rw [calcGram] at h'
  refine ⟨mul_right_cancel₀ (right_ne_zero_of_mul (h'.trans_ne hv.ne')) (h.trans h'.symm),?_⟩
  have ch : SameChordSquares X e f := by
    intro a ha b hb
    exact transfer_square ((chord_probe pass ha hb hy).trans (chord_probe pass' ha hb hy).symm)
      sameB nf
  refine ⟨ch,?_⟩
  obtain ⟨a,ha,b,hb,t,ht,u,hu,neab⟩ := interacting
  have nonzero := left_ne_zero_of_mul ((chord_rank pass' ha hb ht hu).trans_ne neab)
  intro m hm n hn
  apply transfer_square _ (ch a ha b hb) nonzero
  simpa only [mul_comm] using (chord_rank pass ha hb hm hn).trans (chord_rank pass' ha hb hm hn).symm


/-- A continuous real quantity constant separately on two covering classes
is constant on a connected set. Neither class needs to be connected. -/
private theorem two_values {T : Type*} [TopologicalSpace T] (Z : Set T) (cz : IsPreconnected Z)
    (f : T → ℝ) (cf : ContinuousOn f Z) (P Q : T → Prop)
    (cover : ∀ z ∈ Z, P z ∨ Q z)
    (p : ∀ z ∈ Z, ∀ t ∈ Z, P z → P t → f z=f t)
    (q : ∀ z ∈ Z, ∀ t ∈ Z, Q z → Q t → f z=f t) :
    ∀ z ∈ Z, ∀ t ∈ Z, f z=f t := by
  classical
  let S := {z ∈ Z | P z}
  let R := {z ∈ Z | Q z}
  have small (U : Set T) (h : ∀ z ∈ U, ∀ t ∈ U, f z=f t) : (f '' U).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨z,hz,rfl⟩ _ ⟨t,ht,rfl⟩
    exact h z hz t ht
  have fs := small S (fun z hz t ht => p z hz.1 t ht.1 hz.2 ht.2)
  have fr := small R (fun z hz t ht => q z hz.1 t ht.1 hz.2 ht.2)
  have fin : (f '' Z).Finite := (fs.union fr).subset (by
    rintro _ ⟨z,hz,rfl⟩
    rcases cover z hz with h | h
    · exact Or.inl ⟨z,⟨hz,h⟩,rfl⟩
    · exact Or.inr ⟨z,⟨hz,h⟩,rfl⟩)
  intro z hz t ht
  exact ((cz.image f cf).isDiscrete_iff_subsingleton.mp fin.isDiscrete)
    ⟨z,hz,rfl⟩ ⟨t,ht,rfl⟩

private theorem length_slice [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=8)
    (X Y Z : Set E) (w : E) (cx : IsPreconnected X) (cy : IsPreconnected Y)
    (cz : IsPreconnected Z) (inter : Interacts X Y) (v : ℝ) (hv : 0<v)
    (vol : ∀ z ∈ Z, ∀ x ∈ X, ∀ y ∈ Y, edgeGram w z x y=v) :
    ∀ z ∈ Z, ∀ t ∈ Z, ‖z-w‖^2 = ‖t-w‖^2 := by
  apply two_values Z cz _ (by fun_prop) (fun z => passiveAt X Y w (unitEdge (z-w)))
    (fun z => passiveAt Y X w (unitEdge (z-w)))
  · intro z hz
    obtain ⟨x,hx,_,_,y,hy,_⟩ := inter
    exact edge_passive dim X Y cx cy w z (edge_ne hv (vol z hz x hx y hy)) v hv (vol z hz)
  · intro z hz t ht p q
    exact (length_on_branch X Y w z t v hv cx inter (vol z hz) (vol t ht) p q).1
  · intro z hz t ht p q
    exact (length_on_branch Y X w z t v hv cy (interaction_swap inter)
      (fun y hy x hx => (gram_swap_xy ..).trans (vol z hz x hx y hy))
      (fun y hy x hx => (gram_swap_xy ..).trans (vol t ht x hx y hy)) p q).1

/-- From one positive Gram value on the complete product, an interacting pair
forces all distances between the two opposite slots to be equal. -/
theorem interacting_opposite_distance [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=8)
    (X Y Z W : Set E) (cx : IsPreconnected X) (cy : IsPreconnected Y)
    (cz : IsPreconnected Z) (cw : IsPreconnected W) (inter : Interacts X Y)
    (v : ℝ) (hv : 0<v)
    (vol : ∀ w ∈ W, ∀ z ∈ Z, ∀ x ∈ X, ∀ y ∈ Y, edgeGram w z x y=v) :
    ∀ z ∈ Z, ∀ w ∈ W, ∀ t ∈ Z, ∀ u ∈ W, ‖z-w‖^2=‖t-u‖^2 := by
  intro z hz w hw t ht u hu
  trans ‖t-w‖^2
  · exact length_slice dim X Y Z w cx cy cz inter v hv (vol w hw) z hz t ht
  · rw [norm_sub_rev t w, norm_sub_rev t u]
    apply length_slice dim X Y W t cx cy cw inter v hv _ w hw u hu
    intro q hq x hx y hy
    rw [gram_swap_edge]; exact vol q hq t ht x hx y hy

private theorem raw_square (a d : E) (hn : d ≠ 0) :
    (inner ℝ a d)^2 = (inner ℝ a (unitEdge d))^2 * ‖d‖^2 := by
  simp only [unitEdge,real_inner_smul_right]
  field_simp [norm_ne_zero_iff.mpr hn]

private theorem projection_slice [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=8)
    (X Y Z : Set E) (w : E) (cx : IsPreconnected X) (cy : IsPreconnected Y)
    (cz : IsPreconnected Z) (inter : Interacts X Y) (v : ℝ) (hv : 0<v)
    (vol : ∀ z ∈ Z, ∀ x ∈ X, ∀ y ∈ Y, edgeGram w z x y=v)
    (a b : E) (ha : a ∈ X) (hb : b ∈ X) :
    ∀ z ∈ Z, ∀ t ∈ Z, inner ℝ (a-b) (z-w) = inner ℝ (a-b) (t-w) := by
  have hn (z) (hz : z ∈ Z) : z-w ≠ 0 := by
    obtain ⟨x,hx,_,_,y,hy,_⟩ := inter
    exact edge_ne hv (vol z hz x hx y hy)
  have sq := two_values Z cz (fun z => (inner ℝ (a-b) (z-w))^2) (by fun_prop)
    (fun z => passiveAt X Y w (unitEdge (z-w))) (fun z => passiveAt Y X w (unitEdge (z-w)))
    (fun z hz => edge_passive dim X Y cx cy w z (hn z hz) v hv (vol z hz))
    (by
      intro z hz t ht p q
      obtain ⟨le,ch,_⟩ := length_on_branch X Y w z t v hv cx inter (vol z hz) (vol t ht) p q
      rw [raw_square _ _ (hn z hz), raw_square _ (t-w) (hn t ht), le, ch a ha b hb])
    (by
      intro z hz t ht p q
      obtain ⟨le,_,ch⟩ := length_on_branch Y X w z t v hv cy (interaction_swap inter)
        (fun y hy x hx => (gram_swap_xy ..).trans (vol z hz x hx y hy))
        (fun y hy x hx => (gram_swap_xy ..).trans (vol t ht x hx y hy)) p q
      rw [raw_square _ _ (hn z hz), raw_square _ (t-w) (hn t ht), le, ch a ha b hb])
  intro z hz t ht
  exact constant_of_square Z cz _ (by fun_prop) _ (fun u hu => sq u hu z hz) z hz t ht

/-- Each chord of the first interacting slot has one projection against
the entire opposite moving edge. Swapping the slots gives the second one. -/
theorem interacting_fixed_projection [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=8)
    (X Y Z W : Set E) (cx : IsPreconnected X) (cy : IsPreconnected Y)
    (cz : IsPreconnected Z) (cw : IsPreconnected W) (inter : Interacts X Y)
    (v : ℝ) (hv : 0<v)
    (vol : ∀ w ∈ W, ∀ z ∈ Z, ∀ x ∈ X, ∀ y ∈ Y, edgeGram w z x y=v)
    (a b : E) (ha : a ∈ X) (hb : b ∈ X) :
    ∀ z ∈ Z, ∀ w ∈ W, ∀ t ∈ Z, ∀ u ∈ W, inner ℝ (a-b) (z-w)=inner ℝ (a-b) (t-u) := by
  intro z hz w hw t ht u hu
  have h := projection_slice dim X Y Z w cx cy cz inter v hv (vol w hw) a b ha hb z hz t ht
  have g := projection_slice dim X Y W t cx cy cw inter v hv (fun q hq x hx y hy =>
    (gram_swap_edge ..).trans (vol q hq t ht x hx y hy)) a b ha hb w hw u hu
  simp only [inner_sub_right] at h g ⊢
  linarith

/-- Direct chord form of the one-pair rule. Direction spans are orthogonal
exactly when every pair of generating chords is orthogonal. -/
theorem one_interacting_pair [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=8)
    (X Y Z W : Set E) (cx : IsPreconnected X) (cy : IsPreconnected Y)
    (cz : IsPreconnected Z) (cw : IsPreconnected W) (nz : Z.Nonempty) (nw : W.Nonempty)
    (hit : Interacts X Y) (v : ℝ) (hv : 0<v)
    (vol : ∀ w ∈ W, ∀ z ∈ Z, ∀ x ∈ X, ∀ y ∈ Y, edgeGram w z x y=v) :
    ¬Interacts X Z ∧ ¬Interacts X W ∧ ¬Interacts Y Z ∧ ¬Interacts Y W ∧ ¬Interacts Z W := by
  obtain ⟨z₀,hz₀⟩ := nz
  obtain ⟨w₀,hw₀⟩ := nw
  have orth (A : Set E) (proj : ∀ a ∈ A, ∀ b ∈ A, ∀ z ∈ Z, ∀ w ∈ W,
      ∀ t ∈ Z, ∀ u ∈ W, inner ℝ (a-b) (z-w)=inner ℝ (a-b) (t-u)) :
      ¬Interacts A Z ∧ ¬Interacts A W := by
    constructor
    · rintro ⟨a,ha,b,hb,z,hz,t,ht,ne⟩
      have h := proj a ha b hb z hz w₀ hw₀ t ht w₀ hw₀
      simp only [inner_sub_right] at h ne
      exact ne (by linarith)
    · rintro ⟨a,ha,b,hb,w,hw,u,hu,ne⟩
      have h := proj a ha b hb z₀ hz₀ w hw z₀ hz₀ u hu
      simp only [inner_sub_right] at h ne
      exact ne (by linarith)
  have xx := orth X (fun a ha b hb =>
    interacting_fixed_projection dim X Y Z W cx cy cz cw hit v hv vol a b ha hb)
  have yy := orth Y (fun a ha b hb =>
    interacting_fixed_projection dim Y X Z W cy cx cz cw (interaction_swap hit) v hv
      (fun w hw z hz y hy x hx => (gram_swap_xy ..).trans (vol w hw z hz x hx y hy)) a b ha hb)
  refine ⟨xx.1,xx.2,yy.1,yy.2,?_⟩
  rintro ⟨z,hz,t,ht,w,hw,u,hu,ne⟩
  have dis := interacting_opposite_distance dim X Y Z W cx cy cz cw hit v hv vol
  have h := dis z hz w hw z hz u hu
  have g := dis t ht w hw t ht u hu
  simp only [norm_sub_sq_real, inner_sub_right, inner_sub_left] at h g ne
  exact ne (by linarith)

/-- The intrinsic determinant agrees with the coordinate determinant used
to count unordered tetrahedra in the volume formulation. -/
theorem edgeGram_coordinates (w z x y : Point 8) :
    edgeGram (WithLp.toLp 2 w) (WithLp.toLp 2 z) (WithLp.toLp 2 x) (WithLp.toLp 2 y) =
      tetraGram w z x y := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    dotProduct (![z,x,y] i - w) (![z,x,y] j - w)
  change _ = M.det
  rw [Matrix.det_fin_three]
  simp only [edgeGram, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    WithLp.ofLp_sub, star_trivial, M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, dotProduct_comm]
  ring

theorem passive_line {X Y : Set E} {w z : E} (hx : X.Nonempty) (hn : z-w ≠ 0)
    (h : passiveAt X Y w (unitEdge (z-w))) :
    ∃ k, ∀ x ∈ X, lineValue w (z-w) x=k := by
  obtain ⟨t,ht⟩ := hx
  refine ⟨lineValue w (z-w) t,?_⟩
  intro x hx
  have id (p : E) : lineValue w (z-w) p = ‖z-w‖^2 *
      cut (unitEdge (z-w)) (p-w) (p-w) := by
    simp only [lineValue,cut,unitEdge,real_inner_self_eq_norm_sq,real_inner_smul_right]
    field_simp [norm_ne_zero_iff.mpr hn]
  rw [id,id,(h x hx t ht).1]

theorem edgewise_line_passivity [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=8)
    (X Y : Set E) (cx : IsPreconnected X) (cy : IsPreconnected Y)
    (nx : X.Nonempty) (ny : Y.Nonempty) (w z : E) (v : ℝ) (hv : 0<v)
    (vol : ∀ x ∈ X, ∀ y ∈ Y, edgeGram w z x y=v) :
    (∃ k, ∀ x ∈ X, lineValue w (z-w) x=k) ∨ (∃ k, ∀ y ∈ Y, lineValue w (z-w) y=k) := by
  obtain ⟨x,hx⟩ := nx
  obtain ⟨y,hy⟩ := ny
  have hn := edge_ne hv (vol x hx y hy)
  exact (edge_passive dim X Y cx cy w z hn v hv vol).imp (passive_line ⟨x,hx⟩ hn)
    (passive_line ⟨y,hy⟩ hn)

private theorem axis_fixed (X Z W : Slot E) (a : E)
    (plus : X.center+a ∈ X.points) (minus : X.center-a ∈ X.points)
    (hz : ¬Interacts X.points Z.points) (hw : ¬Interacts X.points W.points) :
    ∃ b : ℝ, ∀ z ∈ Z.points, ∀ w ∈ W.points, inner ℝ a (z-w)=b := by
  have fixed (T : Slot E) (ht : ¬Interacts X.points T.points) (t : E) (hm : t ∈ T.points) :
      inner ℝ a t = inner ℝ a (T.center+T.u) := by
    have zero : inner ℝ (X.center+a-(X.center-a)) (t-(T.center+T.u)) = 0 :=
      by_contra fun h => ht ⟨_,plus,_,minus,_,hm,_,T.ends.1,h⟩
    simp only [inner_sub_left, inner_add_left,inner_sub_right] at zero
    linarith
  refine ⟨inner ℝ a (Z.center+Z.u)-inner ℝ a (W.center+W.u),?_⟩
  intro z zm w wm
  rw [inner_sub_right, fixed Z hz z zm, fixed W hw w wm]

/-- Kernel-checked permutation invariance for exchanging the two middle vertices. -/
theorem gram_swap_middle (w z x y : E) : edgeGram w z x y = edgeGram w x z y := by
  unfold edgeGram
  simp only [real_inner_comm]
  ring

theorem gram_reverse (a b c d : E) : edgeGram d c b a = edgeGram a b c d := by
  calc
    _ = edgeGram d c a b := gram_swap_xy ..
    _ = edgeGram d a c b := gram_swap_middle ..
    _ = edgeGram a d c b := gram_swap_edge ..
    _ = edgeGram a d b c := gram_swap_xy ..
    _ = edgeGram a b d c := gram_swap_middle ..
    _ = _ := gram_swap_xy ..

theorem reordered (p : Fin 4 → E) (i j k l : Fin 4) (h : [i,j,k,l].Nodup) :
    edgeGram (p i) (p j) (p k) (p l) = edgeGram (p 0) (p 1) (p 2) (p 3) := by
  change _ = edgeGram (p ⟨0,by decide⟩) (p ⟨1,by decide⟩) (p ⟨2,by decide⟩) (p ⟨3,by decide⟩)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | exact False.elim ((by decide : ¬ _) h) | (simp only [gram_swap_edge, gram_swap_middle, gram_swap_xy]; exact gram_reverse ..)

/-- Four connected principal-axis slots in dimension eight, at one positive
volume in their original order, contain at least two round slots. -/
theorem two_circles_of_constant_volume [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=8)
    (X : Fin 4 → Slot E) (conn : ∀ i, IsPreconnected (X i).points)
    (v : ℝ) (hv : 0<v) (vol : ∀ p : Fin 4 → E, (∀ i, p i ∈ (X i).points) →
      edgeGram (p 0) (p 1) (p 2) (p 3)=v) :
    ∃ i j : Fin 4, i ≠ j ∧ (X i).Round ∧ (X j).Round := by
  classical
  have box (i j k l : Fin 4) (h : [i,j,k,l].Nodup)
      (w) (hw : w ∈ (X i).points) (z) (hz : z ∈ (X j).points)
      (x) (hx : x ∈ (X k).points) (y) (hy : y ∈ (X l).points) : edgeGram w z x y=v := by
    have nd := h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_false_eq_true,
      and_true, not_or, or_false] at h
    let p (t : Fin 4) := if t=i then w else if t=j then z else if t=k then x else y
    have cover : ∀ t : Fin 4, t=i ∨ t=j ∨ t=k ∨ t=l := by omega
    have pi : p i=w := by simp [p]
    have pj : p j=z := by simp [p,Ne.symm h.1.1]
    have pk : p k=x := by simp [p,Ne.symm h.1.2.1,Ne.symm h.2.1.1]
    have pl : p l=y := by simp [p,Ne.symm h.1.2.2,Ne.symm h.2.1.2,Ne.symm h.2.2]
    have mem (t : Fin 4) : p t ∈ (X t).points := by
      rcases cover t with rfl|rfl|rfl|rfl
      · rwa [pi]
      · rwa [pj]
      · rwa [pk]
      · rwa [pl]
    simpa only [pi,pj,pk,pl] using (reordered p i j k l nd).trans (vol p mem)
  by_cases anyPair : ∃ i j : Fin 4, i≠j ∧ Interacts (X i).points (X j).points
  · obtain ⟨i,j,ij,hit⟩ := anyPair
    have rest : ∃ k l : Fin 4, [k,l,i,j].Nodup := by
      exact (by decide : ∀ i j : Fin 4, i≠j → ∃ k l, [k,l,i,j].Nodup) i j ij
    obtain ⟨k,l,nd⟩ := rest
    have dis := interacting_opposite_distance dim _ _ _ _ (conn i) (conn j) (conn l)
      (conn k) hit v hv (box k l i j nd)
    apply two_circle_template X (Or.inl ?_)
    refine ⟨l,k,fun e => (List.nodup_cons.mp nd).1 (by simp [e]),‖((X l).center+(X l).u)-((X k).center+(X k).u)‖^2,?_⟩
    exact fun z hz w hw => dis z hz w hw _ (X l).ends.1 _ (X k).ends.1
  · have force (i j k l : Fin 4) (nd : [k,l,i,j].Nodup) (hi : ¬(X i).Round)
        (hj : ¬(X j).Round) : (X l).Round ∧ (X k).Round := by
      have dif : k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ i ≠ j := by
        simpa [and_assoc] using nd
      have orth (a b : Fin 4) (ab : a≠b) := fun h => anyPair ⟨a,b,ab,h⟩
      obtain ⟨a,ha⟩ := axis_fixed (X i) (X l) (X k) _ (X i).ends.1 (X i).ends.2.1
        (orth _ _ dif.2.2.2.1.symm) (orth _ _ dif.2.1.symm)
      obtain ⟨b,hb⟩ := axis_fixed (X i) (X l) (X k) _ (X i).ends.2.2.1 (X i).ends.2.2.2
        (orth _ _ dif.2.2.2.1.symm) (orth _ _ dif.2.1.symm)
      obtain ⟨c,hc⟩ := axis_fixed (X j) (X l) (X k) _ (X j).ends.1 (X j).ends.2.1
        (orth _ _ dif.2.2.2.2.1.symm) (orth _ _ dif.2.2.1.symm)
      obtain ⟨d,hd⟩ := axis_fixed (X j) (X l) (X k) _ (X j).ends.2.2.1 (X j).ends.2.2.2
        (orth _ _ dif.2.2.2.2.1.symm) (orth _ _ dif.2.2.1.symm)
      apply round_pair_of_switching_passivity (X i) (X j) (X l) (X k) hi hj (conn l) (conn k)
        a b c d (fun z hz w hw => ⟨ha z hz w hw,hb z hz w hw,hc z hz w hw,hd z hz w hw⟩)
      intro z hz w hw
      exact edgewise_line_passivity dim _ _ (conn i) (conn j) ⟨_,(X i).ends.1⟩ ⟨_,(X j).ends.1⟩
        w z v hv (box k l i j nd w hw z hz)
    by_contra no
    have exclude (i j : Fin 4) (ij : i≠j) (h : (X i).Round) : ¬(X j).Round :=
      fun hj => no ⟨i,j,ij,h,hj⟩
    by_cases h₀ : (X 0).Round
    · exact no ⟨3,0,by decide,force 1 2 0 3 (by decide) (exclude 0 1 (by decide) h₀)
        (exclude 0 2 (by decide) h₀)⟩
    · by_cases h₁ : (X 1).Round
      · exact no ⟨3,1,by decide,force 0 2 1 3 (by decide) h₀ (exclude 1 2 (by decide) h₁)⟩
      · exact no ⟨3,2,by decide,force 0 1 2 3 (by decide) h₀ h₁⟩
/-- Coordinate-facing version using the packet's original tetraGram. -/
theorem two_circles_of_tetraGram (X : Fin 4 → Slot (EuclideanSpace ℝ (Fin 8)))
    (conn : ∀ i, IsPreconnected (X i).points) (v : ℝ) (hv : 0<v)
    (vol : ∀ p : Fin 4 → Point 8, (∀ i, WithLp.toLp 2 (p i) ∈ (X i).points) →
      tetraGram (p 0) (p 1) (p 2) (p 3)=v) :
    ∃ i j : Fin 4, i ≠ j ∧ (X i).Round ∧ (X j).Round := by
  apply two_circles_of_constant_volume (by simp) X conn v hv
  intro p hp
  exact (edgeGram_coordinates _ _ _ _).trans (vol (fun i => WithLp.ofLp (p i)) hp)

end
end ThreePeaks.Proof
