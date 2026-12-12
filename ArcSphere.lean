module

public import ThreePeaks

@[expose] public section

/-! Pulling a sphere section back along a linear map which is injective
on the span of the chords. No assumption about arc parametrizations. -/
namespace ThreePeaks.Proof.Arc
open scoped RealInnerProductSpace
open Module
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def dirs (X : Set E) : Submodule ℝ E :=
  Submodule.span ℝ {d | ∃ x ∈ X, ∃ y ∈ X, d = x-y}

theorem chord {X : Set E} {x y : E} (hx : x ∈ X) (hy : y ∈ X) : x-y ∈ dirs X :=
  Submodule.subset_span ⟨x,hx,y,hy,rfl⟩

def Section (X : Set E) : Prop :=
  ∃ (L : E →ₗ[ℝ] E) (a : E) (c : ℝ), (∀ d ∈ dirs X, L d = 0 → d = 0) ∧
    ∀ x ∈ X, ‖L (x-a)‖^2 = c

variable [FiniteDimensional ℝ E]

theorem Section.lower {X : Set E} (s : Section X) (inf : X.Infinite) :
    2 ≤ finrank ℝ (dirs X) := by
  obtain ⟨L,a,c,inj,sq⟩ := s
  obtain ⟨x,hx,y,hy,ne⟩ := inf.nontrivial
  have hxy := chord hx hy
  have dn : x-y ≠ 0 := sub_ne_zero.mpr ne
  have ln : L (x-y) ≠ 0 := fun h => dn (inj _ hxy h)
  by_contra! small
  have eq : Submodule.span ℝ {x-y} = dirs X :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxy))
      (by rw [finrank_span_singleton dn]; omega)
  apply inf
  apply ((Set.finite_singleton y).insert x).subset
  intro z hz
  have zm := chord hz hy
  rw [← eq, Submodule.mem_span_singleton] at zm
  obtain ⟨t,ht⟩ := zm
  have calcSq (p : E) (hp : p ∈ X) (r : ℝ) (hr : r • (x-y) = p-y) :
      r^2*‖L (x-y)‖^2 + 2*r*inner ℝ (L (x-y)) (L (y-a)) = 0 := by
    have h := sq p hp
    rw [show p-a = r • (x-y)+(y-a) by rw [hr]; abel, map_add, map_smul,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, sq y hy] at h
    linarith
  have d : t*(t-1)*‖L (x-y)‖^2 = 0 := by
    linear_combination calcSq z hz t ht - t * calcSq x hx 1 (one_smul ℝ _)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp d).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr ln))) with h|h
  · rw [h,zero_smul] at ht
    exact Or.inr (sub_eq_zero.mp ht.symm)
  · rw [sub_eq_zero.mp h,one_smul] at ht
    exact Or.inl (sub_left_inj.mp ht.symm)

abbrev V := EuclideanSpace ℝ (Fin 8)

def Covered (X : Set V) : Prop :=
  ∃ e : Ellipse, ∀ x ∈ X, e.contains (WithLp.ofLp x)

/-- Every nontrivial plane section of a sphere, pulled back along the
restriction of the linear map, has an independent affine parametrization. -/
theorem Section.covered {X : Set V} (s : Section X) (inf : X.Infinite)
    (dim : finrank ℝ (dirs X) = 2) : Covered X := by
  obtain ⟨L,a,c,inj,sq⟩ := s
  let f := L.domRestrict (dirs X)
  have fi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    exact Subtype.ext (inj _ x.property hx)
  let K := LinearMap.range f
  let iso : dirs X ≃ₗ[ℝ] K := LinearEquiv.ofInjective f fi
  have kd : finrank ℝ K = 2 := iso.finrank_eq.symm.trans dim
  let b : OrthonormalBasis (Fin 2) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr kd)
  obtain ⟨o,ho⟩ := inf.nonempty
  let p : K := K.orthogonalProjectionOnto (L (o-a))
  let δ := L (o-a) - (p : V)
  have perp : δ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal _
  let C := o - (iso.symm p : V)
  have mem : C-o ∈ dirs X := by
    simp only [C,sub_right_comm o,sub_self,zero_sub]
    exact Submodule.neg_mem _ (iso.symm p).property
  have diff (x) (hx : x ∈ X) : x-C ∈ dirs X := by
    simpa using (dirs X).sub_mem (chord hx ho) mem
  have cp : L (C-a) = δ := by
    have key : L (iso.symm p : V) = (p : V) :=
      congrArg (fun z : K => (z : V)) (iso.apply_symm_apply p)
    rw [show C-a = (o-a)-(iso.symm p : V) by unfold C; abel,map_sub,key]
  have norm (x) (hx : x ∈ X) : ‖L (x-C)‖^2 = c - ‖δ‖^2 := by
    have xm : L (x-C) ∈ K := ⟨⟨_,diff x hx⟩,rfl⟩
    have zero : inner ℝ (L (x-C)) δ = 0 := perp _ xm
    have eq := sq x hx
    rw [show x-a = (x-C)+(C-a) by abel,map_add,cp,norm_add_sq_real,zero] at eq
    linarith
  obtain ⟨q,hq,nq⟩ := inf.nontrivial.exists_ne C
  let r := ‖L (q-C)‖
  have rn : r ≠ 0 := norm_ne_zero_iff.mpr (fun h => sub_ne_zero.mpr nq (inj _ (diff q hq) h))
  let u : V := (iso.symm (r • b 0) : V)
  let w : V := (iso.symm (r • b 1) : V)
  have indep (s t : ℝ) (h : s • u + t • w = 0) : s = 0 ∧ t = 0 := by
    have h' : s • iso.symm (r • b 0) + t • iso.symm (r • b 1) = 0 :=
      Subtype.ext h
    have he := congrArg iso h'
    simp only [map_add,map_smul,LinearEquiv.apply_symm_apply,map_zero,smul_smul] at he
    have ind := b.orthonormal
    have val (i : Fin 2) := congrArg (inner ℝ (b i)) he
    have h₀ := val 0
    have h₁ := val 1
    simp only [inner_add_right,real_inner_smul_right,orthonormal_iff_ite.mp ind,inner_zero_right] at h₀ h₁
    simp [rn] at h₀ h₁
    exact ⟨h₀,h₁⟩
  refine ⟨⟨WithLp.ofLp C,WithLp.ofLp u,WithLp.ofLp w,fun s t h =>
    indep s t (by ext i; exact h i)⟩,?_⟩
  intro x hx
  let y : K := iso ⟨_,diff x hx⟩
  have yy : ‖y‖^2 = r^2 := (norm x hx).trans (norm q hq).symm
  let α := inner ℝ (b 0) y
  let β := inner ℝ (b 1) y
  have sum : α^2 + β^2 = r^2 := by
    simpa only [Fin.sum_univ_two] using (b.sum_sq_inner_right y).trans yy
  have rep : (α/r) • (r • b 0) + (β/r) • (r • b 1) = y := by
    rw [smul_smul,smul_smul,div_mul_cancel₀ _ rn,div_mul_cancel₀ _ rn]
    simpa only [Fin.sum_univ_two] using b.sum_repr' y
  have rep' := congrArg iso.symm rep
  simp only [map_add,map_smul,y,LinearEquiv.symm_apply_apply] at rep'
  have vec : (α/r) • u + (β/r) • w = x-C := by
    unfold u w
    rw [map_smul,map_smul]
    exact congrArg (fun d : dirs X => (d : V)) rep'
  refine ⟨α/r,β/r,by rw [div_pow,div_pow,← add_div,sum,div_self (pow_ne_zero 2 rn)],?_⟩
  intro i
  have vi : α/r * u i + β/r * w i = x i-C i := congrArg (fun d : V => d i) vec
  change x i = C i + α/r * u i + β/r * w i
  linarith
end
end ThreePeaks.Proof.Arc
