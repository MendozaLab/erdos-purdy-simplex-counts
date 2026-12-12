module

public import CoverCount
public import EllipseCircles

@[expose] public section

/-! The unordered normalization and the symmetries of full boxes. -/
namespace ThreePeaks.Proof.Cover
noncomputable section
open scoped Classical
open Finset

variable {k : ℕ} {E : Fin k → Ellipse} {v : ℝ} {a b c d : Fin k}

lemma Full.swap₁ (h : Full E v a b c d) : Full E v b a c d := by
  intro x hx y hy z hz w hw
  rw [← edgeGram_coordinates, gram_swap_edge, edgeGram_coordinates]
  exact h y hy x hx z hz w hw

lemma Full.swap₂ (h : Full E v a b c d) : Full E v a c b d := by
  intro x hx y hy z hz w hw
  rw [← edgeGram_coordinates, gram_swap_middle, edgeGram_coordinates]
  exact h x hx z hz y hy w hw

lemma Full.swap₃ (h : Full E v a b c d) : Full E v a b d c := by
  intro x hx y hy z hz w hw
  rw [← edgeGram_coordinates, gram_swap_xy, edgeGram_coordinates]
  exact h x hx y hy w hw z hz

lemma Full.roll (h : Full E v a b c d) : Full E v b c d a :=
  h.swap₁.swap₂.swap₃

lemma Full.ne (h : Full E v a b c d) (hv : 0<v) : a ≠ b := by
  rintro rfl
  let p (i : Fin k) : Pt := (E i).center + (E i).u
  have mem (i : Fin k) : (E i).contains (p i) :=
    ⟨1,0,by norm_num,fun j => by simp [p]⟩
  have hh := h _ (mem a) _ (mem a) _ (mem c) _ (mem d)
  rw [← edgeGram_coordinates] at hh
  simp [edgeGram] at hh
  exact hv.ne hh

lemma Full.nodup (h : Full E v a b c d) (hv : 0<v) : [a,b,c,d].Nodup := by
  have h1 := h.ne hv
  have h2 := h.swap₂.ne hv
  have h3 := h.swap₃.swap₂.ne hv
  have h4 := h.roll.ne hv
  have h5 := h.roll.swap₂.ne hv
  have h6 := h.roll.roll.ne hv
  simp [h1,h2,h3,h4,h5,h6]

lemma Full.round (h : Full E v a b c d) (hv : 0<v) :
    ∃ x ∈ [a,b,c,d], ∃ y ∈ [a,b,c,d], x≠y ∧ EllipseRound (E x) ∧ EllipseRound (E y) := by
  let f : Fin 4 → Fin k := ![a,b,c,d]
  have inj : Function.Injective f := by
    have dist := h.nodup hv
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,
      or_false,not_or,and_true] at dist
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  have mem : ∀ i, f i ∈ [a,b,c,d] := by intro i; fin_cases i <;> simp [f]
  obtain ⟨i,j,ij,ri,rj⟩ := two_circles_on_ellipses (E ∘ f) v hv
    (fun p hp => h _ (hp 0) _ (hp 1) _ (hp 2) _ (hp 3))
  exact ⟨f i,mem i,f j,mem j,inj.ne ij,ri,rj⟩

lemma Full.change {m : ℕ} {D : Fin m → Ellipse} {x y z t : Fin m}
    (h : Full E v a b c d) (hx : D x = E a) (hy : D y = E b) (hz : D z = E c)
    (ht : D t = E d) : Full D v x y z t := by
  unfold Full at *
  rw [hx,hy,hz,ht]
  exact h

private def tuple (x : Fin 4 → Pt) := (x 0,x 1,x 2,x 3)

private lemma tuple_inj : Function.Injective tuple := by
  intro x y h
  simp only [tuple,Prod.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- All 24 orderings of each contributing unordered four-set are distinct
and have the same Gram determinant. -/
theorem unordered (P : Finset Pt) (v : ℝ) :
    24*(simplexCount 3 P v : ℝ) ≤ count₄ P (fun x y z w => tetraGram x y z w=v) := by
  let S := simplexSets 3 P v
  have exists₄ (s : ↥S) : ∃ f : Fin 4 → Pt, Function.Injective f ∧ univ.image f = s.val ∧
      (∀ i, f i ∈ P) ∧ tetraGram (f 0) (f 1) (f 2) (f 3)=v := by
    obtain ⟨hs,p,q,hq,hv⟩ := mem_filter.mp s.2
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
    let f : Fin 4 → Pt := ![p,q 0,q 1,q 2]
    have eq : univ.image f = s.val := by
      rw [hq]
      ext x
      simp [f,Fin.exists_fin_succ, eq_comm]
    have hin : Set.InjOn f ↑(univ : Finset (Fin 4)) :=
      card_image_iff.mp (by rw [eq,card];simp)
    have hQ : ![q 0,q 1,q 2] = q := by funext i;fin_cases i <;> rfl
    refine ⟨f,fun _ _ h => hin (mem_univ _) (mem_univ _) h,eq,
      fun i => sub (eq ▸ mem_image_of_mem f (mem_univ i)), ?_⟩
    change gramValue p ![q 0,q 1,q 2]=v
    rwa [hQ]
  choose f inj image mem value using exists₄
  let good := (P ×ˢ P ×ˢ P ×ˢ P).filter fun x =>
    tetraGram x.1 x.2.1 x.2.2.1 x.2.2.2 = v
  let pack (t : ↥S × Equiv.Perm (Fin 4)) : ↥good :=
    ⟨tuple (f t.1 ∘ t.2), by
      refine mem_filter.mpr ⟨?_,?_⟩
      · exact mem_product.mpr ⟨mem _ _,mem_product.mpr ⟨mem _ _,
          mem_product.mpr ⟨mem _ _,mem _ _⟩⟩⟩
      · have r := reordered (fun i => WithLp.toLp 2 (f t.1 i))
          (t.2 0) (t.2 1) (t.2 2) (t.2 3) (by simp)
        simp only [edgeGram_coordinates] at r
        exact r.trans (value _)⟩
  have pack_inj : Function.Injective pack := by
    rintro ⟨s,p⟩ ⟨t,q⟩ h
    have eq : f s ∘ p = f t ∘ q := tuple_inj (congrArg Subtype.val h)
    have same : s=t := by
      apply Subtype.ext
      rw [← image,← image]
      ext x
      simp only [mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨q (p.symm i),by simpa using (congrFun eq (p.symm i)).symm⟩
      · rintro ⟨i,rfl⟩
        exact ⟨p (q.symm i),by simpa using (congrFun eq (q.symm i))⟩
    subst t
    exact congrArg (Prod.mk s) (Equiv.ext fun i => inj s (congrFun eq i))
  have bound := Fintype.card_le_of_injective pack pack_inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_perm,
    Fintype.card_fin, Nat.mul_comm] at bound
  have count : (good.card : ℝ) = count₄ P (fun x y z w => tetraGram x y z w=v) := by
    unfold good
    rw [← Finset.sum_boole]
    simp only [Finset.sum_product,count₄,bit]
  rw [← count]
  change 24 * (S.card:ℝ) ≤ _
  exact_mod_cast (show 24 * S.card ≤ good.card from bound)

end
end ThreePeaks.Proof.Cover
