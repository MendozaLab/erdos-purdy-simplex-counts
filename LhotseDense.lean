module

public import LhotseBase
public import LhotseDenseSampling

@[expose] public section

/-!
# Positive-density triangle patterns in six dimensions

Each label carries the same class in every edge where it occurs.
The orientation of the encoded triangle is used solely to witness
the Gram level. The edges are distinct unordered triples.
-/

namespace ThreePeaks.Lhotse
open scoped Classical BigOperators
open Finset
open ThreePeaks.Proof.Dense (HasBox)
namespace Density
noncomputable section

/-- Relabel a family of ordered triples using just its occupied labels. -/
theorem compress {m : ℕ} (B : Finset (Fin 3 ↪ Fin m))
    (uniq : ∀ e ∈ B, ∀ f ∈ B, Set.range e = Set.range f → e = f) :
    ∃ (F : Pattern) (r : Fin F.m ↪ Fin m), F.m ≤ m ∧ F.b = B.card ∧
      ∀ e, (F.vertex e).trans r ∈ B := by
  let U := univ.filter fun i : Fin m => ∃ e ∈ B, ∃ j, e j = i
  let idx := (Fintype.equivFin ↥U).symm
  let eid := (Fintype.equivFin ↥B).symm
  let r : Fin (Fintype.card ↥U) ↪ Fin m :=
    idx.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have pick (a : Fin (Fintype.card ↥B)) (i) : (eid a).val i ∈ U :=
    mem_filter.mpr ⟨mem_univ _,(eid a).val,(eid a).property,i,rfl⟩
  let g (a : Fin (Fintype.card ↥B)) (i) := idx.symm ⟨(eid a).val i,pick a i⟩
  have recover (a i) : r (g a i) = (eid a).val i := by
    change (idx (idx.symm _)).val = _
    rw [Equiv.apply_symm_apply]
  let h (a : Fin (Fintype.card ↥B)) : Fin 3 ↪ Fin (Fintype.card ↥U) :=
    ⟨g a, fun i j eq => (eid a).val.injective (by rw [← recover,← recover,eq])⟩
  have hr (a) : (h a).trans r = (eid a).val := by
    ext1 i
    exact recover a i
  have occ (i) : ∃ a j, h a j = i := by
    obtain ⟨e,he,j,hj⟩ := (mem_filter.mp (idx i).property).2
    refine ⟨eid.symm ⟨e,he⟩,j,r.injective ?_⟩
    change r (g _ j) = _
    rw [recover,Equiv.apply_symm_apply]
    exact hj
  have unique (a b) (eq : Set.range (h a) = Set.range (h b)) : a = b := by
    apply eid.injective
    apply Subtype.ext
    apply uniq _ (eid a).property _ (eid b).property
    rw [← hr,← hr]
    change Set.range (r ∘ h a) = Set.range (r ∘ h b)
    rw [Set.range_comp,Set.range_comp,eq]
  refine ⟨⟨_,_,h,occ,unique⟩,r,?_,Fintype.card_coe B,?_⟩
  · simpa using Fintype.card_le_of_embedding r
  · intro a
    change (h a).trans r ∈ B
    rw [hr]; exact (eid a).property

set_option maxHeartbeats 900000 in
/-- A monochromatic box records precisely the same oriented representatives
on every transversal, even for edges sharing labels. -/
theorem package_box {m t : ℕ} (P : Finset (Point 6)) (v : ℝ) (A : Finset (Fin 3 → ↥P))
    (hit : ∀ x ∈ A, Function.Injective x ∧ triGram (x 0) (x 1) (x 2) = v)
    (uniq : ∀ x ∈ A, ∀ y ∈ A, Set.range x = Set.range y → x = y)
    (B : Finset (Fin 3 ↪ Fin m)) (dense : m^3 < 27 * B.card)
    (full : HasBox (fun _ : Fin m => t) (fun x => color A x = B)) :
    ∃ (F : Pattern) (S : Fin F.m → Finset (Point 6)), (∀ i, S i ⊆ P) ∧
      (∀ i, (S i).card = t+1) ∧ (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      F.box (fun i => ↑(S i)) v ∧ F.m^3 < 27*F.b := by
  obtain ⟨S,size,dis,good⟩ := full
  have inhabited (i) : (S i).Nonempty := card_pos.mp (by rw [size]; exact Nat.succ_pos _)
  choose a ha using inhabited
  have tuple (e : Fin 3 ↪ Fin m) (he : e ∈ B) (x : Fin m → ↥P) (hx : ∀ i, x i ∈ S i) : x ∘ e ∈ A := by
    rw [← good x hx] at he
    simp only [color,mem_filter] at he
    exact he.2
  have au : Function.Injective a := by
    intro i j he
    by_contra h
    exact disjoint_left.mp (dis i j h) (ha i) (he.symm ▸ ha j)
  have unique (e) (he : e ∈ B) (f) (hf : f ∈ B) (eq : Set.range e = Set.range f) :
      e = f := by
    have ef := uniq _ (tuple e he a ha) _ (tuple f hf a ha) (by rw [Set.range_comp,Set.range_comp,eq])
    ext1 i
    exact au (congrFun ef i)
  obtain ⟨F,r,sz,edges,support⟩ := compress B unique
  let T := fun i : Fin F.m => (S (r i)).image Subtype.val
  refine ⟨F,T,?_,?_,?_,?_,?_⟩
  · intro i x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  · intro i
    unfold T
    rw [card_image_of_injective _ Subtype.val_injective,size]
  · intro i j h
    rw [disjoint_left]
    intro x hi hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,eq⟩ := mem_image.mp hj
    obtain rfl := Subtype.ext eq
    exact disjoint_left.mp (dis _ _ (r.injective.ne h)) hy hz
  · intro e x y z hx hy hz
    let u := (F.vertex e).trans r
    let q : Fin 3 → Point 6 := ![x,y,z]
    have inT (j : Fin 3) : q j ∈ T (F.vertex e j) := by
      fin_cases j
      · exact hx
      · exact hy
      · exact hz
    choose p hp ep using fun j => mem_image.mp (inT j)
    let g := Function.extend u p a
    have sel (j) : g (u j) = p j := u.injective.extend_apply p a j
    have mem (i) : g i ∈ S i := by
      by_cases h : ∃ j, u j = i
      · obtain ⟨j,rfl⟩ := h
        rw [sel]
        exact hp j
      · change Function.extend u p a i ∈ _
        simp [Function.extend,h,ha]
    have ok := (hit _ (tuple u (support e) g mem)).2
    have hq (j) : (g (u j)).val = q j := (congrArg Subtype.val (sel j)).trans (ep j)
    simp only [Function.comp_apply,hq] at ok
    exact ok
  · rw [edges]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left sz 3) dense

end
end Density

/-- Extract a simultaneous product of any prescribed positive size from
a strict asymptotic excess over the unordered coefficient 1/27. -/
theorem denseAt (t : ℕ) (ht : 0 < t) : DenseAt t := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  intro ε he
  obtain ⟨N,hN⟩ := Density.simultaneous 3 s (1/27) ε (by positivity) he
  refine ⟨N+1, ?_⟩
  intro P hp v _ excess
  have ne : P.Nonempty := card_pos.mp (by omega)
  let _ : Nonempty ↥P := ne.to_subtype
  obtain ⟨A,count,hit,uniq⟩ := Density.encode 2 P v
  have tri (x) (hx : x ∈ A) :
      Function.Injective x ∧ triGram (x 0) (x 1) (x 2) = v := by
    have e : ![(x 1).val,(x 2).val] = (fun i : Fin 2 => (x i.succ).val) := by
      funext i
      fin_cases i <;> rfl
    refine ⟨(hit x hx).1, ?_⟩
    rw [triGram,e]
    exact (hit x hx).2
  obtain ⟨m,B,score,full⟩ := hN ↥P (by rw [Fintype.card_coe]; omega) A
    (by rw [count,Fintype.card_coe]; exact excess)
  have dense : m^3 < 27 * B.card := by
    have h : (m:ℝ)^3 < 27 * B.card := by linarith
    exact_mod_cast h
  exact Density.package_box P v A tri uniq B dense full

end ThreePeaks.Lhotse
