module

public import PowerBase
public import LhotseDense
public import DenseExtraction

@[expose] public section

/-! A family of ordered representatives of distinct simplices can be
relabeled using the occupied labels of its associated simple pattern.
Each relabeled vertex retains a single set across all its occurrences. -/
namespace ThreePeaks.Power
open Finset
open scoped Classical

/-- Number the ambient labels by an equivalence. Injectivity permits the
use of embeddings, and uniqueness by range survives the new numbering. -/
theorem number {α : Type} [Fintype α] {r : ℕ} (A : Finset (Fin r → α))
    (inj : ∀ x ∈ A, Function.Injective x)
    (uniq : ∀ x ∈ A, ∀ y ∈ A, Set.range x = Set.range y → x = y) :
    ∃ (u : Fin (Fintype.card α) ≃ α) (B : Finset (Fin r ↪ Fin (Fintype.card α))),
      B.card = A.card ∧
      (∀ e ∈ B, ∀ f ∈ B, Set.range e = Set.range f → e = f) ∧
      (∀ e ∈ B, u ∘ e ∈ A) := by
  let u := (Fintype.equivFin α).symm
  let B := univ.filter fun e : Fin r ↪ Fin (Fintype.card α) => u ∘ e ∈ A
  have mem (e) (he : e ∈ B) : u ∘ e ∈ A := (mem_filter.mp he).2
  have back (e f : Fin r ↪ Fin (Fintype.card α)) (eq : u ∘ e = u ∘ f) : e = f := by
    ext1 i
    exact u.injective (congrFun eq i)
  refine ⟨u,B,?_,?_,mem⟩
  · refine card_bij (fun e _ => u ∘ e) mem (fun e _ f _ eq => back e f eq) ?_
    intro x hx
    let e : Fin r ↪ Fin (Fintype.card α) := ⟨u.symm ∘ x,u.symm.injective.comp (inj x hx)⟩
    have eq : u ∘ e = x := funext (fun i => u.apply_symm_apply (x i))
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hx⟩,eq⟩
  · intro e he f hf eq
    apply back
    exact uniq _ (mem e he) _ (mem f hf) (by rw [Set.range_comp,Set.range_comp,eq])

theorem good_bound6
    (pattern_bound6 : ∀ (F : Lhotse.Pattern) (S : Fin F.m → Finset (Point 6)) (v : ℝ),
      0 < v → (∀ i, 4375 ≤ (S i).card) → F.box (fun i => ↑(S i)) v → 27 * F.b ≤ F.m^3)
    (P : Finset (Point 6)) (S : ↥P → Finset (Point 6)) (v : ℝ) (hv : 0 < v)
    (size : ∀ x, 4375 ≤ (S x).card) (A : Finset (Fin 3 → ↥P))
    (inj : ∀ x ∈ A, Function.Injective x)
    (uniq : ∀ x ∈ A, ∀ y ∈ A, Set.range x = Set.range y → x = y)
    (full : ∀ x ∈ A, Full S (fun y => Lhotse.triGram (y 0) (y 1) (y 2) = v) x) :
    27*A.card ≤ P.card^3 := by
  obtain ⟨u,B,count,unique,mem⟩ := number A inj uniq
  obtain ⟨F,t,sz,edges,sup⟩ := Lhotse.Density.compress B unique
  rw [Fintype.card_coe] at sz
  rw [← count,← edges]
  refine (pattern_bound6 F (fun i => S (u (t i))) v hv (fun _ => size _) ?_).trans
    (Nat.pow_le_pow_left sz 3)
  intro e x y z hx hy hz
  apply full _ (mem _ (sup e)) ![x,y,z]
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem good_bound8
    (pattern_bound8 : ∀ (F : Proof.Pattern) (S : Fin F.m → Finset (Point 8)) (v : ℝ),
      0 < v → (∀ i, 4375 ≤ (S i).card) → F.box (fun i => ↑(S i)) v → 256 * F.b ≤ F.m^4)
    (P : Finset (Point 8)) (S : ↥P → Finset (Point 8)) (v : ℝ) (hv : 0 < v)
    (size : ∀ x, 4375 ≤ (S x).card) (A : Finset (Fin 4 → ↥P))
    (inj : ∀ x ∈ A, Function.Injective x)
    (uniq : ∀ x ∈ A, ∀ y ∈ A, Set.range x = Set.range y → x = y)
    (full : ∀ x ∈ A, Full S (fun y => Proof.tetraGram (y 0) (y 1) (y 2) (y 3) = v) x) :
    256*A.card ≤ P.card^4 := by
  obtain ⟨u,B,count,unique,mem⟩ := number A inj uniq
  obtain ⟨F,t,sz,edges,sup⟩ := Proof.Dense.compress B unique
  rw [Fintype.card_coe] at sz
  rw [← count,← edges]
  refine (pattern_bound8 F (fun i => S (u (t i))) v hv (fun _ => size _) ?_).trans
    (Nat.pow_le_pow_left sz 4)
  intro e x y z w hx hy hz hw
  apply full _ (mem _ (sup e)) ![x,y,z,w]
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact hw

end ThreePeaks.Power
