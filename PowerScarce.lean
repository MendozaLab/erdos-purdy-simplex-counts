module

public import PowerBase

@[expose] public section

/-!
# Counting failure of simultaneous substitutions

Allow the coordinates to vary in their classes one by one. Each tuple
which satisfies the relation but has a bad substitution fails at some
step. At that step all earlier substitutions impose an intersection
of quadratic conditions on a single coordinate. Sparsity bounds this
loss, and summing over coordinates proves the claim in every arity.
-/

namespace ThreePeaks.Power
open Finset
open scoped Classical BigOperators
noncomputable section

namespace Scarcity

/-- A uniform bound on each single-coordinate slice gives the corresponding
bound on all tuples. Resampling a coordinate is a swap with a spare entry. -/
private theorem count_slices {α : Type} [Fintype α] {r K : ℕ} (i : Fin r)
    (B : (Fin r → α) → Prop)
    (bound : ∀ x, K * (univ.filter fun u => B (Function.update x i u)).card ≤
      2 * Fintype.card α) :
    K * (univ.filter B).card ≤ 2 * (Fintype.card α)^r := by
  by_cases pos : 0 < Fintype.card α
  · let swap (p : (Fin r → α) × α) := (Function.update p.1 i p.2, p.1 i)
    have inv : Function.Involutive swap := by
      rintro ⟨x,u⟩
      simp [swap]
    have eq : (∑ x, (univ.filter fun u => B (Function.update x i u)).card) =
        (univ.filter B).card * Fintype.card α := by
      have h := Fintype.sum_bijective swap inv.bijective
        (fun p => if B (Function.update p.1 i p.2) then 1 else (0:ℕ))
        (fun p => if B p.1 then 1 else (0:ℕ)) (fun _ => rfl)
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
      simp only [sum_boole,Nat.cast_id] at h
      rw [h]
      calc
        _ = ∑ x, (if B x then 1 else (0:ℕ)) * Fintype.card α := by
          apply sum_congr rfl
          intro x _
          by_cases h : B x <;> simp [h]
        _ = _ := by rw [← sum_mul,sum_boole,Nat.cast_id]
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [mul_assoc,← eq,mul_sum]
    refine (sum_le_sum (fun x _ => bound x)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul]
    exact le_of_eq (by ring)
  · have h : univ.filter B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x _
      exact pos (Fintype.card_pos_iff.mpr ⟨x i⟩)
    simp [h]

variable {d r K : ℕ} {P : Finset (Point d)}
  (S : ↥P → Finset (Point d)) (R : (Fin r → Point d) → Prop)

/-- The first k coordinates vary in their classes and all others stay put. -/
private def choices (x : Fin r → ↥P) (k : ℕ) (y : Fin r → Point d) : Prop :=
  ∀ j, if j.val < k then y j ∈ S (x j) else y j = (x j).val

private def stage (x : Fin r → ↥P) (k : ℕ) : Prop :=
  ∀ y, choices S x k y → R y

private def failure (i : Fin r) (x : Fin r → ↥P) : Prop :=
  stage S R x i.val ∧ ¬ stage S R x (i.val + 1)

private theorem some_failure (x : Fin r → ↥P)
    (hx : R (fun i => (x i).val)) (bad : ¬Full S R x) :
    ∃ i, failure S R i x := by
  by_contra! none
  have all (k : ℕ) (hk : k ≤ r) : stage S R x k := by
    induction k with
    | zero =>
      intro y hy
      have e : y = fun j => (x j).val := funext (fun j => by simpa using hy j)
      exact e.symm ▸ hx
    | succ k ih =>
      by_contra h
      exact none ⟨k,hk⟩ ⟨ih (by omega),h⟩
  apply bad
  intro y hy
  exact all r le_rfl y fun j => by simpa [j.isLt] using hy j

/-- The intersection over all earlier substitutions is still a closed
quadratic condition. A single failed substitution supplies a separator. -/
private def slice (x : Fin r → ↥P) (i : Fin r) (p : Point d) : Prop :=
  ∀ y, choices S x i.val y → R (Function.update y i p)

private theorem closed_slice
    (closed : ∀ x i, ClosedQuad (fun p => R (Function.update x i p)))
    (x : Fin r → ↥P) (i : Fin r) : ClosedQuad (slice S R x i) := by
  intro p h
  unfold slice at h
  push Not at h
  obtain ⟨y,hy,fail⟩ := h
  obtain ⟨q,deg,zero,ne⟩ := closed y i p fail
  exact ⟨q,deg,fun z hz => zero z (hz y hy),ne⟩

private theorem slice_loss (x : Fin r → ↥P) (i : Fin r) (u : ↥P)
    (h : failure S R i (Function.update x i u)) :
    slice S R x i u.val ∧ ∃ z ∈ S u, ¬slice S R x i z := by
  constructor
  · intro y hy
    apply h.1
    intro j
    by_cases ne : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne ne]
      exact hy j
  have bad := h.2
  unfold stage at bad
  push Not at bad
  obtain ⟨y,hy,fail⟩ := bad
  refine ⟨y i,by simpa using hy i,?_⟩
  intro good
  apply fail
  have adm : choices S x i.val (Function.update y i (x i).val) := by
    intro j
    by_cases ne : j = i
    · subst j
      simp
    · have lt : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simpa only [Function.update_of_ne ne,lt] using hy j
  simpa only [Function.update_idem,Function.update_eq_self] using good _ adm

private theorem loss (sparse : Sparse P S K)
    (closed : ∀ x i, ClosedQuad (fun p => R (Function.update x i p)))
    (i : Fin r) : K * (univ.filter (failure S R i)).card ≤ 2 * P.card^r := by
  rw [← Fintype.card_coe P]
  apply count_slices i
  intro x
  rw [Fintype.card_coe]
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    (sparse _ (closed_slice S R closed x i))
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,slice_loss S R x i u (mem_filter.mp hu).2⟩

end Scarcity

open Scarcity

/-- For positive K the sum of the single-coordinate losses is at most 2r/K of all tuples. -/
theorem scarce_boxes : ScarceBoxes := by
  intro d r K P S sparse R closed
  let F (i : Fin r) := univ.filter (failure S R i)
  have sub : (univ.filter fun x : Fin r → ↥P =>
      R (fun i => (x i).val) ∧ ¬Full S R x) ⊆ univ.biUnion F := by
    intro x hx
    obtain ⟨_,ok,bad⟩ := mem_filter.mp hx
    obtain ⟨i,hi⟩ := some_failure S R x ok bad
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine (Nat.mul_le_mul_left K ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => loss S R sparse closed i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

end
end ThreePeaks.Power
