module

public import PowerPartitionThree

@[expose] public section

/-!
# A common selection for every quadratic zero set

Remove blocks of least rank among those meeting the size threshold
at their rank. Each block loses at most a 1/K fraction of its points
to any zero set which cuts across it. The final remainder costs at most
one more such fraction of the original sample.
-/
namespace ThreePeaks.Power
open Finset
open scoped Classical
noncomputable section

variable {d t K s : ℕ} {P : Finset (Point d)}

private def Shift (P : Finset (Point d)) (t s : ℕ) : Prop :=
  ∀ A : Finset ↥P, t ≤ A.card → s = 0 ∨ s < quadRank A

private theorem adjusted_drop (shift : Shift P t s) {A B : Finset ↥P}
    (size : t ≤ B.card) (lt : quadRank A < quadRank B) :
    quadRank A - s < quadRank B - s := by
  rcases shift B size with h|h <;> omega

private theorem choose_block (Q : Finset ↥P) (hk : 0 < K) (shift : Shift P t s)
    (large : ∃ A ⊆ Q, t * K^(quadRank A - s) ≤ A.card) :
    ∃ B ⊆ Q, t ≤ B.card ∧ ∀ R : Point d → Prop, ClosedQuad R →
      (∃ y ∈ B, ¬ R y.val) → K * (B.filter fun x => R x.val).card ≤ B.card := by
  let L := Q.powerset.filter fun A => t * K^(quadRank A - s) ≤ A.card
  obtain ⟨A,aq,al⟩ := large
  have ql : A ∈ L := mem_filter.mpr ⟨mem_powerset.mpr aq,al⟩
  obtain ⟨B,hB,least⟩ := L.exists_min_image quadRank ⟨A,ql⟩
  obtain ⟨sub,size⟩ := mem_filter.mp hB
  have bq := mem_powerset.mp sub
  have tb := (Nat.le_mul_of_pos_right _ (pow_pos hk _)).trans size
  refine ⟨B,bq,tb,?_⟩
  intro R closed miss
  let C := B.filter fun x => R x.val
  have low : quadRank C < quadRank B := quadRank_drop B R closed miss
  have small : C.card < t * K^(quadRank C - s) := by
    apply lt_of_not_ge
    intro ge
    exact low.not_ge (least C (mem_filter.mpr ⟨mem_powerset.mpr
      ((filter_subset _ _).trans bq),ge⟩))
  calc
    K * C.card ≤ K * (t * K^(quadRank C - s)) := Nat.mul_le_mul_left K small.le
    _ = t * K^(quadRank C - s + 1) := by rw [pow_succ]; ring
    _ ≤ t * K^(quadRank B - s) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hk (adjusted_drop shift tb low))
    _ ≤ B.card := size

private def bad (S : ↥P → Finset (Point d)) (R : Point d → Prop) (x : ↥P) : Prop :=
  R x.val ∧ ∃ y ∈ S x, ¬ R y

private theorem selection_aux (P : Finset (Point d)) (ht : 0 < t) (hk : 0 < K)
    (tp : t ≤ P.card) (shift : Shift P t s) (Q : Finset ↥P) :
    ∃ S : ↥P → Finset (Point d),
      (∀ x, x.val ∈ S x ∧ S x ⊆ P ∧ t ≤ (S x).card) ∧
      ∀ R : Point d → Prop, ClosedQuad R →
        K * (Q.filter (bad S R)).card ≤ Q.card + t * K^(dim d - s) := by
  induction Q using (measure fun A : Finset ↥P => A.card).wf.induction with
  | h Q ih =>
    by_cases large : ∃ A ⊆ Q, t * K^(quadRank A - s) ≤ A.card
    · obtain ⟨B,bq,size,sparse⟩ := choose_block Q hk shift large
      have bn : B.Nonempty := card_pos.mp (ht.trans_le size)
      obtain ⟨S,mem,ind⟩ := ih (Q \ B) (card_lt_card (sdiff_ssubset bq bn))
      let C := B.image Subtype.val
      let T (x : ↥P) := if x ∈ B then C else S x
      refine ⟨T,?_,?_⟩
      · intro x
        by_cases hx : x ∈ B
        · rw [show T x = C from ite_eq_left hx]
          refine ⟨mem_image_of_mem _ hx,?_,?_⟩
          · intro y hy
            obtain ⟨z,_,rfl⟩ := mem_image.mp hy
            exact z.property
          · rwa [show C.card = B.card from card_image_of_injective _ Subtype.val_injective]
        · simpa only [T,ite_eq_right hx] using mem x
      intro R closed
      have cost : K * (B.filter (bad T R)).card ≤ B.card := by
        by_cases miss : ∃ y ∈ B, ¬ R y.val
        · apply le_trans _ (sparse R closed miss)
          apply Nat.mul_le_mul_left
          exact card_le_card fun _ h => mem_filter.mpr
            ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
        have empty : B.filter (bad T R) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x h
          obtain ⟨hx,_,y,hy,ny⟩ := mem_filter.mp h
          rw [show T x = C from ite_eq_left hx] at hy
          obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
          exact miss ⟨z,hz,ny⟩
        simp [empty]
      have split : Q.filter (bad T R) ⊆ (Q \ B).filter (bad S R) ∪ B.filter (bad T R) := by
        intro x h
        obtain ⟨hx,hit⟩ := mem_filter.mp h
        by_cases hb : x ∈ B
        · exact mem_union_right _ (mem_filter.mpr ⟨hb,hit⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hb⟩,by
            simpa only [bad,T,ite_eq_right hb] using hit⟩)
      have sum := Nat.mul_le_mul_left K ((card_le_card split).trans (card_union_le _ _))
      rw [Nat.mul_add] at sum
      have prev := ind R closed
      have eq := card_sdiff_add_card_eq_card bq
      omega
    · refine ⟨fun _ => P,fun x => ⟨x.property,Subset.refl _,tp⟩,?_⟩
      intro R closed
      -- No eligible block remains. Only its intersection with R costs anything.
      let A := Q.filter (bad (fun _ => P) R)
      change K * A.card ≤ Q.card + t * K^(dim d - s)
      rcases A.eq_empty_or_nonempty with he|hne
      · simp [he]
      obtain ⟨x,hx⟩ := hne
      obtain ⟨_,_,y,hy,ny⟩ := mem_filter.mp hx
      have miss : ∃ z ∈ (univ : Finset ↥P), ¬ R z.val :=
        ⟨⟨y,hy⟩,mem_univ _,ny⟩
      have low : quadRank A < quadRank (univ : Finset ↥P) := by
        refine lt_of_le_of_lt (quadRank_mono ?_) (quadRank_drop univ R closed miss)
        exact fun z hz => mem_filter.mpr ⟨mem_univ z,(mem_filter.mp hz).2.1⟩
      have rank := adjusted_drop shift (by simpa using tp) low
      have dimbound := quadRank_le (univ : Finset ↥P)
      have small : A.card < t * K^(quadRank A - s) :=
        lt_of_not_ge fun ge => large ⟨A,filter_subset _ _,ge⟩
      calc
        _ ≤ K * (t * K^(quadRank A - s)) := Nat.mul_le_mul_left K small.le
        _ = t * K^(quadRank A - s + 1) := by rw [pow_succ]; ring
        _ ≤ t * K^(dim d - s) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))
        _ ≤ _ := Nat.le_add_left _ _

/-- All chosen blocks contain their assigned points and lie in P. The
exceptional-point bound holds simultaneously for all quadratic zero sets. -/
private theorem partition_shift (P : Finset (Point d)) (ht : 0 < t) (hk : 0 < K)
    (shift : Shift P t s)
    (size : t * K^(dim d - s) ≤ P.card) :
    ∃ S : ↥P → Finset (Point d),
      (∀ x, x.val ∈ S x ∧ S x ⊆ P ∧ t ≤ (S x).card) ∧ Sparse P S K := by
  have tp := (Nat.le_mul_of_pos_right _ (pow_pos hk _)).trans size
  obtain ⟨S,mem,h⟩ := selection_aux P ht hk tp shift univ
  refine ⟨S,mem,?_⟩
  intro R closed
  have bound := h R closed
  have same : univ.filter (bad S R) =
      univ.filter (fun x : ↥P => R x.val ∧ ∃ y ∈ S x, ¬R y) := by
    ext x
    simp [bad]
  rw [card_univ,Fintype.card_coe,same] at bound
  exact bound.trans (show P.card + t * K^(dim d - s) ≤ 2 * P.card by omega)

/-- The threshold loses two powers when the block size is at least three,
since every eligible block then has rank at least three. -/
theorem partition_sharp (d t K : ℕ) (P : Finset (Point d)) (ht : 3 ≤ t)
    (hp : 0 < K) (hn : t * K^(dim d - 2) ≤ P.card) :
    ∃ S : ↥P → Finset (Point d), (∀ x, t ≤ (S x).card) ∧ Sparse P S K := by
  have shift : Shift P t 2 := fun B h => .inr (quadRank_three B (ht.trans h))
  obtain ⟨S,mem,h⟩ := partition_shift P (by omega) hp shift hn
  exact ⟨S,fun x => (mem x).2.2,h⟩

theorem partition_strong (P : Finset (Point d)) (ht : 0 < t) (hk : 0 < K)
    (size : t * K^(dim d + 1) ≤ P.card) :
    ∃ S : ↥P → Finset (Point d),
      (∀ x, x.val ∈ S x ∧ S x ⊆ P ∧ t ≤ (S x).card) ∧ Sparse P S K := by
  apply partition_shift P ht hk (s := 0) (fun _ _ => Or.inl rfl)
  exact (Nat.mul_le_mul_left t (Nat.pow_le_pow_right hk (by omega : dim d - 0 ≤ dim d + 1))).trans size

theorem partition_exists : Partition := by
  intro d t K P ht hk size
  obtain ⟨S,mem,h⟩ := partition_strong P ht hk size
  exact ⟨S,fun x => (mem x).2.2,h⟩

end
end ThreePeaks.Power
