module

public import LhotseBase
public import LhotseCoverMass

@[expose] public section

/-! The sharp bound for patterns whose adjacency graph contains no four-clique.
Compression is on integer weights and keeps the underlying pattern fixed. -/
namespace ThreePeaks.Lhotse

namespace Compression
open Finset

def mass (F : Pattern) (w : Fin F.m → ℕ) := ∑ e, weight w (F.vertex e)

/-- Whenever the support has four labels, two labels share no triple. -/
theorem uncovered (F : Pattern) (h : F.noClique) (w : Fin F.m → ℕ)
    (large : 3 < (support w).card) :
    ∃ i ∈ support w, ∃ j ∈ support w, i ≠ j ∧ ¬ F.adj i j := by
  obtain ⟨c⟩ : Nonempty (Fin 4 ↪ ↥(support w)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (show 4 ≤ (support w).card from large))
  let a : Fin 4 ↪ Fin F.m := ⟨fun i => (c i).val, fun _ _ e => c.injective (Subtype.ext e)⟩
  by_contra! hall
  exact h ⟨a,fun i j ne => hall (a i) (c i).property (a j) (c j).property (a.injective.ne ne)⟩

/-- For an uncovered pair, at least one of the two directions of transfer
preserves or increases the sum of triple weights. -/
theorem improve (F : Pattern) (w : Fin F.m → ℕ) (i j : Fin F.m)
    (hi : i ∈ support w) (hj : j ∈ support w) (absent : ¬ F.adj i j) :
    mass F w ≤ mass F (shift w i j) ∨ mass F w ≤ mass F (shift w j i) := by
  have heq : w i * mass F (shift w i j) + w j * mass F (shift w j i) =
      (w i + w j) * mass F w := by
    simp only [mass, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun e _ => edge_affine w i j _ (fun h => absent ⟨e,h⟩))
  by_contra! bad
  rw [add_mul] at heq
  exact (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left bad.1 (mem_support.mp hi))
    (Nat.mul_lt_mul_of_pos_left bad.2 (mem_support.mp hj))).ne heq

/-- With at most three positive labels, each contributing triple uses them all. -/
theorem image_eq (F : Pattern) (w : Fin F.m → ℕ) (small : (support w).card ≤ 3)
    (e : Fin F.b) (he : weight w (F.vertex e) ≠ 0) :
    univ.image (F.vertex e) = support w := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    apply mem_support.mpr
    apply Nat.pos_of_ne_zero
    intro hz
    apply he
    fin_cases l <;> simp [weight] at hz ⊢ <;> simp [hz]
  rw [card_image_of_injective _ (F.vertex e).injective,card_univ,Fintype.card_fin]
  exact small

/-- Simplicity of the pattern gives at most one contributing triple.
The factor 27 is exactly the three-variable AM-GM constant. -/
theorem small_bound (F : Pattern) (w : Fin F.m → ℕ) (small : (support w).card ≤ 3) :
    27 * mass F w ≤ (∑ i, w i)^3 := by
  by_cases hex : ∃ e, weight w (F.vertex e) ≠ 0
  · obtain ⟨e,he⟩ := hex
    have other (f : Fin F.b) (_ : f ∈ univ) (ne : f ≠ e) : weight w (F.vertex f) = 0 := by
      by_contra hf
      apply ne
      apply F.unique
      ext x
      have eq := (image_eq F w small f hf).trans (image_eq F w small e he).symm
      simpa [Set.mem_range] using (Finset.ext_iff.mp eq x)
    rw [mass,sum_eq_single e other (by simp)]
    have hsum : ∑ i ∈ univ.image (F.vertex e), w i ≤ ∑ i, w i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_image (F.vertex e).injective.injOn] at hsum
    apply (triple_bound _ _ _).trans
    apply Nat.pow_le_pow_left
    simpa [Fin.sum_univ_succ,Nat.add_assoc] using hsum
  push Not at hex
  simp [mass,hex]

/-- Repeatedly transfer weight across an uncovered pair until the support
has size at most three. Each step strictly decreases its cardinality. -/
theorem bound (F : Pattern) (h : F.noClique) (w : Fin F.m → ℕ) :
    27 * mass F w ≤ (∑ i, w i)^3 := by
  generalize hn : (support w).card = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases small : (support w).card ≤ 3
    · exact small_bound F w small
    obtain ⟨i,hi,j,hj,ne,absent⟩ := uncovered F h w (lt_of_not_ge small)
    have step (a b : Fin F.m) (ha : a ∈ support w) (hb : b ∈ support w)
        (hne : a ≠ b) (good : mass F w ≤ mass F (shift w a b)) :
        27 * mass F w ≤ (∑ i, w i)^3 := by
      have next := ih _ ((shrink w a b ha hb hne).trans_eq hn) (shift w a b) rfl
      rw [sum_shift w a b hne] at next
      exact (Nat.mul_le_mul_left 27 good).trans next
    rcases improve F w i j hi hj absent with good | good
    · exact step i j hi hj ne good
    · exact step j i hj hi ne.symm good

end Compression

theorem pattern_bound (F : Pattern) (h : F.noClique) : 27 * F.b ≤ F.m ^ 3 := by
  simpa [Compression.mass,Compression.weight] using Compression.bound F h (fun _ => 1)

end ThreePeaks.Lhotse
