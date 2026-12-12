module

public import DenseSampling
public import ThirdPeakProof

@[expose] public section

/-! Encode each unordered simplex by exactly one successful ordering. Sample
labels with replacement. Averaging over embeddings counts that ordering once,
so no factor of 24 is lost or assumed. -/
namespace ThreePeaks.Proof.Dense
open scoped Classical BigOperators
open Finset
noncomputable section

/-- Some color beating a fixed threshold has uniformly positive mass. -/
theorem frequent_color {X C : Type} [Fintype X] [Nonempty X] [Fintype C] [Nonempty C]
    (paint : X → C) (score : C → ℝ)
    (q L δ : ℝ) (hq : 0 ≤ q) (hL : 0 < L) (hδ : 0 < δ)
    (bounded : ∀ c, score c ≤ L)
    (large : q + Fintype.card C * (L * δ) < 𝔼 x, score (paint x)) :
    ∃ c, q < score c ∧ δ ≤ 𝔼 x, bit (paint x = c) := by
  by_contra! rare
  let g (x : X) (c : C) := if q < score c then L * bit (paint x = c) else 0
  have ub (x : X) : score (paint x) ≤ q + ∑ c, g x c := by
    have nn (c) (_ : c ∈ (univ : Finset C)) : 0 ≤ g x c := by
      unfold g bit; split_ifs <;> positivity
    by_cases hi : q < score (paint x)
    · have h := single_le_sum nn (mem_univ (paint x))
      have at_x : g x (paint x) = L := by simp [g,hi,bit]
      rw [at_x] at h
      exact (bounded _).trans (by linarith)
    exact le_add_of_le_of_nonneg (le_of_not_gt hi) (sum_nonneg nn)
  have bd (c) : (𝔼 x, g x c) ≤ L * δ := by
    by_cases hi : q < score c
    · simp only [g,ite_eq_left hi,← mul_expect]
      exact mul_le_mul_of_nonneg_left (rare c hi).le hL.le
    · simp only [g,ite_eq_right hi,expect_const_zero]
      positivity
  apply large.not_ge
  refine (expect_le_expect (s := univ) (fun x _ => ub x)).trans ?_
  rw [expect_add_distrib,Fintype.expect_const,expect_sum_comm]
  exact add_le_add_right (by simpa using sum_le_sum (s := univ) (fun c _ => bd c)) q

/-- Choose sufficiently many labels so even the loss from the four distinct
input positions leaves at least half the original excess. -/
theorem many_labels (ε : ℝ) (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ((m:ℝ)^4 / 256 + ε / 2 * (m:ℝ)^4) <
      (m.descFactorial 4 : ℝ) * (1/256 + ε) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (32 * (1/256+ε) / ε)
  have h := (div_lt_iff₀ he).mp hm
  have pos : 0 < (m:ℝ) := lt_trans (by positivity) hm
  refine ⟨m, by exact_mod_cast pos, ?_⟩
  have hc : (m:ℝ)^4 * m ≤ (m.descFactorial 4 : ℝ) * m + 4^2 * (m:ℝ)^4 := by
    exact_mod_cast collisions m 4
  apply lt_of_mul_lt_mul_right _ pos.le
  nlinarith only [mul_lt_mul_of_pos_right h (pow_pos pos 4),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ 1/256+ε by positivity)]

/-- Take one order from the actual witnesses in the definition of simplexSets. -/
theorem encode (P : Finset (Point 8)) (v : ℝ) :
    ∃ A : Finset (Fin 4 → ↥P),
      A.card = simplexCount 3 P v ∧
      (∀ x ∈ A, Function.Injective x ∧ tetraGram (x 0) (x 1) (x 2) (x 3) = v) ∧
      (∀ x ∈ A, ∀ y ∈ A, Set.range x = Set.range y → x = y) := by
  let U := simplexSets 3 P v
  have one (S : ↥U) : ∃ x : Fin 4 → ↥P,
      univ.image (fun i => (x i).val) = S.val ∧
      tetraGram (x 0) (x 1) (x 2) (x 3) = v := by
    obtain ⟨hs,p,q,eq,val⟩ := mem_filter.mp S.property
    let f : Fin 4 → Point 8 := Fin.cons p q
    have im : univ.image f = S.val := by
      rw [eq]
      ext a
      simp [f,Fin.exists_fin_succ,eq_comm]
    have mem (i) : f i ∈ P := (mem_powersetCard.mp hs).1 (by
      rw [← im]; exact mem_image_of_mem f (mem_univ i))
    refine ⟨fun i => ⟨f i,mem i⟩,im,?_⟩
    have eqQ : ![q 0, q 1, q 2] = q := by funext i; fin_cases i <;> rfl
    change gramValue p ![q 0, q 1, q 2] = v
    rw [eqQ,val]
  choose f im hit using one
  have inj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    rw [← im i,← im j,hij]
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    rfl
  · intro x hx
    obtain ⟨S,_,rfl⟩ := mem_image.mp hx
    refine ⟨?_,hit S⟩
    have eq : (univ.image (fun i => (f S i).val)).card = (univ : Finset (Fin 4)).card := by
      rw [im,card_univ,Fintype.card_fin]
      exact (mem_powersetCard.mp (mem_filter.mp S.property).1).2
    intro i j hij
    exact card_image_iff.mp eq (mem_univ i) (mem_univ j) (congrArg Subtype.val hij)
  · intro x hx y hy hxy
    obtain ⟨S,_,rfl⟩ := mem_image.mp hx
    obtain ⟨T,_,rfl⟩ := mem_image.mp hy
    have eq : S = T := by
      apply Subtype.ext
      rw [← im S,← im T]
      apply Finset.coe_injective
      change (↑(univ.image (Subtype.val ∘ f S)) : Set (Point 8)) =
        ↑(univ.image (Subtype.val ∘ f T))
      simp only [coe_image,coe_univ,Set.image_univ,Set.range_comp,hxy]
    exact congrArg f eq

def color {α : Type} (A : Finset (Fin 4 → α)) {m : ℕ} (x : Fin m → α) :
    Finset (Fin 4 ↪ Fin m) :=
  univ.filter fun e => x ∘ e ∈ A

theorem mean_color {α : Type} [Fintype α] [Nonempty α] (A : Finset (Fin 4 → α))
    (m : ℕ) :
    (𝔼 x : Fin m → α, ((color A x).card:ℝ)) =
      (m.descFactorial 4:ℝ) * (A.card / (Fintype.card α : ℝ)^4) := by
  have cnt (x : Fin m → α) : ((color A x).card:ℝ) =
      ∑ e : Fin 4 ↪ Fin m, bit (x ∘ e ∈ A) := by
    unfold color
    rw [← sum_boole]
    apply sum_congr rfl
    intro e _
    unfold bit
    split_ifs <;> rfl
  have mass : (𝔼 y, bit (y ∈ A)) = (A.card:ℝ) / (Fintype.card α : ℝ)^4 := by
    rw [prob,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    congr 3
    ext x
    simp
  simp_rw [cnt]
  rw [expect_sum_comm]
  calc
    _ = ∑ _ : Fin 4 ↪ Fin m, (A.card:ℝ)/(Fintype.card α : ℝ)^4 := by
      apply sum_congr rfl
      intro e _
      rw [← mass]
      convert! marginal e (fun y => bit (y ∈ A)) using 1 <;> congr 2 <;> exact Subsingleton.elim _ _
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

end
end ThreePeaks.Proof.Dense
