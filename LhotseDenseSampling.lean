module

public import DensePatterns

@[expose] public section

/-!
# Simultaneous extraction for any simplex size

Choose exactly one order for every counted simplex. Sampling a tuple with
replacement and recording *all* embedded copies of these representatives
works for every arity. No permutation factor enters the density.
-/

namespace ThreePeaks.Lhotse.Density
open scoped Classical BigOperators
open Finset
open ThreePeaks.Proof.Dense (bit collisions marginal prob frequent_color disjoint_box HasBox)
noncomputable section

/-- Take one order from the actual witnesses in the definition of simplexSets. -/
theorem encode_levels {d : ℕ} (j : ℕ) (P : Finset (Point d)) (V : Finset ℝ) :
    ∃ A : Finset (Fin (j+1) → ↥P),
      A.card = (V.biUnion (simplexSets j P)).card ∧
      (∀ x ∈ A, Function.Injective x ∧ gramValue (x 0).val (fun i : Fin j => (x i.succ).val) ∈ V) ∧
      (∀ x ∈ A, ∀ y ∈ A, Set.range x = Set.range y → x = y) := by
  let U := V.biUnion (simplexSets j P)
  have one (S : ↥U) : ∃ x : Fin (j+1) → ↥P,
      univ.image (fun i => (x i).val) = S.val ∧
      gramValue (x 0).val (fun i : Fin j => (x i.succ).val) ∈ V := by
    obtain ⟨v,hv,hS⟩ := mem_biUnion.mp S.property
    obtain ⟨hs,p,q,eq,val⟩ := mem_filter.mp hS
    let f : Fin (j+1) → Point d := Fin.cons p q
    have im : univ.image f = S.val := by
      rw [eq]
      ext a
      simp [f,Fin.exists_fin_succ,eq_comm]
    have mem (i) : f i ∈ P := (mem_powersetCard.mp hs).1 (by
      rw [← im]; exact mem_image_of_mem f (mem_univ i))
    refine ⟨fun i => ⟨f i,mem i⟩,im,?_⟩
    exact val.symm ▸ hv
  choose f im hit using one
  have inj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    rw [← im i,← im j,hij]
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  · intro x hx
    obtain ⟨S,_,rfl⟩ := mem_image.mp hx
    refine ⟨?_,hit S⟩
    have eq : (univ.image (fun i => (f S i).val)).card = (univ : Finset (Fin (j+1))).card := by
      rw [im,card_univ,Fintype.card_fin]
      obtain ⟨_,_,hS⟩ := mem_biUnion.mp S.property
      exact (mem_powersetCard.mp (mem_filter.mp hS).1).2
    intro i j hij
    exact card_image_iff.mp eq (mem_univ i) (mem_univ j) (congrArg Subtype.val hij)
  · intro x hx y hy hxy
    obtain ⟨S,_,rfl⟩ := mem_image.mp hx
    obtain ⟨T,_,rfl⟩ := mem_image.mp hy
    have eq : S = T := by
      apply Subtype.ext
      rw [← im S,← im T]
      apply Finset.coe_injective
      change (↑(univ.image (Subtype.val ∘ f S)) : Set (Point d)) =
        ↑(univ.image (Subtype.val ∘ f T))
      simp only [coe_image,coe_univ,Set.image_univ,Set.range_comp,hxy]
    exact congrArg f eq

theorem encode {d : ℕ} (j : ℕ) (P : Finset (Point d)) (v : ℝ) :
    ∃ A : Finset (Fin (j+1) → ↥P),
      A.card = simplexCount j P v ∧
      (∀ x ∈ A, Function.Injective x ∧ gramValue (x 0).val (fun i : Fin j => (x i.succ).val) = v) ∧
      (∀ x ∈ A, ∀ y ∈ A, Set.range x = Set.range y → x = y) := by
  simpa only [singleton_biUnion,mem_singleton,simplexCount] using encode_levels j P {v}

def color {k : ℕ} {α : Type} (A : Finset (Fin k → α)) {m : ℕ} (x : Fin m → α) :
    Finset (Fin k ↪ Fin m) :=
  univ.filter fun e => x ∘ e ∈ A

theorem mean_color {k : ℕ} {α : Type} [Fintype α] [Nonempty α] (A : Finset (Fin k → α))
    (m : ℕ) :
    (𝔼 x : Fin m → α, ((color A x).card:ℝ)) =
      (m.descFactorial k:ℝ) * (A.card / (Fintype.card α : ℝ)^k) := by
  have cnt (x : Fin m → α) : ((color A x).card:ℝ) =
      ∑ e : Fin k ↪ Fin m, bit (x ∘ e ∈ A) := by
    unfold color
    rw [← sum_boole]
    apply sum_congr rfl
    intro e _
    unfold bit
    split_ifs <;> rfl
  have mass : (𝔼 y, bit (y ∈ A)) = (A.card:ℝ) / (Fintype.card α : ℝ)^k := by
    rw [prob,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    congr 3
    ext x
    simp
  simp_rw [cnt]
  rw [expect_sum_comm]
  calc
    _ = ∑ _ : Fin k ↪ Fin m, (A.card:ℝ)/(Fintype.card α : ℝ)^k := by
      apply sum_congr rfl
      intro e _
      rw [← mass]
      convert! marginal e (fun y => bit (y ∈ A)) using 1 <;> congr 2 <;> exact Subsingleton.elim _ _
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

/-- Enough labels that losses from tuples with collisions use at most
half the available excess over c. -/
private theorem many_labels (k : ℕ) (c ε : ℝ) (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ c * (m:ℝ)^k + ε / 2 * (m:ℝ)^k <
      (m.descFactorial k : ℝ) * (c + ε) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * (k:ℝ)^2 * (c+ε) / ε)
  have h := (div_lt_iff₀ he).mp hm
  have pos : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) hm
  refine ⟨m, by exact_mod_cast pos, ?_⟩
  have col : (m:ℝ)^k * m ≤ (m.descFactorial k : ℝ) * m + (k:ℝ)^2 * (m:ℝ)^k := by
    exact_mod_cast collisions m k
  apply lt_of_mul_lt_mul_right _ pos.le
  nlinarith only [mul_lt_mul_of_pos_right h (pow_pos pos k),
    mul_le_mul_of_nonneg_right col (show 0 ≤ c+ε by positivity)]

/-- Positive density excess in A forces one fixed family of embeddings
above the threshold on every transversal of a disjoint box. -/
theorem simultaneous (k s : ℕ) (c ε : ℝ) (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (α : Type) [Fintype α] [Nonempty α], N ≤ Fintype.card α →
      ∀ A : Finset (Fin k → α), (c+ε)*(Fintype.card α : ℝ)^k < A.card →
        ∃ (m : ℕ) (B : Finset (Fin k ↪ Fin m)), c * (m:ℝ)^k < B.card ∧
          HasBox (fun _ : Fin m => s) (fun x => color A x = B) := by
  obtain ⟨m,hp,hm⟩ := many_labels k c ε hc he
  let C := Finset (Fin k ↪ Fin m)
  let L : ℝ := (m:ℝ)^k
  let δ : ℝ := ε / 2 / Fintype.card C
  have cpos : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos (α := C)
  have pos : 0 < L := by unfold L; positivity
  have hd : 0 < δ := by unfold δ; positivity
  let d : Fin m → ℕ := fun _ => s
  obtain ⟨N,hN⟩ := disjoint_box _ (Fin m) d rfl δ hd
  refine ⟨N, ?_⟩
  intro α _ _ hn A excess
  have nn : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have lower : c+ε < (A.card:ℝ) / (Fintype.card α : ℝ)^k :=
    (lt_div_iff₀ (pow_pos nn k)).mpr excess
  have bounded (B : C) : (B.card:ℝ) ≤ L := by
    unfold L
    have h := B.card_le_univ
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] at h
    exact_mod_cast h.trans (Nat.descFactorial_le_pow m k)
  have large : c*L + Fintype.card C * (L * δ) <
      𝔼 x : Fin m → α, ((color A x).card:ℝ) := by
    rw [mean_color]
    have val : Fintype.card C * (L * δ) = ε/2 * L := by
      unfold δ
      field_simp
    rw [val]
    exact hm.trans_le (mul_le_mul_of_nonneg_left lower.le (by positivity))
  obtain ⟨B,score,mass⟩ := frequent_color (X := Fin m → α) (C := C)
    (color A) (fun B => B.card) (c*L) L δ (by positivity) pos hd bounded large
  refine ⟨m,B,score,?_⟩
  apply hN α hn (fun x => color A x = B)
  convert! mass using 1
  congr 3
  exact Subsingleton.elim _ _

end
end ThreePeaks.Lhotse.Density
