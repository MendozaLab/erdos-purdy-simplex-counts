module

public import DenseExtraction

@[expose] public section

/-! The density input for unrestricted eight-dimensional tetrahedra.
The proof is combinatorial, uniform over all positive Gram levels. -/
namespace ThreePeaks.Proof
open scoped Classical BigOperators
open ThreePeaks.Proof.Dense Finset

/-- The extraction works for any prescribed positive class size. -/
def DenseBoxAt (t : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset (Point 8), N ≤ P.card →
    ∀ v : ℝ, 0 < v → (1/256 + ε)*(P.card:ℝ)^4 < simplexCount 3 P v →
    ∃ (F : Pattern) (S : Fin F.m → Finset (Point 8)), (∀ i, S i ⊆ P) ∧
      (∀ i, (S i).card = t) ∧ (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      F.box (fun i => ↑(S i)) v ∧ F.m^4 < 256*F.b

/-- A strict asymptotic excess forces a simultaneous t-fold blow-up
of one pattern above the same leading coefficient. -/
theorem denseBoxAt (t : ℕ) (ht : 0 < t) : DenseBoxAt t := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  intro ε he
  obtain ⟨m,hp,hm⟩ := many_labels ε he
  let C := Finset (Fin 4 ↪ Fin m)
  let L : ℝ := (m:ℝ)^4
  let δ : ℝ := ε / 2 / Fintype.card C
  have cpos : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos (α := C)
  have pos : 0 < L := by unfold L; positivity
  have hd : 0 < δ := by unfold δ; positivity
  let d : Fin m → ℕ := fun _ => s
  obtain ⟨N,hN⟩ := disjoint_box _ (Fin m) d rfl δ hd
  refine ⟨N+1, ?_⟩
  intro P hP v _ excess
  have ne : P.Nonempty := card_pos.mp (by omega)
  let _ : Nonempty ↥P := ne.to_subtype
  obtain ⟨A,count,hit,uniq⟩ := encode P v
  have lower : (1/256 + ε) < (A.card:ℝ) / (Fintype.card ↥P : ℝ)^4 := by
    rw [count,Fintype.card_coe]
    exact (lt_div_iff₀ (pow_pos (by exact_mod_cast card_pos.mpr ne : 0 < (P.card:ℝ)) 4)).mpr excess
  have bounded (c : C) : (c.card:ℝ) ≤ L := by
    unfold L
    have h := c.card_le_univ
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] at h
    exact_mod_cast h.trans (Nat.descFactorial_le_pow m 4)
  have large : L/256 + Fintype.card C * (L * δ) <
      𝔼 x : Fin m → ↥P, ((color A x).card:ℝ) := by
    rw [mean_color]
    have val : Fintype.card C * (L * δ) = ε/2 * L := by
      unfold δ
      field_simp
    rw [val]
    exact hm.trans_le (mul_le_mul_of_nonneg_left lower.le (by positivity))
  obtain ⟨B,score,mass⟩ := frequent_color (X := Fin m → ↥P) (C := C)
    (color A) (fun c => c.card) (L/256) L δ (by positivity) pos hd bounded large
  have dense : m^4 < 256 * B.card := by
    have h : (m:ℝ)^4 < 256 * B.card := by
      change (m:ℝ)^4 / 256 < (B.card:ℝ) at score
      linarith
    exact_mod_cast h
  have hsize : N ≤ Fintype.card ↥P := by rw [Fintype.card_coe]; omega
  apply package_box P v A hit uniq B dense
  apply hN ↥P hsize (fun x => color A x = B)
  convert! mass using 1
  congr 3
  exact Subsingleton.elim _ _

/-- The original threshold and contract are recovered literally. -/
theorem denseBoxExtraction : DenseBoxExtraction := denseBoxAt 4375 (by decide)

end ThreePeaks.Proof
