module

public import LhotseGram

@[expose] public section

/-!
# Equal-area triangles from three orthogonal circles

Take m points on each unit circle in three disjoint coordinate planes.
Every transversal has Gram determinant 3, hence area √3 / 2. The label
and point index can both be recovered from any vertex, so unordered
triangles are counted once. Extra points allow every cardinality n.
-/

namespace ThreePeaks.Lhotse
open Matrix Finset
open scoped Classical
noncomputable section

namespace Lenz

private def a (i : Fin 3) : Fin 6 := ⟨2 * i.val, by omega⟩
private def b (i : Fin 3) : Fin 6 := ⟨2 * i.val + 1, by omega⟩
private lemma ab : ∀ i j, a i ≠ b j := by decide

variable {m : ℕ}

private def u (j : Fin m) : ℝ := j.val / ((m : ℝ) + 1)
private def w (j : Fin m) : ℝ := Real.sqrt (1 - u j ^ 2)

private lemma unit (j : Fin m) : u j ^ 2 + w j ^ 2 = 1 := by
  have h : 0 ≤ u j := by unfold u; positivity
  have h' : u j < 1 := by
    unfold u
    rw [div_lt_one (by positivity)]
    exact lt_trans (by exact_mod_cast j.isLt : (j.val:ℝ) < m) (by linarith)
  rw [w,Real.sq_sqrt (by nlinarith)]
  ring

private def pt (i : Fin 3) (j : Fin m) : Point 6 :=
  u j • Pi.single (a i) (1 : ℝ) + w j • Pi.single (b i) (1 : ℝ)

private lemma self_dot (i : Fin 3) (j : Fin m) : dotProduct (pt i j) (pt i j) = 1 := by
  simp only [pt,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    single_dotProduct,Pi.single_apply,smul_eq_mul]
  simpa [ab i i,(ab i i).symm,sq] using unit j

private lemma orth {i k : Fin 3} (j l : Fin m) (ne : i ≠ k) :
    dotProduct (pt i j) (pt k l) = 0 := by
  have aa : ∀ i k, i ≠ k → a i ≠ a k := by decide
  have bb : ∀ i k, i ≠ k → b i ≠ b k := by decide
  simp only [pt,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    single_dotProduct,Pi.single_apply,smul_eq_mul]
  simp [aa i k ne,bb i k ne,ab i k,(ab k i).symm]

private lemma recover {i k : Fin 3} {j l : Fin m} (h : pt i j = pt k l) :
    i = k ∧ j = l := by
  have same : i = k := by
    by_contra ne
    have q := orth j l ne
    rw [h,self_dot] at q
    exact one_ne_zero q
  subst k
  have e : u j = u l := by simpa [pt,Pi.single_apply,ab i i] using congrFun h (a i)
  unfold u at e
  exact ⟨rfl,Fin.ext (by exact_mod_cast (div_left_inj' (by positivity)).mp e)⟩

private lemma gram (i j k : Fin m) : triGram (pt 0 i) (pt 1 j) (pt 2 k) = 3 := by
  rw [triGram_eq]
  norm_num [sub_dotProduct,dotProduct_sub,self_dot,
    orth i j (show (0 : Fin 3) ≠ 1 by decide),orth i k (show (0 : Fin 3) ≠ 2 by decide),
    orth j i (show (1 : Fin 3) ≠ 0 by decide),orth j k (show (1 : Fin 3) ≠ 2 by decide),
    orth k i (show (2 : Fin 3) ≠ 0 by decide),orth k j (show (2 : Fin 3) ≠ 1 by decide)]

/-- Distinct transversals yield distinct three-element sets. -/
private lemma count (P : Finset (Point 6)) (mem : ∀ i (j : Fin m), pt i j ∈ P) :
    m^3 ≤ simplexCount 2 P 3 := by
  let vertex (x : Fin 3 → Fin m) (i : Fin 3) := pt i (x i)
  let triangle (x : Fin 3 → Fin m) := univ.image (vertex x)
  have valid (x) : triangle x ∈ simplexSets 2 P 3 := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,vertex x 0,![vertex x 1,vertex x 2],?_,?_⟩
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem i (x i)
    · have inj : Function.Injective (vertex x) := fun _ _ eq => (recover eq).1
      simp [triangle,card_image_of_injective _ inj]
    · ext z
      simp [triangle,Fin.exists_fin_succ,eq_comm]
    · exact gram _ _ _
  let pack (x : Fin 3 → Fin m) : ↥(simplexSets 2 P 3) := ⟨triangle x,valid x⟩
  have inj : Function.Injective pack := by
    intro x y h
    have eq : triangle x = triangle y := congrArg Subtype.val h
    funext i
    have hi : vertex x i ∈ triangle y := eq ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨k,_,hk⟩ := mem_image.mp hi
    obtain ⟨rfl,he⟩ := recover hk
    exact he.symm
  simpa [simplexCount,Fintype.card_fun] using Fintype.card_le_of_injective pack inj

set_option maxHeartbeats 900000 in
/-- Three equally sampled circles, padded to any prescribed total size. -/
theorem lower (n : ℕ) : ∃ P : Finset (Point 6), P.card = n ∧
    (n / 3)^3 ≤ simplexCount 2 P 3 := by
  let m := n / 3
  let sample (z : Fin 3 × Fin m) := pt z.1 z.2
  let Q := univ.image sample
  have le : Q.card ≤ n := by
    apply card_image_le.trans
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin]
    unfold m
    omega
  obtain ⟨P,sub,pc⟩ := Infinite.exists_superset_card_eq Q n le
  exact ⟨P,pc,count (m := m) P fun i j => sub (mem_image_of_mem sample (mem_univ (i,j)))⟩

end Lenz

private lemma round_three (n : ℕ) :
    (n : ℝ)^3 - 6 * (n : ℝ)^2 ≤ 27 * ((n / 3 : ℕ) : ℝ)^3 := by
  let x := 3 * ((n / 3 : ℕ) : ℝ)
  have hx : (n : ℝ) ≤ x + 2 := by
    unfold x
    exact_mod_cast (show n ≤ 3 * (n / 3) + 2 by omega)
  calc
    _ ≤ (n : ℝ)^3 + 3 * (n : ℝ)^2 * (x - n) := by
      linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ (n : ℝ)^2 by positivity)]
    _ ≤ (n : ℝ)^3 + 3 * (n : ℝ)^2 * (x - n) + (x - n)^2 * (x + 2 * n) := by
      exact le_add_of_nonneg_right (by unfold x; positivity)
    _ = _ := by unfold x; ring

/-- The lower half of the sharp coefficient for triangles in six dimensions. -/
theorem lower_six : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ (P : Finset (Point 6)) (v : ℝ), P.card = n ∧ 0 < v ∧
      ((1/27 : ℝ) - ε) * (n : ℝ)^3 ≤ (simplexCount 2 P v : ℝ) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨P,pc,lo⟩ := Lenz.lower n
  refine ⟨P,3,pc,by norm_num,?_⟩
  have he : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast hn))
  have h2 : 0 ≤ (n : ℝ)^2 := by positivity
  have hl : ((n / 3 : ℕ) : ℝ)^3 ≤ (simplexCount 2 P 3 : ℝ) := by exact_mod_cast lo
  linarith [round_three n, mul_le_mul_of_nonneg_right he.le h2]

end
end ThreePeaks.Lhotse
