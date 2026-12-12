module

public import ComponentGeometryAxes

@[expose] public section

/-!
# The lower bound from four orthogonal unit circles

Choose one point from each coordinate circle. The four vectors are
orthonormal, so the three differences from the first have Gram determinant
four. Equal samples on the circles give the fourth power of the sample size.
-/

namespace ThreePeaks.Proof
open Matrix
open scoped Classical
noncomputable section

namespace Lenz

private def a (i : Fin 4) : Fin 8 := ⟨2 * i.val, by omega⟩
private def b (i : Fin 4) : Fin 8 := ⟨2 * i.val + 1, by omega⟩

private lemma ab : ∀ i j, a i ≠ b j := by decide

private def circle (i : Fin 4) : Ellipse where
  center := 0
  u := Pi.single (a i) 1
  w := Pi.single (b i) 1
  independent := by
    intro r s h
    constructor
    · simpa [Pi.single_apply, ab i i] using h (a i)
    · simpa [Pi.single_apply, (ab i i).symm] using h (b i)

private lemma coords {i : Fin 4} {x : Point 8} (hx : (circle i).contains x) :
    ∃ r s : ℝ, r^2 + s^2 = 1 ∧
      x = r • Pi.single (a i) (1 : ℝ) + s • Pi.single (b i) (1 : ℝ) := by
  obtain ⟨r,s,h,eq⟩ := hx
  refine ⟨r,s,h,?_⟩
  funext t
  simpa [circle] using eq t

private lemma self_dot {i : Fin 4} {x : Point 8} (hx : (circle i).contains x) :
    dotProduct x x = 1 := by
  obtain ⟨r,s,h,rfl⟩ := coords hx
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    single_dotProduct, Pi.single_apply, smul_eq_mul]
  simpa [ab i i, (ab i i).symm, sq] using h

private lemma orth {i j : Fin 4} {x y : Point 8}
    (hx : (circle i).contains x) (hy : (circle j).contains y) (ne : i ≠ j) :
    dotProduct x y = 0 := by
  have aa : ∀ i j, i ≠ j → a i ≠ a j := by decide
  have bb : ∀ i j, i ≠ j → b i ≠ b j := by decide
  obtain ⟨r,s,_,rfl⟩ := coords hx
  obtain ⟨t,u,_,rfl⟩ := coords hy
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    single_dotProduct, Pi.single_apply, smul_eq_mul]
  simp [aa i j ne, bb i j ne, ab i j, (ab j i).symm]

private lemma gram {x y z w : Point 8} (hx : (circle 0).contains x)
    (hy : (circle 1).contains y) (hz : (circle 2).contains z)
    (hw : (circle 3).contains w) : tetraGram x y z w = 4 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => dotProduct (![y,z,w] i - x) (![y,z,w] j - x)
  change M.det = 4
  rw [Matrix.det_fin_three]
  have last : ![y,z,w] 2 = w := rfl
  norm_num [M, last, sub_dotProduct, dotProduct_sub, self_dot hx, self_dot hy, self_dot hz,
    self_dot hw, orth hx hy (by decide), orth hx hz (by decide), orth hx hw (by decide),
    orth hy hx (by decide), orth hz hx (by decide), orth hw hx (by decide),
    orth hy hz (by decide), orth hy hw (by decide), orth hz hw (by decide),
    orth hz hy (by decide), orth hw hy (by decide), orth hw hz (by decide)]

private def edge : Pattern :=
  ⟨4, 1, fun _ => Function.Embedding.refl _, fun i => ⟨0,i,rfl⟩,
    fun _ _ _ => Subsingleton.elim _ _⟩

/-- All four-point transversals survive arbitrary padding to size `n`. -/
theorem lower (n : ℕ) : ∃ P : Finset (Point 8), P.card = n ∧
    (n / 4)^4 ≤ simplexCount 3 P 4 := by
  let A : Fin 4 → Set (Point 8) := fun i => {x | (circle i).contains x}
  have inf (i : Fin 4) : (A i).Infinite := by
    obtain ⟨F⟩ := Cover.frame_exists (circle i)
    apply (F.inf.image (WithLp.ofLp_injective 2).injOn).mono
    rintro _ ⟨x,hx,rfl⟩
    exact F.sub _ hx
  have box : edge.box A 4 := fun _ _ _ _ _ => gram
  obtain ⟨P,_,pc,lo⟩ := edge.resample A 4 inf box circle (fun _ _ h => h) (n/4)
  change P.card = 4 * (n/4) at pc
  change 1 * (n/4)^4 ≤ _ at lo
  rw [one_mul] at lo
  obtain ⟨Q,pq,cq⟩ := Infinite.exists_superset_card_eq P n (by omega)
  refine ⟨Q,cq,lo.trans (Finset.card_le_card ?_)⟩
  intro t ht
  exact Finset.mem_filter.mpr ⟨Finset.powersetCard_mono pq (Finset.mem_filter.mp ht).1,
    (Finset.mem_filter.mp ht).2⟩

end Lenz

/-- Bounding the loss from rounding down by the tangent line to the fourth power. -/
private lemma round_four (n : ℕ) :
    (n : ℝ)^4 - 12 * (n : ℝ)^3 ≤ 256 * ((n / 4 : ℕ) : ℝ)^4 := by
  let x := 4 * ((n / 4 : ℕ) : ℝ)
  have hx : (n : ℝ) ≤ x + 3 := by
    unfold x
    exact_mod_cast (show n ≤ 4 * (n / 4) + 3 by omega)
  calc
    _ ≤ (n : ℝ)^4 + 4 * (n : ℝ)^3 * (x - n) := by
      linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ (n : ℝ)^3 by positivity)]
    _ ≤ (n : ℝ)^4 + 4 * (n : ℝ)^3 * (x - n) +
        (x - n)^2 * ((x + n)^2 + 2 * (n : ℝ)^2) := by
      exact le_add_of_nonneg_right (by positivity)
    _ = _ := by unfold x; ring

/-- The lower half of the sharp tetrahedron estimate in dimension eight. -/
theorem lower_eight : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ (P : Finset (Point 8)) (v : ℝ), P.card = n ∧ 0 < v ∧
      ((1/256 : ℝ) - ε) * (n : ℝ)^4 ≤ (simplexCount 3 P v : ℝ) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨P,pc,lo⟩ := Lenz.lower n
  refine ⟨P,4,pc,by norm_num,?_⟩
  have he : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast hn))
  have h3 : 0 ≤ (n : ℝ)^3 := by positivity
  have hl : ((n / 4 : ℕ) : ℝ)^4 ≤ (simplexCount 3 P 4 : ℝ) := by exact_mod_cast lo
  linarith [round_four n, mul_le_mul_of_nonneg_right he.le h3]

end
end ThreePeaks.Proof
