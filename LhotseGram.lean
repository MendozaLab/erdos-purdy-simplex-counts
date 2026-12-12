module

public import LhotseBase
public import ThirdPeakProof

@[expose] public section

namespace ThreePeaks.Lhotse
open MvPolynomial
open ThreePeaks.Proof (Quad Slice₂ closure₂)
noncomputable section

theorem triGram_eq (a b c : Point 6) :
    triGram a b c = dotProduct (b-a) (b-a) * dotProduct (c-a) (c-a) -
      dotProduct (b-a) (c-a) ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j => dotProduct (![b,c] i - a) (![b,c] j - a)
  change M.det = _
  apply (Matrix.det_fin_two M).trans
  simp [M,dotProduct_comm,pow_two]
  left; ring

theorem swapBase (a b c : Point 6) : triGram a b c = triGram b a c := by
  simp only [triGram_eq,dotProduct_sub,dotProduct_comm]
  ring

theorem swapLast (a b c : Point 6) : triGram a b c = triGram a c b := by
  simp only [triGram_eq,dotProduct_comm]
  ring

def idx (i : Fin 6) : Fin 8 := Fin.castLE (by decide) i
def take (x : Point 8) : Point 6 := fun i => x (idx i)
def pad (x : Point 6) : Point 8 := fun i => if h : i.val < 6 then x ⟨i.val,h⟩ else 0
@[simp] theorem take_pad (x : Point 6) : take (pad x) = x := by
  funext i
  simp [take,pad,idx]
theorem pad_inj : Function.Injective pad := Function.LeftInverse.injective take_pad

private def coord (p : Point 6) (i : Fin 6) : Quad := X (idx i) - C (p i)
private def lin (a p : Point 6) : Quad := ∑ i, C (a i) * coord p i
private def sqDist (p : Point 6) : Quad := ∑ i, (coord p i)^2

private theorem degCoord (p : Point 6) (i : Fin 6) : (coord p i).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (by simp)
private theorem degLin (a p : Point 6) : (lin a p).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simpa using degCoord p i)
private theorem degSq (p : Point 6) : (sqDist p).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_pow _ 2).trans (by have := degCoord p i; omega)

theorem lastQuad (p q : Point 6) (v : ℝ) :
    Slice₂ (fun x => triGram p q (take x) - v) := by
  let a := q-p
  refine ⟨C (dotProduct a a) * sqDist p - (lin a p)^2 - C v, ?_, ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by simpa using degSq p)
    · exact (totalDegree_pow _ _).trans (by have := degLin a p; omega)
  · intro x
    simp [triGram_eq, sqDist, lin, coord, a, take, dotProduct, pow_two, Pi.sub_apply]

theorem extend_last (S : Set (Point 6)) (p q : Point 6) (v : ℝ)
    (h : ∀ x ∈ S, triGram p q x = v) (y : Point 8) (hy : y ∈ closure₂ (pad '' S)) :
    triGram p q (take y) = v := by
  obtain ⟨f,hf,evalf⟩ := lastQuad p q v
  apply sub_eq_zero.mp
  simp only at evalf
  rw [← evalf]
  apply hy f hf
  rintro _ ⟨x,hx,rfl⟩
  rw [evalf,take_pad,h x hx,sub_self]

end
end ThreePeaks.Lhotse
