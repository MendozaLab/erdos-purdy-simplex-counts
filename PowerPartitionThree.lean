module

public import PowerPartitionRank

@[expose] public section

/-! Three distinct points impose independent conditions on quadratics.
Products of two linear factors separate one point from the other two. -/
namespace ThreePeaks.Power
open MvPolynomial Finset
open scoped Classical
noncomputable section

variable {d : ℕ} {P : Finset (Point d)}

private theorem rank_zero_cut (B : Finset ↥P) (q : MvPolynomial (Fin d) ℝ)
    (deg : q.totalDegree ≤ 2) (x : ↥P) (hx : x ∈ B) (nz : eval x.val q ≠ 0) :
    quadRank (B.filter fun y => eval y.val q = 0) < quadRank B := by
  have closed : ClosedQuad (fun y => eval y q = 0) :=
    fun _ h => ⟨q,deg,fun _ hy => hy,h⟩
  have cut := quadRank_drop B _ closed ⟨x,hx,nz⟩
  convert cut using 2

theorem quadRank_three (B : Finset ↥P) (many : 3 ≤ B.card) : 3 ≤ quadRank B := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp many
  have diff (a b : ↥P) (ne : a ≠ b) : ∃ i, a.val i ≠ b.val i :=
    Function.ne_iff.mp (fun h => ne (Subtype.ext h))
  obtain ⟨i,hi⟩ := diff z x xz.symm
  obtain ⟨j,hj⟩ := diff z y yz.symm
  obtain ⟨k,hk⟩ := diff y x xy.symm
  let f (u : Fin d) (a : ↥P) : MvPolynomial (Fin d) ℝ := X u - C (a.val u)
  have deg (u a) : (f u a).totalDegree ≤ 1 := (totalDegree_sub ..).trans (by simp)
  let q := f i x * f j y
  let A := B.filter fun u => eval u.val q = 0
  have ab : quadRank A < quadRank B := rank_zero_cut B q
    ((totalDegree_mul ..).trans (Nat.add_le_add (deg i x) (deg j y))) z hz
    (by simp [q,f,sub_ne_zero.mpr hi,sub_ne_zero.mpr hj])
  have xa : x ∈ A := mem_filter.mpr ⟨hx,by simp [q,f]⟩
  have ya : y ∈ A := mem_filter.mpr ⟨hy,by simp [q,f]⟩
  let D := A.filter fun u => eval u.val (f k x) = 0
  have da : quadRank D < quadRank A :=
    rank_zero_cut A (f k x) ((deg k x).trans (by decide)) y ya (by simp [f,sub_ne_zero.mpr hk])
  have xd : x ∈ D := mem_filter.mpr ⟨xa,by simp [f]⟩
  have low := rank_zero_cut D 1 (by simp) x xd (by simp)
  omega

end
end ThreePeaks.Power
