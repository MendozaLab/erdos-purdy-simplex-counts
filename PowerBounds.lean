module

public import LhotseSharp
public import ThirdPeakSharp
public import PowerBase

@[expose] public section

namespace ThreePeaks.Power
open ThreePeaks.Proof

theorem pattern_bound8 (F : Pattern) (S : Fin F.m → Finset (Point 8)) (v : ℝ) (hv : 0 < v)
    (size : ∀ i, 4375 ≤ (S i).card) (box : F.box (fun i => ↑(S i)) v) : 256*F.b ≤ F.m^4 := by
  choose T sub sz using fun i => Finset.exists_subset_card_eq (size i)
  choose A inf conn cl using fun i => quadraticComponentInput (T i) (sz i)
  have sub' (i) : A i ⊆ closure₂ ↑(S i) := by
    intro x hx p d h
    exact cl i hx p d (fun y hy => h y (sub i hy))
  have extended := F.extendBox box sub'
  have each (i : Fin F.m) : ∃ ell : Ellipse, ∀ x ∈ A i, ell.contains x := by
    obtain ⟨e,j,rfl⟩ := F.occupied i
    exact connectedEllipseInput (fun a => A (F.vertex e a)) (fun a => ⟨inf _,conn _⟩)
      v hv (extended e) j
  choose ell cover using each
  let L := 171*F.m^4+1
  obtain ⟨Q,cov,card,count⟩ := F.resample A v inf extended ell cover L
  have e := Cover.ellipse_cover_bound _ ell Q cov v hv
  rw [card,Nat.cast_mul] at e
  have c : (F.b : ℝ)*L^4 ≤ simplexCount 3 Q v := by exact_mod_cast count
  exact resampling_rounding _ _ L (Nat.lt_succ_self _) (c.trans e)

end ThreePeaks.Power
