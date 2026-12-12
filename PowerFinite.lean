module

public import PowerBounds
public import PowerPartition
public import PowerPattern
public import PowerRate
public import PowerScarce
public import PowerSlices

@[expose] public section

/-! Explicit remainders for the original unordered simplex counts. -/
namespace ThreePeaks.Power
open Finset
open scoped Classical

theorem combine {d r : ℕ} (P : Finset (Point d)) (c K : ℕ)
    (S : ↥P → Finset (Point d)) (sparse : Sparse P S K)
    (R : (Fin r → Point d) → Prop)
    (slice : ∀ x i, ClosedQuad (fun p => R (Function.update x i p)))
    (A : Finset (Fin r → ↥P)) (hit : ∀ x ∈ A, R (fun i => (x i).val))
    (good : ∀ B ⊆ A, (∀ x ∈ B, Full S R x) → c*B.card ≤ P.card^r) :
    c*K*A.card ≤ (K + c*(2*r))*P.card^r := by
  let B := A.filter (Full S R)
  let C := A.filter (fun x => ¬Full S R x)
  have eq : B.card + C.card = A.card := card_filter_add_card_filter_not _
  have h₁ := good B (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
  have sub : C ⊆ univ.filter (fun x : Fin r → ↥P =>
      R (fun i => (x i).val) ∧ ¬Full S R x) := by
    intro x hx
    obtain ⟨ha,hc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,hit x ha,hc⟩
  have h₂ := (Nat.mul_le_mul_left K (card_le_card sub)).trans
    (scarce_boxes d r K P S sparse R slice)
  rw [← eq]
  calc
    _ = K*(c*B.card) + c*(K*C.card) := by ring
    _ ≤ K*P.card^r + c*(2*r*P.card^r) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
    _ = _ := by ring

theorem finite6 (P : Finset (Point 6)) (v : ℝ) (hv : 0 < v)
    (K : ℕ) (hk : 0 < K) (hn : 4375*K^26 ≤ P.card) :
    27*K*simplexCount 2 P v ≤ (K + 27*(2*3))*P.card^3 := by
  obtain ⟨S,sz,sparse⟩ := partition_sharp 6 4375 K P (by decide) hk (by rw [dim6]; exact hn)
  obtain ⟨A,ca,h,u⟩ := Lhotse.Density.encode 2 P v
  rw [← ca]
  refine combine (r := 3) P 27 K S sparse
    (fun y => Lhotse.triGram (y 0) (y 1) (y 2) = v) (slices6 v) A ?_ ?_
  · intro x hx
    have e : ![(x 1).val,(x 2).val] = (fun i : Fin 2 => (x i.succ).val) := by
      funext i
      fin_cases i <;> rfl
    rw [Lhotse.triGram,e]
    exact (h x hx).2
  · intro B sub full
    exact good_bound6 Lhotse.pattern_bound6 P S v hv sz B
      (fun x hx => (h x (sub hx)).1) (fun x hx y hy => u x (sub hx) y (sub hy)) full

theorem finite8 (P : Finset (Point 8)) (v : ℝ) (hv : 0 < v)
    (K : ℕ) (hk : 0 < K) (hn : 4375*K^43 ≤ P.card) :
    256*K*simplexCount 3 P v ≤ (K + 256*(2*4))*P.card^4 := by
  have dim8 : dim 8 = 45 := Proof.quad_finrank
  obtain ⟨S,sz,sparse⟩ := partition_sharp 8 4375 K P (by decide) hk (by rw [dim8]; exact hn)
  obtain ⟨A,ca,h,u⟩ := Proof.Dense.encode P v
  rw [← ca]
  refine combine (r := 4) P 256 K S sparse
    (fun y => Proof.tetraGram (y 0) (y 1) (y 2) (y 3) = v) (slices8 v) A
    (fun x hx => (h x hx).2) ?_
  intro B sub full
  exact good_bound8 pattern_bound8 P S v hv sz B
    (fun x hx => (h x (sub hx)).1) (fun x hx y hy => u x (sub hx) y (sub hy)) full

theorem power6 (P : Finset (Point 6)) (v : ℝ) (hv : 0 < v) (hn : 4375 ≤ P.card) :
    (simplexCount 2 P v : ℝ) ≤ (1/27)*(P.card:ℝ)^3 + 24*(P.card:ℝ)^((3:ℝ)-1/26) := by
  simpa only [Nat.cast_ofNat, show 8*(3:ℝ)=24 by norm_num] using
    rate P.card 27 3 26 _ (by decide) (by decide) (by decide) hn (finite6 P v hv)

theorem power8 (P : Finset (Point 8)) (v : ℝ) (hv : 0 < v) (hn : 4375 ≤ P.card) :
    (simplexCount 3 P v : ℝ) ≤ (1/256)*(P.card:ℝ)^4 + 32*(P.card:ℝ)^((4:ℝ)-1/43) := by
  simpa only [Nat.cast_ofNat, show 8*(4:ℝ)=32 by norm_num] using
    rate P.card 256 4 43 _ (by decide) (by decide) (by decide) hn (finite8 P v hv)

end ThreePeaks.Power
