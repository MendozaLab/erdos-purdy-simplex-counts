module

public import CoverFiber

@[expose] public section

/-! Counting unordered tetrahedra by four successive fiber estimates.
A point is assigned a single label, even in an overlap. -/
namespace ThreePeaks.Proof.Cover
noncomputable section
open scoped Classical
open Finset

def bit (H : Prop) : ℝ := if H then 1 else 0

abbrev Pred₄ (α : Type) := α → α → α → α → Prop

def count₄ {α : Type} (P : Finset α) (g : Pred₄ α) : ℝ :=
  ∑ x ∈ P, ∑ y ∈ P, ∑ z ∈ P, ∑ w ∈ P, bit (g x y z w)

def rot {α : Type} (g : Pred₄ α) : Pred₄ α := fun y z w x => g x y z w

lemma rotate {α : Type} (P : Finset α) (g : Pred₄ α) :
    count₄ P g = count₄ P (rot g) := by
  unfold count₄ rot
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [Finset.sum_comm]

variable {k : ℕ} (E : Fin k → Ellipse) (P : Finset Pt) (c : Pt → Fin k)
    (cov : ∀ x ∈ P, (E (c x)).contains x)

include cov in
lemma fiberSum {α : Type} (H : α → Prop) (f : α → Pt → ℝ)
    (sq : ∀ a, Slice₂ (f a)) :
    (∑ x ∈ P, bit (∀ a, H a → f a x = 0)) ≤
      (∑ x ∈ P, bit (∀ y, (E (c x)).contains y → ∀ a, H a → f a y = 0)) + 4*k := by
  have idx : ∀ x ∈ P, c x ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to idx, ← sum_fiberwise_of_maps_to idx
    (fun x => bit (∀ y, (E (c x)).contains y → ∀ a, H a → f a y = 0))]
  have const : (4:ℝ)*k = ∑ _i : Fin k, (4:ℝ) := by simp; ring
  rw [const, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases full : ∀ y, (E i).contains y → ∀ a, H a → f a y = 0
  · refine le_trans ?_ (le_add_of_nonneg_right (by norm_num))
    refine Finset.sum_le_sum (fun x hx => ?_)
    rw [(mem_filter.mp hx).2]
    unfold bit
    rw [ite_eq_left full]
    split <;> norm_num
  · push Not at full
    obtain ⟨y,hy,a,ha,bad⟩ := full
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by
      unfold bit; split <;> norm_num))
    let S := (P.filter fun x => c x=i).filter (fun x => ∀ a, H a → f a x=0)
    have bound : S.card ≤ 4 := by
      apply fiber_le (E i) (f a) (sq a) (fun h => bad (h y hy))
      intro x hx
      obtain ⟨h₀,h₁⟩ := mem_filter.mp hx
      obtain ⟨h₂,h₃⟩ := mem_filter.mp h₀
      exact ⟨h₃ ▸ cov x h₂, h₁ a ha⟩
    simpa [bit, ← Finset.sum_filter, S] using (show (S.card:ℝ) ≤ 4 by exact_mod_cast bound)

include cov in
private lemma step (g : Pred₄ Pt) (simple : ∀ y z w,
    ∃ (α : Type) (H : α → Prop) (f : α → Pt → ℝ),
      (∀ a, Slice₂ (f a)) ∧ ∀ x, (g x y z w ↔ ∀ a, H a → f a x = 0)) :
    count₄ P g ≤ count₄ P (fun y z w x => ∀ a, (E (c x)).contains a → g a y z w)
      + 4*k*(P.card:ℝ)^3 := by
  rw [rotate]
  have const : (4:ℝ)*k*(P.card:ℝ)^3 =
      ∑ _y ∈ P, ∑ _z ∈ P, ∑ _w ∈ P, (4:ℝ)*k := by simp; ring
  rw [const]
  unfold count₄ rot
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
  obtain ⟨α,H,f,sq,eq⟩ := simple y z w
  simp only [eq]
  exact fiberSum E P c cov H f sq

def Full (v : ℝ) : Pred₄ (Fin k) := fun i j l m =>
  ∀ a, (E i).contains a → ∀ b, (E j).contains b →
    ∀ d, (E l).contains d → ∀ e, (E m).contains e → tetraGram a b d e=v

include cov in
theorem grid (v : ℝ) :
    count₄ P (fun x y z w => tetraGram x y z w = v) ≤
      count₄ P (fun x y z w => Full E v (c x) (c y) (c z) (c w)) +
        16*k*(P.card:ℝ)^3 := by
  let g₀ : Pred₄ Pt := fun x y z w => tetraGram x y z w = v
  let g₁ : Pred₄ Pt := fun y z w x => ∀ a, (E (c x)).contains a → g₀ a y z w
  let g₂ : Pred₄ Pt := fun z w x y => ∀ b, (E (c y)).contains b → g₁ b z w x
  let g₃ : Pred₄ Pt := fun w x y z => ∀ d, (E (c z)).contains d → g₂ d w x y
  let g₄ : Pred₄ Pt := fun x y z w => ∀ e, (E (c w)).contains e → g₃ e x y z
  have h₁ := step E P c cov g₀ fun y z w =>
    ⟨Unit, fun _ => True, fun _ x => tetraGram x y z w - v,
      fun _ => (gram_separate v).1 y z w, by simp [g₀,sub_eq_zero]⟩
  have h₂ := step E P c cov g₁ fun z w x =>
    ⟨Pt, (E (c x)).contains, fun a y => tetraGram a y z w - v,
      fun a => (gram_separate v).2.1 a z w, by simp [g₁,g₀,sub_eq_zero]⟩
  have h₃ := step E P c cov g₂ fun w x y =>
    ⟨Pt × Pt, fun p => (E (c y)).contains p.1 ∧ (E (c x)).contains p.2,
      fun p z => tetraGram p.2 p.1 z w - v, fun p => (gram_separate v).2.2.1 p.2 p.1 w,
      by simp only [g₂,g₁,g₀,sub_eq_zero,Prod.forall]; grind⟩
  have h₄ := step E P c cov g₃ fun x y z =>
    ⟨Pt × Pt × Pt, fun p => (E (c z)).contains p.1 ∧ (E (c y)).contains p.2.1 ∧ (E (c x)).contains p.2.2,
      fun p w => tetraGram p.2.2 p.2.1 p.1 w - v, fun p => (gram_separate v).2.2.2 p.2.2 p.2.1 p.1,
      by simp only [g₃,g₂,g₁,g₀,sub_eq_zero,Prod.forall]; grind⟩
  have eq : (fun x y z w => Full E v (c x) (c y) (c z) (c w)) = g₄ := by
    funext x y z w
    exact propext ⟨fun h e he d hd b hb a ha => h a ha b hb d hd e he,
      fun h a ha b hb d hd e he => h e he d hd b hb a ha⟩
  rw [eq]
  change count₄ P g₀ ≤ count₄ P g₄ + _
  change count₄ P g₀ ≤ count₄ P g₁ + _ at h₁
  change count₄ P g₁ ≤ count₄ P g₂ + _ at h₂
  change count₄ P g₂ ≤ count₄ P g₃ + _ at h₃
  change count₄ P g₃ ≤ count₄ P g₄ + _ at h₄
  linarith
end
end ThreePeaks.Proof.Cover
