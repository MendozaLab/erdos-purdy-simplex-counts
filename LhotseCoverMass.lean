module

public import Mathlib

@[expose] public section

/-! Integer-weight compression for a simple family of unordered triples.
Splitting the weight of an uncovered pair is an affine operation on the
triple count, so one of the two extreme assignments can only improve it. -/
namespace ThreePeaks.Lhotse.Compression
open Finset
open scoped Classical
variable {m : ℕ}

/-- Three-variable AM-GM in a polynomial form. -/
theorem triple_bound (a b c : ℕ) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      27*(x*y*z) ≤ (x+y+z)^3 := by
    have h : 0 ≤ (x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2) +
        6*(x*(y-z)^2+y*(z-x)^2+z*(x-y)^2) := by positivity
    linarith
  exact_mod_cast aux a b c (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

def shift (w : Fin m → ℕ) (i j x : Fin m) : ℕ :=
  if x = i then w i + w j else if x = j then 0 else w x

def support (w : Fin m → ℕ) := univ.filter (fun i => 0 < w i)

theorem mem_support {w : Fin m → ℕ} {i : Fin m} : i ∈ support w ↔ 0 < w i :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem sum_shift (w : Fin m → ℕ) (i j : Fin m) (ne : i ≠ j) :
    ∑ x, shift w i j x = ∑ x, w x := by
  have h (x : Fin m) : shift w i j x + (if x=j then w j else 0) =
      w x + (if x=i then w j else 0) := by
    by_cases eq : x=i
    · subst x; simp [shift,ne]
    by_cases eq' : x=j
    · subst x; simp [shift,ne.symm]
    simp [shift,eq,eq']
  have hs := sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun x _ => h x)
  simpa [sum_add_distrib] using hs

theorem shrink (w : Fin m → ℕ) (i j : Fin m) (hi : i ∈ support w) (hj : j ∈ support w)
    (ne : i ≠ j) : (support (shift w i j)).card < (support w).card := by
  apply card_lt_card
  constructor
  · intro x hx
    by_cases eq : x=i
    · rwa [eq]
    by_cases eq' : x=j
    · rw [mem_support,shift,ite_eq_right eq,ite_eq_left eq'] at hx
      exact (lt_irrefl _ hx).elim
    rwa [mem_support,shift,ite_eq_right eq,ite_eq_right eq',← mem_support] at hx
  · intro h
    have := h hj
    rw [mem_support,shift,ite_eq_right ne.symm,ite_eq_left rfl] at this
    exact lt_irrefl _ this

def weight (w : Fin m → ℕ) (t : Fin 3 ↪ Fin m) := w (t 0) * w (t 1) * w (t 2)

/-- The identity for one edge uses no division and handles all zero weights. -/
theorem edge_affine (w : Fin m → ℕ) (i j : Fin m) (t : Fin 3 ↪ Fin m)
    (absent : ¬(i ∈ Set.range t ∧ j ∈ Set.range t)) :
    w i * weight (shift w i j) t + w j * weight (shift w j i) t =
      (w i+w j)*weight w t := by
  have distinct (a b : Fin 3) (ab : a ≠ b) : t a ≠ t b := t.injective.ne ab
  have one (a b : Fin m) (avoid : a ∉ Set.range t) :
      w b * weight (shift w b a) t + w a * weight (shift w a b) t =
        (w b+w a)*weight w t := by
    have ua (l : Fin 3) : t l ≠ a := fun h => avoid ⟨l,h⟩
    have d01 := distinct 0 1 (by decide)
    have d02 := distinct 0 2 (by decide)
    have d12 := distinct 1 2 (by decide)
    by_cases h₀ : t 0 = b
    · subst b
      simp only [weight,shift,ite_eq_left, ite_eq_right (ua _), ite_eq_right d01.symm, ite_eq_right d02.symm]
      ring
    by_cases h₁ : t 1 = b
    · subst b
      simp only [weight,shift,ite_eq_left,ite_eq_right (ua _),ite_eq_right d01,ite_eq_right d12.symm]
      ring
    by_cases h₂ : t 2 = b
    · subst b
      simp only [weight,shift,ite_eq_left,ite_eq_right (ua _),ite_eq_right d02,ite_eq_right d12]
      ring
    simp only [weight,shift,ite_eq_right (ua _),ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂]
    ring
  by_cases h : j ∈ Set.range t
  · rw [add_comm,add_comm (w i)]
    exact one i j (fun h' => absent ⟨h',h⟩)
  exact one j i h

end ThreePeaks.Lhotse.Compression
