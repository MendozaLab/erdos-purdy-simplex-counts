module

public import ThreePeaks

@[expose] public section

/-! A pattern of unordered triangles at one positive Gram level. -/
namespace ThreePeaks.Lhotse
noncomputable section

def triGram (x y z : Point 6) : ℝ := gramValue x ![y,z]

structure Pattern where
  m : ℕ
  b : ℕ
  vertex : Fin b → Fin 3 ↪ Fin m
  occupied : ∀ i, ∃ e j, vertex e j = i
  unique : ∀ e f, Set.range (vertex e) = Set.range (vertex f) → e = f

def Pattern.box (F : Pattern) (S : Fin F.m → Set (Point 6)) (v : ℝ) : Prop :=
  ∀ e x y z, x ∈ S (F.vertex e 0) → y ∈ S (F.vertex e 1) →
    z ∈ S (F.vertex e 2) → triGram x y z = v

def Pattern.adj (F : Pattern) (i j : Fin F.m) : Prop :=
  ∃ e, i ∈ Set.range (F.vertex e) ∧ j ∈ Set.range (F.vertex e)

def Pattern.noClique (F : Pattern) : Prop :=
  ¬ ∃ c : Fin 4 ↪ Fin F.m, ∀ i j, i ≠ j → F.adj (c i) (c j)

def NoFour : Prop :=
  ∀ U : Fin 4 → Set (Point 6), (∀ i, (U i).Infinite ∧ IsPreconnected (U i)) →
    ∀ v : ℝ, 0 < v →
    (∀ i j, i ≠ j → ∃ z : Point 6, ∀ x ∈ U i, ∀ y ∈ U j, triGram z x y = v) → False

def DenseAt (t : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset (Point 6), N ≤ P.card →
    ∀ v : ℝ, 0 < v → (1/27 + ε)*(P.card:ℝ)^3 < simplexCount 2 P v →
    ∃ (F : Pattern) (S : Fin F.m → Finset (Point 6)), (∀ i, S i ⊆ P) ∧
      (∀ i, (S i).card = t) ∧ (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      F.box (fun i => ↑(S i)) v ∧ F.m^3 < 27*F.b

end
end ThreePeaks.Lhotse
