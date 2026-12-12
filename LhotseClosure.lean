module

public import LhotseGram
public import LhotseGeometry
public import LhotseCover
public import EndpointClosure

@[expose] public section

/-! The same connected subset is used for every occurrence of a label.
Embedding by two zero coordinates lets us reuse the proved eight-variable
quadratic lemma. No projective or complex-geometric input is needed. -/
namespace ThreePeaks.Lhotse
open ThreePeaks.Proof (closure₂ quadraticComponentInput)
open MvPolynomial
open scoped Classical

def hull (S : Set (Point 6)) : Set (Point 6) := take '' closure₂ (pad '' S)

theorem piece (S : Finset (Point 6)) (size : 4375 ≤ S.card) :
    ∃ A : Set (Point 6), A.Infinite ∧ IsPreconnected A ∧ A ⊆ hull S := by
  obtain ⟨T,sub,card⟩ := Finset.exists_subset_card_eq size
  obtain ⟨U,inf,conn,inc⟩ := quadraticComponentInput (T.image pad)
    (by rw [Finset.card_image_of_injective T pad_inj,card])
  have bound (x : Point 8) (hx : x ∈ U) : x ∈ closure₂ (pad '' (S : Set (Point 6))) := by
    intro p d h
    apply inc hx p d
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    exact h _ ⟨a,sub ha,rfl⟩
  have inv (x) (hx : x ∈ U) : pad (take x) = x := by
    funext i
    by_cases hi : i.val < 6
    · simp [pad,hi,take,idx]
    · have hz := bound x hx (X i) (by simp) (by
        rintro _ ⟨p,_,rfl⟩
        simp [pad,hi])
      simpa [pad,hi] using hz.symm
  have inj : Set.InjOn take U := fun x hx y hy eq => by rw [← inv x hx, eq, inv y hy]
  exact ⟨take '' U, inf.image inj, conn.image take
    (continuous_pi (fun i => continuous_apply (idx i))).continuousOn, Set.image_mono (fun _ => bound _)⟩

private theorem extendPair (S T : Set (Point 6)) (z : Point 6) (v : ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ T, triGram z x y = v) :
    ∀ x ∈ hull S, ∀ y ∈ hull T, triGram z x y = v := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  apply extend_last T z _ v _ y hy
  intro b hb
  rw [swapLast]
  apply extend_last S z b v _ x hx
  intro a ha
  rw [swapLast]
  exact h _ ha _ hb

private theorem witness {A B C : Set (Point 6)} (v : ℝ)
    (h : ∀ x y z, x ∈ A → y ∈ B → z ∈ C → triGram x y z = v)
    (hc : C.Nonempty) :
    ∃ z : Point 6, ∀ x ∈ hull A, ∀ y ∈ hull B, triGram z x y = v := by
  obtain ⟨z,hz⟩ := hc
  refine ⟨z,extendPair A B z v ?_⟩
  intro x hx y hy
  rw [swapBase,swapLast]
  exact h x y z hx hy hz

/-- The same sets are shared globally, while the level is constant only within each edge. -/
theorem uncovered_levels (F : Pattern) (S : Fin F.m → Finset (Point 6))
    (size : ∀ i, 4375 ≤ (S i).card)
    (box : ∀ e, ∃ v : ℝ, 0 < v ∧ ∀ x y z,
      x ∈ S (F.vertex e 0) → y ∈ S (F.vertex e 1) → z ∈ S (F.vertex e 2) →
        triGram x y z = v) : F.noClique := by
  rintro ⟨c,adj⟩
  choose A inf conn inc using fun i => piece (S i) (size i)
  apply no_four_levels (fun i => A (c i)) (fun _ => ⟨inf _,conn _⟩)
  intro i j ne
  obtain ⟨e,⟨a,ha⟩,⟨b,hb⟩⟩ := adj i j ne
  obtain ⟨v,hv,edge⟩ := box e
  refine ⟨v,hv,?_⟩
  have ab : a ≠ b := fun eq => ne (c.injective (ha.symm.trans ((congrArg _ eq).trans hb)))
  let D := fun k => (↑(S (F.vertex e k)) : Set (Point 6))
  have pos (k) : (D k).Nonempty := Finset.coe_nonempty.mpr
    (Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4375) (size _)))
  have H (x y z) (hx : x ∈ D 0) (hy : y ∈ D 1) (hz : z ∈ D 2) :
      triGram x y z = v := edge x y z hx hy hz
  suffices q : ∃ z : Point 6, ∀ x ∈ hull (D a), ∀ y ∈ hull (D b), triGram z x y = v by
    obtain ⟨z,h⟩ := q
    rw [← ha, ← hb]
    exact ⟨z,fun x hx y hy => h x (inc _ hx) y (inc _ hy)⟩
  fin_cases a <;> fin_cases b <;> try contradiction
  · exact witness v H (pos 2)
  · apply witness v _ (pos 1)
    intro x y z hx hy hz
    rw [swapLast]; exact H x z y hx hz hy
  · apply witness v _ (pos 2)
    intro x y z hx hy hz
    rw [swapBase]; exact H y x z hy hx hz
  · apply witness v _ (pos 0)
    intro x y z hx hy hz
    rw [swapLast,swapBase]; exact H z x y hz hx hy
  · apply witness v _ (pos 1)
    intro x y z hx hy hz
    rw [swapBase,swapLast]; exact H y z x hy hz hx
  · apply witness v _ (pos 0)
    intro x y z hx hy hz
    rw [swapBase,swapLast,swapBase]; exact H z y x hz hy hx

theorem uncovered (F : Pattern) (S : Fin F.m → Finset (Point 6)) (v : ℝ) (hv : 0 < v)
    (size : ∀ i, 4375 ≤ (S i).card) (box : F.box (fun i => ↑(S i)) v) : F.noClique := by
  exact uncovered_levels F S size (fun e => ⟨v,hv,box e⟩)

end ThreePeaks.Lhotse
