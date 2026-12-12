module

public import CoverPerm

@[expose] public section

/-! Discrete endpoint compression. A label move is made simultaneously on every
point of a class. The link comparison is invariant under the intermediate
moves of the other three positions when the pair is uncovered. -/
namespace ThreePeaks.Proof.Cover
noncomputable section
open scoped Classical
open Finset

variable {k : ℕ} (E : Fin k → Ellipse) (v : ℝ) (P : Finset Pt)

def PairCovered (S : Finset (Fin k)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ r ∈ S, ∃ s ∈ S, Full E v i j r s

def mass (f g h l : Pt → Fin k) :=
  count₄ P fun x y z w => Full E v (f x) (g y) (h z) (l w)

private lemma mass_rot (f g h l : Pt → Fin k) :
    mass E v P f g h l = mass E v P g h l f := by
  unfold mass
  rw [rotate]
  have eq : (rot fun x y z w => Full E v (f x) (g y) (h z) (l w)) =
      (fun y z w x => Full E v (g y) (h z) (l w) (f x)) := by
    funext y z w x
    exact propext ⟨fun hh => hh.roll, fun hh => hh.roll.roll.roll⟩
  rw [eq]

private def link (g h l : Pt → Fin k) (i : Fin k) :=
  ∑ y ∈ P, ∑ z ∈ P, ∑ w ∈ P, bit (Full E v i (g y) (h z) (l w))

private def move (f : Pt → Fin k) (a b : Fin k) (x : Pt) :=
  if f x=b then a else f x

private lemma improve (hv : 0<v) (f : Pt → Fin k) (a b : Fin k)
    (absent : ∀ x ∈ P, ∀ y ∈ P, ¬ Full E v a b (f x) (f y))
    (ha : a ∈ P.image f)
    (win : link E v P f f f b ≤ link E v P f f f a) :
    mass E v P f f f f ≤ mass E v P (move f a b) (move f a b) (move f a b) (move f a b) := by
  let m := move f a b
  have mem (g : Pt → Fin k) (hg : g=f ∨ g=m) (x : Pt) (hx : x ∈ P) :
      ∃ y ∈ P, f y = g x := by
    rcases hg with rfl|rfl
    · exact ⟨x,hx,rfl⟩
    · unfold m move
      split
      · exact mem_image.mp ha
      · exact ⟨x,hx,rfl⟩
  have forbidden (i j : Fin k) (hi : i=a ∨ i=b) (hj : j=a ∨ j=b)
      (g h : Pt → Fin k) (hg : g=f ∨ g=m) (hh : h=f ∨ h=m)
      (x y : Pt) (hx : x ∈ P) (hy : y ∈ P) : ¬ Full E v i j (g x) (h y) := by
    intro edge
    obtain ⟨x',hx',eqx⟩ := mem g hg x hx
    obtain ⟨y',hy',eqy⟩ := mem h hh y hy
    rw [← eqx,← eqy] at edge
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact edge.ne hv rfl
    · exact absent _ hx' _ hy' edge
    · exact absent _ hx' _ hy' edge.swap₁
    · exact edge.ne hv rfl
  have stable (g : Pt → Fin k) (hg : g=f ∨ g=m) (x : Pt) (hx : f x=b) :
      g x=a ∨ g x=b := by
    rcases hg with rfl|rfl
    · exact .inr hx
    · exact .inl (by simp [m,move,hx])
  have unchanged (g : Pt → Fin k) (hg : g=f ∨ g=m) (x : Pt) (hx : f x≠b) :
      g x=f x := by rcases hg with rfl|rfl <;> simp [m,move,hx]
  have keep (g h l : Pt → Fin k) (hg : g=f ∨ g=m) (hh : h=f ∨ h=m) (hl : l=f ∨ l=m)
      (i : Fin k) (hi : i=a ∨ i=b) : link E v P g h l i = link E v P f f f i := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
    apply congrArg bit
    by_cases bx : f x=b
    · exact propext (iff_of_false (forbidden i _ hi (stable g hg _ bx) h l hh hl _ _ hy hz)
        (forbidden i _ hi (.inr bx) f f (.inl rfl) (.inl rfl) _ _ hy hz))
    by_cases by' : f y=b
    · exact propext (iff_of_false (fun e => forbidden i _ hi (stable h hh _ by') g l hg hl _ _ hx hz e.swap₂)
        (fun e => forbidden i _ hi (.inr by') f f (.inl rfl) (.inl rfl) _ _ hx hz e.swap₂))
    by_cases bz : f z=b
    · exact propext (iff_of_false (fun e => forbidden i _ hi (stable l hl _ bz) g h hg hh _ _ hx hy e.swap₃.swap₂)
        (fun e => forbidden i _ hi (.inr bz) f f (.inl rfl) (.inl rfl) _ _ hx hy e.swap₃.swap₂))
    rw [unchanged g hg _ bx,unchanged h hh _ by',unchanged l hl _ bz]
  have advance (g h l : Pt → Fin k) (hg : g=f ∨ g=m) (hh : h=f ∨ h=m) (hl : l=f ∨ l=m) :
      mass E v P f g h l ≤ mass E v P g h l m := by
    rw [← mass_rot E v P m g h l]
    refine sum_le_sum fun x _ => ?_
    change link E v P g h l (f x) ≤ link E v P g h l (m x)
    by_cases bx : f x=b
    · have ma : m x=a := by simp [m,move,bx]
      rw [bx,ma,keep _ _ _ hg hh hl b (.inr rfl),keep _ _ _ hg hh hl a (.inl rfl)]
      exact win
    · exact le_of_eq (by rw [unchanged m (.inr rfl) _ bx])
  exact (advance f f f (.inl rfl) (.inl rfl) (.inl rfl)).trans
    ((advance f f m (.inl rfl) (.inl rfl) (.inr rfl)).trans
      ((advance f m m (.inl rfl) (.inr rfl) (.inr rfl)).trans
        (advance m m m (.inr rfl) (.inr rfl) (.inr rfl))))

private lemma drop_card (f : Pt → Fin k) (a b : Fin k) (ha : a ∈ P.image f)
    (hb : b ∈ P.image f) (ne : a ≠ b) :
    (P.image (move f a b)).card < (P.image f).card := by
  apply card_lt_card
  constructor
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    unfold move
    split
    · exact ha
    · exact mem_image_of_mem _ hx
  · intro h
    obtain ⟨x,_,eq⟩ := mem_image.mp (h hb)
    unfold move at eq
    split at eq <;> contradiction

/-- Finite endpoint moves suffice. No compactness or real maximizer is needed. -/
theorem compressed (hv : 0<v) (f : Pt → Fin k) :
    ∃ g, PairCovered E v (P.image g) ∧ mass E v P f f f f ≤ mass E v P g g g g := by
  generalize hn : (P.image f).card = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases h : PairCovered E v (P.image f)
    · exact ⟨f,h,le_rfl⟩
    unfold PairCovered at h
    push Not at h
    obtain ⟨a,ha,b,hb,ne,absent⟩ := h
    have reach (i j : Fin k) (hi : i ∈ P.image f) (hj : j ∈ P.image f) (neq : i ≠ j)
        (miss : ∀ x ∈ P, ∀ y ∈ P, ¬ Full E v i j (f x) (f y))
        (win : link E v P f f f j ≤ link E v P f f f i) :
        ∃ g, PairCovered E v (P.image g) ∧ mass E v P f f f f ≤ mass E v P g g g g := by
      obtain ⟨g,hg,le⟩ := ih _ ((drop_card P f _ _ hi hj neq).trans_eq hn) (move f i j) rfl
      exact ⟨g,hg,(improve E v P hv f i j miss hi win).trans le⟩
    rcases le_total (link E v P f f f b) (link E v P f f f a) with win|win
    · exact reach _ _ ha hb ne (fun x hx y hy =>
        absent _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy)) win
    · exact reach _ _ hb ha ne.symm (fun x hx y hy edge =>
        absent _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy) edge.swap₁) win
end
end ThreePeaks.Proof.Cover
