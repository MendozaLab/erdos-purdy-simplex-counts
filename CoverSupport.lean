module

public import CoverWeights
public import ComponentGeometry
public import ArcFive

@[expose] public section

/-! Elimination of pair-covered supports on five or more labels. -/
namespace ThreePeaks.Proof.Cover
noncomputable section
open scoped Classical
open Finset

variable {k : ℕ} {E : Fin k → Ellipse} {v : ℝ}

private lemma exchange {a b c d i j r s : Fin k} (h : Full E v a b c d)
    (mem : ∀ t ∈ [i,j,r,s], t ∈ [a,b,c,d]) (nd : [i,j,r,s].Nodup) :
    Full E v i j r s := by
  have first : ∃ u w y, Full E v i u w y ∧ ∀ t ∈ [j,r,s], t ∈ [u,w,y] := by
    have hi := mem i (by simp)
    simp at hi nd
    rcases hi with h'|h'|h'|h' <;> subst i
    · exact ⟨_,_,_,h,by intro t ht; have := mem t (by simp_all); grind⟩
    · exact ⟨_,_,_,h.swap₁,by intro t ht; have := mem t (by simp_all); grind⟩
    · exact ⟨_,_,_,h.swap₂.swap₁,by intro t ht; have := mem t (by simp_all); grind⟩
    · exact ⟨_,_,_,h.swap₃.swap₂.swap₁,by intro t ht; have := mem t (by simp_all); grind⟩
  obtain ⟨u,w,y,h',mem'⟩ := first
  have second : ∃ x z, Full E v i j x z ∧ ∀ t ∈ [r,s], t ∈ [x,z] := by
    have hj := mem' j (by simp)
    simp at hj nd
    rcases hj with hj|hj|hj <;> subst j
    · exact ⟨_,_,h',by intro t ht; have := mem' t (by simp_all); grind⟩
    · exact ⟨_,_,h'.swap₂,by intro t ht; have := mem' t (by simp_all); grind⟩
    · exact ⟨_,_,h'.swap₃.swap₂,by intro t ht; have := mem' t (by simp_all); grind⟩
  obtain ⟨x,z,h'',mem''⟩ := second
  have hr := mem'' r (by simp)
  have hs := mem'' s (by simp)
  simp at hr hs nd
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
  · grind
  · exact h''
  · exact h''.swap₃
  · grind

/-- The obstruction is needed only for these three four-sets. -/
def Cap : Prop :=
  ∀ (D : Fin 5 → Ellipse) (w : ℝ), 0 < w →
    (∀ i j r s, anchored i j r s → Full D w i j r s) → False

private lemma anchor_cases : ∀ i j r s : Fin 5, anchored i j r s →
    (∀ t ∈ [i,j,r,s], t ∈ [(0:Fin 5),1,2,3]) ∨
    (∀ t ∈ [i,j,r,s], t ∈ [(0:Fin 5),1,2,4]) ∨
    (∀ t ∈ [i,j,r,s], t ∈ [(0:Fin 5),1,3,4]) := by decide

private lemma fan (cap : Cap) (hv : 0<v) {a b x y z : Fin k}
    (xy : Full E v a b x y) (xz : Full E v a b x z) (yz : Full E v a b y z) : False := by
  let D : Fin 5 → Ellipse := ![E a,E b,E x,E y,E z]
  have hxy : Full D v 0 1 2 3 := xy.change rfl rfl rfl rfl
  have hxz : Full D v 0 1 2 4 := xz.change rfl rfl rfl rfl
  have hyz : Full D v 0 1 3 4 := yz.change rfl rfl rfl rfl
  apply cap D v hv
  intro i j r s h
  rcases anchor_cases i j r s h with mem|mem|mem
  · exact exchange hxy mem h.1
  · exact exchange hxz mem h.1
  · exact exchange hyz mem h.1

/-- On five labels, pair coverage forces edges with at least three distinct omissions. -/
private lemma five (cap : Cap) (hv : 0<v) (S : Finset (Fin k)) (hS : S.card=5)
    (pc : PairCovered E v S) : False := by
  let omitted (x : Fin k) := ∀ a ∈ S.erase x, ∀ b ∈ S.erase x, ∀ c ∈ S.erase x,
    ∀ d ∈ S.erase x, [a,b,c,d].Nodup → Full E v a b c d
  have miss (i j : Fin k) (hi : i ∈ S) (hj : j ∈ S) (ij : i≠j) :
      ∃ x ∈ S, x≠i ∧ x≠j ∧ omitted x := by
    obtain ⟨r,hr,s,hs,edge⟩ := pc i hi j hj ij
    let T : Finset (Fin k) := {i,j,r,s}
    have nd := edge.nodup hv
    simp at nd
    have siz : T.card = 4 := card_eq_four.mpr
      ⟨i,j,r,s,ij,nd.1.2.1,nd.1.2.2,nd.2.1.1,nd.2.1.2,nd.2.2,rfl⟩
    obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card (show T.card<S.card by omega)
    have eq : T=S.erase x := eq_of_subset_of_card_le
      (by intro t ht; rw [mem_erase]; constructor
          · exact fun h => out (h ▸ ht)
          · simp [T] at ht; grind)
      (by rw [card_erase_of_mem hx]; omega)
    refine ⟨x,hx,fun h => out (by simp [T,h]),fun h => out (by simp [T,h]),?_⟩
    intro a ha b hb c hc d hd hn
    refine exchange edge ?_ hn
    intro t ht
    have hmem : t ∈ S.erase x := by simp at ht; grind
    rw [← eq] at hmem
    simpa [T] using hmem
  obtain ⟨i,j,_,hi,hj,_,ij,_⟩ := two_lt_card_iff.mp (show 2 < S.card by omega)
  obtain ⟨x,hx,xi,_,ox⟩ := miss i j hi hj ij
  obtain ⟨y,hy,yx,_,oy⟩ := miss x i hx hi xi
  obtain ⟨z,hz,zy,zx,oz⟩ := miss y x hy hx yx
  have card : (((S.erase x).erase y).erase z).card=2 := by
    rw [card_erase_of_mem (by simp [hz,zy,zx]),card_erase_of_mem (by simp [hy,yx]),
      card_erase_of_mem hx,hS]
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp card
  have ha : a ∈ ((S.erase x).erase y).erase z := by rw [eq]; simp
  have hb : b ∈ ((S.erase x).erase y).erase z := by rw [eq]; simp
  simp only [mem_erase] at ha hb
  exact fan cap hv (oz a (by grind) b (by grind) x (by grind) y (by grind) (by simp;grind))
    (oy a (by grind) b (by grind) x (by grind) z (by grind) (by simp;grind))
    (ox a (by grind) b (by grind) y (by grind) z (by grind) (by simp;grind))

/-- Six or more supported labels force exactly six labels and two circles.
The circles must be the anchors of three forbidden templates. -/
private lemma large (cap : Cap) (hv : 0<v) (S : Finset (Fin k)) (hS : 6 ≤ S.card)
    (pc : PairCovered E v S) : False := by
  let C := S.filter fun i => EllipseRound (E i)
  have dim : S.card + C.card ≤ 8 := support_dimension k E v hv S pc
  have lim : C.card ≤ 2 := by omega
  have all (i j r s : Fin k) (hi : i ∈ S) (hj : j ∈ S) (hr : r ∈ S) (hs : s ∈ S)
      (h : Full E v i j r s) : ∀ x ∈ C, x ∈ [i,j,r,s] := by
    obtain ⟨a,ma,b,mb,ab,ra,rb⟩ := h.round hv
    have inside (t : Fin k) (mt : t ∈ [i,j,r,s]) (rt : EllipseRound (E t)) : t ∈ C :=
      mem_filter.mpr ⟨by simp at mt; grind,rt⟩
    have aa := inside a ma ra
    have bb := inside b mb rb
    have eq : ({a,b}:Finset (Fin k))=C := eq_of_subset_of_card_le
      (by intro t ht; simp at ht; grind)
      (by simpa [ab] using lim)
    intro x hx
    rw [← eq] at hx
    simp at hx
    grind
  obtain ⟨i,j,_,hi,hj,_,ij,_⟩ := two_lt_card_iff.mp (show 2 < S.card by omega)
  obtain ⟨r,hr,s,hs,h⟩ := pc i hi j hj ij
  obtain ⟨a,ma,b,mb,ab,ra,rb⟩ := h.round hv
  have aa : a ∈ C := mem_filter.mpr ⟨by simp at ma; grind,ra⟩
  have bb : b ∈ C := mem_filter.mpr ⟨by simp at mb; grind,rb⟩
  have enough : 2 < (S \ C).card := by
    have : S.card ≤ (S \ C).card + C.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp enough
  have anchored_edge (p q : Fin k) (hp : p ∈ S \ C) (hq : q ∈ S \ C) (pq : p≠q) :
      Full E v a b p q := by
    obtain ⟨sp,np⟩ := mem_sdiff.mp hp
    obtain ⟨sq,nq⟩ := mem_sdiff.mp hq
    obtain ⟨u,hu,w,hw,edge⟩ := pc p sp q sq pq
    have arms := all p q u w sp sq hu hw edge
    refine exchange edge ?_ ?_
    · intro t ht
      simp at ht
      rcases ht with rfl|rfl|rfl|rfl
      · exact arms _ aa
      · exact arms _ bb
      · simp
      · simp
    · have ap : a ≠ p := fun h => np (h ▸ aa)
      have aq : a ≠ q := fun h => nq (h ▸ aa)
      have bp : b ≠ p := fun h => np (h ▸ bb)
      have bq : b ≠ q := fun h => nq (h ▸ bb)
      simp [ab,ap,aq,bp,bq,pq]
  exact fan cap hv (anchored_edge x y hx hy xy) (anchored_edge x z hx hz xz)
    (anchored_edge y z hy hz yz)

/-- Every pair-covered support has at most four labels. -/
theorem small_support (k : ℕ) (E : Fin k → Ellipse) (v : ℝ) (hv : 0 < v)
    (S : Finset (Fin k)) (pc : PairCovered E v S) : S.card ≤ 4 := by
  by_contra! lt
  rcases eq_or_lt_of_le (show 5 ≤ S.card by omega) with h|h
  · exact five five_cap hv S h.symm pc
  · exact large five_cap hv S h pc

/-- Sharp bound for unordered tetrahedra of one positive volume on an arbitrary
finite union of affine ellipse boundaries in eight dimensions. -/
theorem ellipse_cover_bound : EllipseCoverBound :=
  from_small_support small_support

end
end ThreePeaks.Proof.Cover
