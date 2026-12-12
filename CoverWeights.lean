module

public import CoverMerge

@[expose] public section

/-! The sharp identity contribution once the pair-covered support has size at most four. -/
namespace ThreePeaks.Proof.Cover
noncomputable section
open scoped Classical
open Finset

variable {k : ℕ} (E : Fin k → Ellipse) (v : ℝ) (P : Finset Pt)

private lemma amgm (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*b*c*d ≤ (a+b+c+d)^4/256 := by
  have ab : 4*(a*b) ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have cd : 4*(c*d) ≤ (c+d)^2 := by nlinarith [sq_nonneg (c-d)]
  have e : 4*((a+b)*(c+d)) ≤ (a+b+c+d)^2 := by nlinarith [sq_nonneg (a+b-(c+d))]
  have f := mul_le_mul ab cd (by positivity) (sq_nonneg _)
  have g := pow_le_pow_left₀ (by positivity) e 2
  nlinarith only [f,g]

private lemma weights (f : Pt → Fin k) (S : Finset (Fin k)) (mem : ∀ x ∈ P, f x ∈ S)
    (w : Fin k → ℝ) (hw : ∀ i, w i = ((P.filter (fun x => f x = i)).card : ℝ)) :
    mass E v P f f f f = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
      w a*w b*w c*w d*bit (Full E v a b c d) := by
  have split (g : Fin k → ℝ) :
      (∑ x ∈ P, g (f x)) = ∑ i ∈ S, w i * g i := by
    rw [← sum_fiberwise_of_maps_to mem]
    refine sum_congr rfl fun i _ => ?_
    rw [hw, ← nsmul_eq_mul, ← Finset.sum_const]
    exact sum_congr rfl fun _ hx => congrArg g (mem_filter.mp hx).2
  unfold mass count₄
  rw [split (fun a => ∑ y ∈ P, ∑ z ∈ P, ∑ t ∈ P, bit (Full E v a (f y) (f z) (f t)))]
  refine sum_congr rfl fun a _ => ?_
  rw [split (fun b => ∑ z ∈ P, ∑ t ∈ P, bit (Full E v a b (f z) (f t))),Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [split (fun c => ∑ t ∈ P, bit (Full E v a b c (f t))),Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [split (fun d => bit (Full E v a b c d)),Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun d _ => ?_
  ring

private lemma distinct_bound (S : Finset (Fin k)) (hS : S.card ≤ 4)
    (g : Fin k → Fin k → Fin k → Fin k → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (le : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, g a b c d ≤ u)
    (nz : ∀ a b c d, g a b c d ≠ 0 → [a,b,c,d].Nodup) :
    (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, g a b c d) ≤ 24*u := by
  have cardinal (T : Finset (Fin k)) (m : ℕ) (h : T.card ≤ m) (w : ℝ) (hw : 0 ≤ w)
      (z : Fin k → ℝ) (zle : ∀ i ∈ T, z i ≤ w) :
      (∑ i ∈ T, z i) ≤ (m:ℝ)*w :=
    (sum_le_sum zle).trans (by rw [sum_const,nsmul_eq_mul];gcongr)
  rw [show 24*u = (4:ℝ)*(3*(2*(1*u))) by ring]
  apply cardinal S 4 hS _ (by positivity)
  intro a ha
  rw [← Finset.sum_subset (erase_subset a S) (fun b _ hb =>
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by
      by_contra h
      have hn := nz a b c d h
      simp at hn
      grind)]
  have cb : (S.erase a).card ≤ 3 := by rw [card_erase_of_mem ha]; omega
  apply cardinal _ 3 cb _ (by positivity)
  intro b hb
  rw [← Finset.sum_subset ((erase_subset b (S.erase a)).trans (erase_subset a S))
    (fun c _ hc => Finset.sum_eq_zero fun d _ => by
      by_contra h
      have hn := nz a b c d h
      simp at hn
      grind)]
  have cc : ((S.erase a).erase b).card ≤ 2 := by rw [card_erase_of_mem hb]; omega
  apply cardinal _ 2 cc _ (by positivity)
  intro c hc
  rw [← Finset.sum_subset ((erase_subset c ((S.erase a).erase b)).trans
    ((erase_subset b (S.erase a)).trans (erase_subset a S))) (fun d _ hd => by
      by_contra h
      have hn := nz a b c d h
      simp at hn
      grind)]
  have cd : (((S.erase a).erase b).erase c).card ≤ 1 := by rw [card_erase_of_mem hc]; omega
  rw [← Nat.cast_one (R := ℝ)]
  apply cardinal _ 1 cd _ hu
  intro d hd
  simp only [mem_erase] at hb hc hd
  exact le _ ha _ hb.2 _ hc.2.2 _ hd.2.2.2

private theorem small (hv : 0 < v) (f : Pt → Fin k) (size : (P.image f).card ≤ 4) :
    mass E v P f f f f ≤ 24*((P.card:ℝ)^4/256) := by
  let S := P.image f
  let w := fun i => ((P.filter fun x => f x=i).card:ℝ)
  have m : ∀ x ∈ P, f x ∈ S := fun _ hx => mem_image_of_mem _ hx
  have pos : ∀ i, 0 ≤ w i := fun i => Nat.cast_nonneg _
  have wt : ∑ i ∈ S, w i = (P.card:ℝ) := by
    simpa [w] using (sum_fiberwise_of_maps_to m (fun _ => (1:ℝ)))
  rw [weights E v P f S m w fun _ => rfl]
  apply distinct_bound S size _ _ (by positivity)
  · intro a ha b hb c hc d hd
    by_cases h : Full E v a b c d
    · have sub : ({a,b,c,d}:Finset (Fin k)) ⊆ S := by intro t ht; simp at ht; grind
      have sum := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)
      have hn := h.nodup hv
      simp at hn
      obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := hn
      have four : w a + w b + w c + w d ≤ (P.card : ℝ) := by
        simpa [wt,ab,ac,ad,bc,bd,cd,add_assoc] using sum
      rw [bit,ite_eq_left h,mul_one]
      exact (amgm _ _ _ _ (pos a) (pos b) (pos c) (pos d)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀
          (add_nonneg (add_nonneg (add_nonneg (pos a) (pos b)) (pos c)) (pos d)) four 4)
          (by norm_num))
    · simp only [bit,ite_eq_right h,mul_zero]
      positivity
  · intro a b c d h
    by_cases e : Full E v a b c d
    · exact e.nodup hv
    · simp [bit,e] at h

/-- If every pair-covered family has at most four labels, then the complete
finite ellipse-cover inequality follows with the constants in the statement. -/
theorem from_small_support
    (support : ∀ k (E : Fin k → Ellipse) (v : ℝ), 0<v →
      ∀ S : Finset (Fin k), PairCovered E v S → S.card ≤ 4) :
    EllipseCoverBound := by
  intro k E P cov v hv
  by_cases h : P.Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨i,_⟩ := cov x hx
    have allx (x : Pt) : ∃ j, x ∈ P → (E j).contains x := by
      by_cases hx : x ∈ P
      · obtain ⟨j,hj⟩ := cov x hx
        exact ⟨j, fun _ => hj⟩
      · exact ⟨i, fun hy => (hx hy).elim⟩
    choose f hf using allx
    obtain ⟨g,hg,impr⟩ := compressed E v P hv f
    have best := small E v P hv g (support _ _ _ hv _ hg)
    have pass := (unordered P v).trans (grid E P f hf v)
    change 24*(simplexCount 3 P v:ℝ) ≤ mass E v P f f f f + _ at pass
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [simplexCount,simplexSets]

end
end ThreePeaks.Proof.Cover
