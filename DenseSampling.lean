module

public import Mathlib

@[expose] public section

/-! Sampling without replacement at the last step, after duplicating
one coordinate at a time. The threshold is uniform over all relations. -/
namespace ThreePeaks.Proof.Dense
open scoped Classical BigOperators
open Finset
noncomputable section

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem prob {α : Type} [Fintype α] (r : α → Prop) :
    (𝔼 x, bit (r x)) = ((univ.filter r).card : ℝ) / Fintype.card α := by
  simp only [bit, expect_eq_sum_div_card, sum_boole, card_univ]

theorem split_avg {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (𝔼 x, f x) = 𝔼 i, 𝔼 j, f (i,j) := by
  simpa only [univ_product_univ] using expect_product univ univ f

/-- Restricting a uniform function to any list of distinct coordinates
gives exactly the uniform distribution on the smaller function space. -/
theorem marginal {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [Nonempty γ]
    (e : α ↪ β) (f : (α → γ) → ℝ) :
    (𝔼 g : β → γ, f (g ∘ e)) = 𝔼 x, f x := by
  let δ := { b : β // b ∉ Set.range e }
  let eq : α ⊕ δ ≃ β :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl δ)).trans
      (Equiv.sumCompl (· ∈ Set.range e))
  let E := (eq.symm.arrowCongr (Equiv.refl γ)).trans (Equiv.sumArrowEquivProdArrow α δ γ)
  calc
    _ = 𝔼 p : (α → γ) × (δ → γ), f p.1 := by
      refine Fintype.expect_equiv E _ _ ?_
      intro x
      rfl
    _ = _ := by rw [split_avg]; simp only [Fintype.expect_const]

private theorem resample {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α]
    (i : ι) (f : (ι → α) → ℝ) :
    (𝔼 x, 𝔼 u, f (Function.update x i u)) = 𝔼 x, f x := by
  let swap := fun p : (ι → α) × α => (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨x,u⟩
    simp [swap]
  have eq := Fintype.expect_bijective swap inv.bijective
    (fun p => f (Function.update p.1 i p.2)) (fun p => f p.1) (fun _ => rfl)
  rw [split_avg, split_avg] at eq
  simpa only [Fintype.expect_const] using eq

def duplicate {ι α : Type} (r : (ι → α) → Prop) (i : ι) (x : Option ι → α) :=
  r (x ∘ some) ∧ r (Function.update (x ∘ some) i (x none))

/-- Cloning a coordinate costs at most a squaring of density. -/
theorem duplicate_density {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α]
    (r : (ι → α) → Prop) (i : ι) :
    (𝔼 x, bit (r x))^2 ≤ 𝔼 y, bit (duplicate r i y) := by
  let g (x : ι → α) := bit (r x)
  let h (x : ι → α) := 𝔼 u, g (Function.update x i u)
  have avg : (𝔼 x, h x) = 𝔼 x, bit (r x) := resample i g
  have cs := expect_mul_sq_le_sq_mul_sq univ h (fun _ => (1:ℝ))
  have hsq : (𝔼 x, h x)^2 ≤ 𝔼 x, (h x)^2 := by
    simpa only [mul_one,one_pow,Fintype.expect_const] using cs
  rw [← avg]
  refine hsq.trans_eq ?_
  have eq : (𝔼 x, 𝔼 u, g (Function.update x i u) * h (Function.update x i u)) =
      𝔼 x, g x * h x := resample i (fun x => g x * h x)
  have e1 : (𝔼 x, (h x)^2) = 𝔼 x, g x * h x := by
    rw [← eq]
    apply expect_congr rfl
    intro x _
    simp only [h,Function.update_idem,← expect_mul,sq]
  rw [e1]
  let e : (Option ι → α) ≃ α × (ι → α) := Equiv.piOptionEquivProd
  symm
  calc
    _ = 𝔼 p : α × (ι → α), g p.2 * g (Function.update p.2 i p.1) := by
      refine Fintype.expect_equiv e _ _ ?_
      intro y
      change bit (_ ∧ _) = bit (r (y ∘ some)) * bit (r (Function.update (y ∘ some) i (y none)))
      simp only [bit]
      split_ifs <;> simp_all only [and_self,not_false_eq_true,mul_one,mul_zero] <;> tauto
    _ = _ := by
      rw [split_avg,expect_comm]
      simp only [h, mul_expect]

/-- A crude collision estimate, kept in natural numbers. -/
theorem collisions (n k : ℕ) : n^k*n ≤ n.descFactorial k*n + k^2*n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a : n.descFactorial k*n ≤ n.descFactorial (k+1) + k*n^k := by
      rw [Nat.descFactorial_succ]
      calc
        _ ≤ (n-k+k)*n.descFactorial k := by rw [mul_comm]; gcongr; omega
        _ ≤ _ := by rw [add_mul]; gcongr; exact Nat.descFactorial_le_pow n k
    rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_right n ih, Nat.mul_le_mul_right n a, Nat.zero_le ((k+1)*n^k*n)]

/-- Once the ground set is large, even discarding all collisions leaves a tuple. -/
theorem singleton_box {ι : Type} [Fintype ι] (δ : ℝ) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ (α : Type) [Fintype α] [Nonempty α], N ≤ Fintype.card α →
      ∀ r : (ι → α) → Prop, δ ≤ (𝔼 x, bit (r x)) → ∃ f, Function.Injective f ∧ r f := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((Fintype.card ι : ℝ)^2 / δ)
  refine ⟨N, ?_⟩
  intro α _ _ hn r hr
  let S := univ.filter r
  let E := univ.image (fun e : ι ↪ α => (e : ι → α))
  have ce : E.card = (Fintype.card α).descFactorial (Fintype.card ι) := by
    have h : Function.Injective (fun e : ι ↪ α => (e : ι → α)) :=
      fun _ _ he => DFunLike.coe_injective he
    rw [show E = _ from rfl,card_image_of_injective _ h,card_univ,Fintype.card_embedding_eq]
  by_contra! hc
  have dis : Disjoint S E := by
    rw [Finset.disjoint_left]
    rintro f hf he
    obtain ⟨e,_,rfl⟩ := mem_image.mp he
    exact hc _ e.injective (mem_filter.mp hf).2
  have small := card_le_univ (S ∪ E)
  rw [card_union_of_disjoint dis,ce,Fintype.card_fun] at small
  let n := Fintype.card α
  let k := Fintype.card ι
  have sb : S.card * n ≤ k^2 * n^k := by
    have h := Nat.mul_le_mul_right n small
    rw [add_mul] at h
    exact Nat.le_of_add_le_add_left (by
      rw [add_comm]
      exact h.trans (collisions n k))
  rw [prob,Fintype.card_fun,Nat.cast_pow] at hr
  have pos : 0 < (n:ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have a : δ*(n:ℝ)^k ≤ S.card := (le_div_iff₀ (pow_pos pos k)).mp hr
  have b : (k:ℝ)^2 < n*δ := (div_lt_iff₀ hd).mp (hN.trans_le (by exact_mod_cast hn))
  have d : (S.card:ℝ) * n ≤ (k:ℝ)^2 * (n:ℝ)^k := by exact_mod_cast sb
  nlinarith only [mul_lt_mul_of_pos_right b (pow_pos pos k),mul_le_mul_of_nonneg_right a pos.le,d]

/-- The relation contains a full product of pairwise disjoint classes.
One copy per slot is included by default. -/
def HasBox {ι α : Type} (d : ι → ℕ) (r : (ι → α) → Prop) : Prop :=
  ∃ S : ι → Finset α, (∀ i, (S i).card = d i + 1) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ ∀ x, (∀ i, x i ∈ S i) → r x

private def smaller {ι : Type} (d : ι → ℕ) (i : ι) : Option ι → ℕ
  | none => 0
  | some j => if i = j then d j - 1 else d j

private theorem glue {ι α : Type} (d : ι → ℕ) (i : ι) (hi : 0 < d i)
    (r : (ι → α) → Prop) (h : HasBox (smaller d i) (duplicate r i)) : HasBox d r := by
  obtain ⟨S, size, dis, good⟩ := h
  let T : ι → Finset α := fun j => if j = i then S none ∪ S (some i) else S (some j)
  have n0 : (S none).card = 1 := size none
  refine ⟨T, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [T, ite_true,card_union_of_disjoint (dis none (some i) (by simp)), n0,
        size (some i), smaller]
      omega
    · simp only [T, ite_eq_right hj, size,smaller,ite_eq_right (Ne.symm hj)]
  · intro j k hne
    by_cases hj : j = i
    · subst j
      rw [show T i = _ from ite_eq_left rfl, show T k = _ from ite_eq_right (Ne.symm hne)]
      exact disjoint_union_left.mpr ⟨dis _ _ (by simp),dis _ _ (by simpa)⟩
    by_cases hk : k = i
    · subst k
      rw [show T j = _ from ite_eq_right hj, show T i = _ from ite_eq_left rfl]
      exact disjoint_union_right.mpr ⟨dis _ _ (by simp),dis _ _ (by simpa)⟩
    rw [show T j = _ from ite_eq_right hj, show T k = _ from ite_eq_right hk]
    exact dis _ _ (by simpa)
  · intro x hx
    have other (j) (hji : j ≠ i) : x j ∈ S (some j) := by simpa [T,hji] using hx j
    have mem : x i ∈ S none ∪ S (some i) := by simpa [T] using hx i
    rcases mem_union.mp mem with fresh | old
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (S (some i)).card by rw [size]; omega)
      let f : Option ι → α := fun o => Option.rec (x i) (Function.update x i a) o
      have hf : ∀ j, f j ∈ S j := by
        rintro (_|j)
        · exact fresh
        · change Function.update x i a j ∈ _
          by_cases hj : j = i
          · subst j; simpa using ha
          · rw [Function.update_of_ne hj]; exact other j hj
      have h2 : r (Function.update (Function.update x i a) i (x i)) := (good f hf).2
      simpa using h2
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (S none).card by omega)
      let f : Option ι → α := fun o => Option.rec a x o
      apply (good f ?_).1
      rintro (_|j)
      · exact ha
      · by_cases hj : j = i
        · subst j; exact old
        exact other j hj

theorem disjoint_box (k : ℕ) (ι : Type) [Fintype ι] (d : ι → ℕ) (hk : ∑ i, d i = k)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ (α : Type) [Fintype α] [Nonempty α], N ≤ Fintype.card α →
      ∀ r : (ι → α) → Prop, δ ≤ (𝔼 x, bit (r x)) → HasBox d r := by
  induction k generalizing ι δ with
  | zero =>
    obtain ⟨N,hN⟩ := singleton_box (ι := ι) δ hd
    refine ⟨N, ?_⟩
    intro α _ _ hn r hr
    obtain ⟨f,hf,rf⟩ := hN α hn r hr
    have zero (i) : d i = 0 := Nat.eq_zero_of_le_zero <| hk ▸
      single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)
    refine ⟨fun i => {f i}, by simp [zero], ?_, ?_⟩
    · intro i j hij
      simp [hf.ne hij]
    · intro x hx
      have eq : x = f := funext fun i => mem_singleton.mp (hx i)
      exact eq.symm ▸ rf
  | succ k ih =>
    have pos : ∃ i, 0 < d i := by
      by_contra! h
      have zero (i) := Nat.eq_zero_of_le_zero (h i)
      simp [zero] at hk
    obtain ⟨i,hi⟩ := pos
    have sum : ∑ j, smaller d i j = k := by
      have hh : (∑ j, smaller d i (some j)) + ∑ j, (if i = j then 1 else 0 : ℕ) =
          ∑ j, d j := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        by_cases h : i = j
        · subst j; simp [smaller]; omega
        simp [smaller,h]
      rw [Fintype.sum_option]
      simp only [smaller,zero_add]
      simp [hk,smaller] at hh
      exact hh
    obtain ⟨N,hN⟩ := ih (Option ι) (smaller d i) sum (δ^2) (pow_pos hd 2)
    refine ⟨N, ?_⟩
    intro α _ _ hn r hr
    refine glue d i hi r (hN α hn (duplicate r i) ?_)
    refine (pow_le_pow_left₀ hd.le hr 2).trans ?_
    convert! duplicate_density r i using 1
    congr 2
    exact Subsingleton.elim _ _

end
end ThreePeaks.Proof.Dense
