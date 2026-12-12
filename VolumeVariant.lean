module

public import PowerFinite

@[expose] public section

/-! A positive volume rather than a squared determinant. The edge Gram
formula is used as the definition here. No choice of vertex order in the
count, or orientation, is imposed on the point set. -/
namespace ThreePeaks.Volume
open Finset Filter Asymptotics
open scoped Classical Topology
noncomputable section

def tetraVolume {d : ℕ} (p : Point d) (q : Fin 3 → Point d) : ℝ :=
  Real.sqrt (gramValue p q) / 6

def volumeCount {d : ℕ} (P : Finset (Point d)) (V : ℝ) : ℕ :=
  ((P.powersetCard 4).filter fun T => ∃ p q,
    T = insert p (univ.image q) ∧ tetraVolume p q = V).card

def maximum (d n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (P : Finset (Point d)) (V : ℝ), P.card = n ∧ 0 < V ∧ volumeCount P V = m}

theorem positive_iff {d : ℕ} (p : Point d) (q : Fin 3 → Point d) {V : ℝ} (h : 0 < V) :
    tetraVolume p q = V ↔ gramValue p q = 36*V^2 := by
  rw [tetraVolume,div_eq_iff (by norm_num : (6:ℝ) ≠ 0),
    Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity),eq_comm]
  have e : V*6*(V*6) = 36*V^2 := by ring
  rw [e]

theorem count_eq {d : ℕ} (P : Finset (Point d)) {V : ℝ} (h : 0 < V) :
    volumeCount P V = simplexCount 3 P (36*V^2) := by
  simp only [volumeCount,simplexCount,simplexSets,positive_iff _ _ h]

theorem count_le {d : ℕ} (P : Finset (Point d)) {V : ℝ} (h : 0 < V) :
    volumeCount P V ≤ maximum d P.card := by
  refine le_csSup ⟨P.card.choose 4, ?_⟩ ⟨P,V,rfl,h,rfl⟩
  rintro m ⟨Q,W,size,_,rfl⟩
  rw [← size]
  exact (card_filter_le _ _).trans (card_powersetCard 4 Q).le

theorem maximum_limit :
    Tendsto (fun n : ℕ => (maximum 8 n : ℝ)/(n:ℝ)^4) atTop (𝓝 (1/256)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,h⟩ := Proof.eight_dimensional_tetrahedra (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hn'
  have hpos : 0 < n := hn'
  have hp : 0 < (n:ℝ)^4 := by positivity
  obtain ⟨upper,P,v,pc,hv,lo⟩ := h n hn
  have low : (1/256-ε/2)*(n:ℝ)^4 ≤ (maximum 8 n : ℝ) := by
    apply lo.trans
    apply Nat.cast_le.mpr
    have hV : 0 < Real.sqrt v / 6 := by positivity
    have hmax := count_le P hV
    rw [count_eq P hV,pc,show 36*(Real.sqrt v/6)^2 = v by
      rw [div_pow,Real.sq_sqrt hv.le]; ring] at hmax
    exact hmax
  have high : (maximum 8 n : ℝ) ≤ (1/256+ε/2)*(n:ℝ)^4 := by
    apply (Nat.le_floor_iff (by positivity)).mp
    apply csSup_le'
    rintro m ⟨Q,V,qc,hV,rfl⟩
    rw [count_eq Q hV]
    exact Nat.le_floor (upper Q qc _ (by positivity))
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(le_div_iff₀ hp).mpr low,(div_le_iff₀ hp).mpr high]

/-- A local candidate for the next Erdős–Purdy variant. -/
theorem erdos_purdy_eight :
    ∃ o : ℕ → ℝ, o =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in atTop, (maximum 8 n : ℝ) = ((1 / 256 : ℝ) + o n) * (n : ℝ) ^ 4 := by
  refine ⟨fun n => (maximum 8 n : ℝ)/(n:ℝ)^4 - 1/256, ?_, ?_⟩
  · rw [isLittleO_one_iff]
    simpa using maximum_limit.sub (tendsto_const_nhds (x := (1/256:ℝ)))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < n := hn
    rw [add_sub_cancel,div_mul_cancel₀ _ (by positivity)]

end
end ThreePeaks.Volume
