module

public import PowerBase

@[expose] public section

/-! Choosing the largest admissible integer parameter gives a power saving
of 1/D in the incidence estimate. -/
namespace ThreePeaks.Power

/-- Rounding down the positive root loses at most a factor of two. -/
theorem choose_parameter (n D : ℕ) (hD : 0 < D) (hn : 4375 ≤ n) :
    ∃ K : ℕ, 0 < K ∧ 4375*K^D ≤ n ∧
      (n:ℝ)^(1/(D:ℝ)) ≤ 2 * (K:ℝ) * (4375:ℝ)^(1/(D:ℝ)) := by
  let x := ((n:ℝ)/4375)^(1/(D:ℝ))
  have hn' : (4375:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : 1 ≤ x := by
    apply Real.one_le_rpow _ (by positivity)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4375),one_mul]
    exact hn'
  let K := ⌊x⌋₊
  have hk : 0 < K := Nat.floor_pos.mpr hx
  refine ⟨K,hk,?_,?_⟩
  · have hpow : (K:ℝ)^D ≤ x^D :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) D
    unfold x at hpow
    rw [one_div,Real.rpow_inv_natCast_pow (by positivity) hD.ne',
      le_div_iff₀ (by norm_num : (0:ℝ) < 4375),mul_comm] at hpow
    exact_mod_cast hpow
  · have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
    have ht : x ≤ 2 * (K:ℝ) := by
      have hl : x < (K:ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    unfold x at ht
    rw [Real.div_rpow (by positivity) (by norm_num),div_le_iff₀ (by positivity)] at ht
    exact ht

/-- Keep the dimensional factor in the error term explicit. -/
theorem rate_exact (n c r D a : ℕ) (hc : 0 < c) (hr : 0 < r) (hD : 0 < D) (hn : 4375 ≤ n)
    (bound : ∀ K : ℕ, 0 < K → 4375*K^D ≤ n → c*K*a ≤ (K + c*(2*r))*n^r) :
    (a:ℝ) ≤ (1/(c:ℝ))*(n:ℝ)^r +
      (4*(4375:ℝ)^(1/(D:ℝ))*(r:ℝ))*(n:ℝ)^((r:ℝ)-1/(D:ℝ)) := by
  obtain ⟨K,hk,admissible,loss⟩ := choose_parameter n D hD hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  have hb : (c:ℝ)*K*a ≤ ((K:ℝ) + c*(2*(r:ℝ)))*(n:ℝ)^r := by
    exact_mod_cast bound K hk admissible
  calc
    (a:ℝ) ≤ ((K:ℝ)+c*(2*(r:ℝ)))*(n:ℝ)^r / ((c:ℝ)*K) := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact hb
    _ = (1/(c:ℝ))*(n:ℝ)^r + 2*r*(n:ℝ)^r / (K:ℝ) := by
      field_simp
    _ ≤ _ := by
      apply add_le_add_right
      rw [Real.rpow_sub hn',Real.rpow_natCast,← mul_div_assoc,
        div_le_div_iff₀ hk' (by positivity)]
      calc
        _ ≤ (2*(r:ℝ)*(n:ℝ)^r) * (2 * (K:ℝ) * (4375:ℝ)^(1/(D:ℝ))) :=
          mul_le_mul_of_nonneg_left loss (by positivity)
        _ = _ := by ring

/-- For the dimensions in the applications, 4375 ≤ 2^D. -/
theorem rate (n c r D a : ℕ) (hc : 0 < c) (hr : 0 < r) (hD : 13 ≤ D) (hn : 4375 ≤ n)
    (bound : ∀ K : ℕ, 0 < K → 4375*K^D ≤ n → c*K*a ≤ (K + c*(2*r))*n^r) :
    (a:ℝ) ≤ (1/(c:ℝ))*(n:ℝ)^r + (8*(r:ℝ))*(n:ℝ)^((r:ℝ)-1/(D:ℝ)) := by
  have hd : 0 < D := by omega
  have hm : (4375:ℝ)^(1/(D:ℝ)) ≤ 2 := by
    rw [one_div,Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by positivity),
      Real.rpow_natCast]
    exact le_trans (by norm_num : (4375:ℝ) ≤ 2^13) (pow_le_pow_right₀ (by norm_num) hD)
  refine (rate_exact n c r D a hc hr hd hn bound).trans ?_
  have h : 4 * (4375:ℝ)^(1/(D:ℝ)) ≤ 8 := by linarith
  gcongr

end ThreePeaks.Power
