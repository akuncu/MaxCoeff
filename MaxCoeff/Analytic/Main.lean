import MaxCoeff.Analytic.Away
import MaxCoeff.Compute.Corollary
/-!
# §6 Proof of Theorem 1.2, and Corollary 1.3

**Status:** this file compiles with Lean v4.15.0 and Mathlib v4.15.0 and is checked by Lean (no `sorry`).
It proves `S_pos`, Lemma 6.1 (`ratio_lemma`, from Proposition 3.2 and Lemma 3.1), Theorem 1.2
(`theorem12_large` for `m ≥ 2000`, `theorem12` for all `m ≥ 25`) and Corollary 1.3
(`conjecture`). `#print axioms MaxCoeff.Analytic.conjecture` reports exactly
`[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`.

## Change of constant in Lemma 6.1
An early iteration of the paper stated `S_{m+1}/S_m ≥ 1.2027`. From the paper's own inputs the
best bound is `2 sin(π·0.791829·2001/2000) · √(0.129501/0.131906·(2000/2001)³)
= 1.202711…`, a relative margin of about `10⁻⁵`. Certifying that needs `sin`
to about `10⁻⁵`. Mathlib's ready-made sine bounds (`Real.sin_bound`,
`Real.sin_gt_sub_cube`) have errors around `10⁻²`. We prove the lemma with
constant `1.1` instead. Theorem 1.2 only needs a ratio above
`(1 + 0.004148)/(1 - 0.005533) ≈ 1.0098`, so `1.1` suffices.
-/

open Real

namespace MaxCoeff.Analytic

/-- `S_m > 0`. Positivity of `A m` comes from Proposition 3.2, hence `m ≥ 2000`. -/
theorem S_pos (m : ℕ) (hm : 2000 ≤ m) : 0 < S m := by
  have hA : 0 < A m := by
    have h := (prop_3_2 m hm).2.1.1
    have : (0 : ℝ) < 0.129501 * (m : ℝ) ^ 3 := by
      have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      positivity
    linarith
  unfold S
  exact mul_pos (div_pos (Real.exp_pos _) Real.pi_pos)
    (Real.sqrt_pos.mpr (div_pos (by positivity) hA))

/-- `φ_{m+1}(θ) = φ_m(θ) + log |2 sin((m+1)θ/2)|`. -/
theorem phi_succ (m : ℕ) (θ : ℝ) :
    phi (m + 1) θ = phi m θ + Real.log |2 * Real.sin (((m + 1 : ℕ) : ℝ) * θ / 2)| := by
  simp only [phi]
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]

/-- **Lemma 6.1** (ratio lemma), with constant `1.1` (see module docstring). -/
theorem ratio_lemma (m : ℕ) (hm : 2000 ≤ m) : 1.1 * S m ≤ S (m + 1) := by
  -- notation and basic facts
  have hM : (2000 : ℝ) ≤ m := by exact_mod_cast hm
  have hMpos : (0 : ℝ) < m := by linarith
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hP := prop_3_2 m hm
  have hP' := prop_3_2 (m + 1) (by omega)
  have hspec := thetaStar_spec m (by omega)
  have hθpos : 0 < thetaStar m := hspec.1.1
  have hpi := Real.pi_pos
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  -- location of `θ*_m`: `0.790624·2π ≤ mθ* ≤ 0.791829·2π`
  have hc1 : 0.790624 * (2 * π) ≤ (m : ℝ) * thetaStar m :=
    (le_div_iff₀ (by positivity)).mp hP.1.1
  have hc2 : (m : ℝ) * thetaStar m ≤ 0.791829 * (2 * π) :=
    (div_le_iff₀ (by positivity)).mp hP.1.2
  have hθM : thetaStar m * 2000 ≤ thetaStar m * m :=
    mul_le_mul_of_nonneg_left hM hθpos.le
  -- `θ*_m` lies in the domain of `φ_{m+1}`
  have hmem : thetaStar m ∈ Set.Ioo 0 (2 * π / ((m + 1 : ℕ) : ℝ)) := by
    refine ⟨hθpos, ?_⟩
    rw [hcast, lt_div_iff₀ (by positivity)]
    linarith
  -- the new factor: `2 sin((m+1)θ*/2) > 1.16`
  have hsin : 1.16 < 2 * Real.sin (((m + 1 : ℕ) : ℝ) * thetaStar m / 2) := by
    rw [← Real.sin_pi_sub, hcast]
    have hy0 : 0.6527 ≤ π - ((m : ℝ) + 1) * thetaStar m / 2 := by linarith
    have hy1 : π - ((m : ℝ) + 1) * thetaStar m / 2 ≤ 0.66 := by linarith
    have h1 := Real.sin_gt_sub_cube (x := π - ((m : ℝ) + 1) * thetaStar m / 2)
      (by linarith) (by linarith)
    have h2 : (π - ((m : ℝ) + 1) * thetaStar m / 2) ^ 3 ≤ (0.66 : ℝ) ^ 3 :=
      pow_le_pow_left (by linarith) hy1 3
    norm_num at h2
    linarith
  have hsinpos : 0 < 2 * Real.sin (((m + 1 : ℕ) : ℝ) * thetaStar m / 2) := by linarith
  -- exponential part: `e^{φ_{m+1}(θ*_{m+1})} ≥ 1.16 e^{φ_m(θ*_m)}`
  have hmax : phi (m + 1) (thetaStar m) ≤ phi (m + 1) (thetaStar (m + 1)) :=
    isMaxOn_iff.mp (thetaStar_spec (m + 1) (by omega)).2 _ hmem
  have hsplit := phi_succ m (thetaStar m)
  rw [abs_of_pos hsinpos] at hsplit
  have hexp : Real.exp (phi m (thetaStar m)) *
      (2 * Real.sin (((m + 1 : ℕ) : ℝ) * thetaStar m / 2)) ≤
      Real.exp (phi (m + 1) (thetaStar (m + 1))) := by
    rw [← Real.exp_log hsinpos, ← Real.exp_add, ← hsplit]
    exact Real.exp_le_exp.mpr hmax
  have he : 1.16 * Real.exp (phi m (thetaStar m)) ≤
      Real.exp (phi (m + 1) (thetaStar (m + 1))) := by
    have := mul_le_mul_of_nonneg_left hsin.le (Real.exp_pos (phi m (thetaStar m))).le
    linarith
  -- square-root part: `√(2π/A_{m+1}) ≥ 0.97 √(2π/A_m)`
  have hA : 0 < A m := by
    have : (0 : ℝ) < 0.129501 * (m : ℝ) ^ 3 := by positivity
    linarith [hP.2.1.1]
  have hA'up : A (m + 1) ≤ 0.131906 * ((m : ℝ) + 1) ^ 3 := by
    have := hP'.2.1.2
    rwa [hcast] at this
  have hA' : 0 < A (m + 1) := by
    have h := hP'.2.1.1
    rw [hcast] at h
    have : (0 : ℝ) < 0.129501 * ((m : ℝ) + 1) ^ 3 := by positivity
    linarith
  have hcube : 0.97 * (0.131906 * ((m : ℝ) + 1) ^ 3) ≤ 0.129501 * (m : ℝ) ^ 3 := by
    -- `m³ ≥ 2000 m²`, `m² ≥ 2000 m`, `m ≥ 2000`; then linear in `m³, m², m`
    have g1 := mul_le_mul_of_nonneg_left hM (sq_nonneg (m : ℝ))
    have g2 := mul_le_mul_of_nonneg_left hM hMpos.le
    have e3 : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
    have e2 : (m : ℝ) * m = (m : ℝ) ^ 2 := by ring
    linarith only [g1, g2, e3, e2, hM]
  have hAA : 0.97 * A (m + 1) ≤ A m := by linarith [hP.2.1.1]
  have hfrac : 0.97 * (2 * π / A m) ≤ 2 * π / A (m + 1) := by
    rw [mul_div_assoc', div_le_div_iff₀ hA hA']
    have g := mul_le_mul_of_nonneg_left hAA (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith only [g]
  have h97 : (0.97 : ℝ) ≤ Real.sqrt 0.97 := by
    calc (0.97 : ℝ) = Real.sqrt (0.97 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 0.97 := Real.sqrt_le_sqrt (by norm_num)
  have hq0 : 0 ≤ Real.sqrt (2 * π / A m) := Real.sqrt_nonneg _
  have hq : 0.97 * Real.sqrt (2 * π / A m) ≤ Real.sqrt (2 * π / A (m + 1)) := by
    calc 0.97 * Real.sqrt (2 * π / A m)
        ≤ Real.sqrt 0.97 * Real.sqrt (2 * π / A m) := mul_le_mul_of_nonneg_right h97 hq0
      _ = Real.sqrt (0.97 * (2 * π / A m)) := (Real.sqrt_mul (by norm_num) _).symm
      _ ≤ Real.sqrt (2 * π / A (m + 1)) := Real.sqrt_le_sqrt hfrac
  -- combine: `1.16 · 0.97 = 1.1252 ≥ 1.1`
  have hprod : (1.16 * Real.exp (phi m (thetaStar m))) * (0.97 * Real.sqrt (2 * π / A m)) ≤
      Real.exp (phi (m + 1) (thetaStar (m + 1))) * Real.sqrt (2 * π / A (m + 1)) :=
    mul_le_mul he hq (by positivity) (Real.exp_pos _).le
  have hnn : 0 ≤ Real.exp (phi m (thetaStar m)) * Real.sqrt (2 * π / A m) :=
    mul_nonneg (Real.exp_pos _).le hq0
  have key : 1.1 * (Real.exp (phi m (thetaStar m)) * Real.sqrt (2 * π / A m)) ≤
      Real.exp (phi (m + 1) (thetaStar (m + 1))) * Real.sqrt (2 * π / A (m + 1)) := by
    linarith
  unfold S
  calc 1.1 * (Real.exp (phi m (thetaStar m)) / π * Real.sqrt (2 * π / A m))
      = 1.1 * (Real.exp (phi m (thetaStar m)) * Real.sqrt (2 * π / A m)) / π := by ring
    _ ≤ Real.exp (phi (m + 1) (thetaStar (m + 1))) * Real.sqrt (2 * π / A (m + 1)) / π :=
        div_le_div_of_nonneg_right key hpi.le
    _ = Real.exp (phi (m + 1) (thetaStar (m + 1))) / π * Real.sqrt (2 * π / A (m + 1)) := by
        ring

/-- Theorem 1.2 for `m ≥ 2000`. -/
theorem theorem12_large (m : ℕ) (hm : 2000 ≤ m) : MaxCoeff.M m < MaxCoeff.M (m + 1) := by
  rw [M_eq_Mpoly, M_eq_Mpoly]
  have h1 := cor_4_3 m hm
  have h2 := cor_4_3 (m + 1) (by omega)
  have r1 := prop_5_1_R m hm
  have r2 := prop_5_1_R (m + 1) (by omega)
  have s := ratio_lemma m hm
  have pos := S_pos m hm
  have : (Mpoly m : ℝ) < Mpoly (m + 1) := by
    linarith [h1.2, h2.1]
  exact_mod_cast this

/-- **Theorem 1.2.** `M (m+1) > M m` for every `m ≥ 25`. -/
theorem theorem12 : MaxCoeff.Theorem12 := by
  intro m hm
  by_cases h : m < 2000
  · exact MaxCoeff.M_strictMono_small m hm h
  · exact theorem12_large m (by omega)

/-- **Corollary 1.3.** The Berkovich–Uncu conjecture holds. -/
theorem conjecture : MaxCoeff.Conjecture11 :=
  MaxCoeff.conjecture_of_theorem theorem12

end MaxCoeff.Analytic
