import MaxCoeff.Analytic.Large
/-!
# §5 Away from the saddle

**Status:** this file compiles with Lean v4.15.0 and Mathlib v4.15.0 and is checked by Lean (no `sorry`).
It proves `phi_thetaStar_ge`, Proposition 5.1 (`prop_5_1`: small angles `prop_5_1_small` with
certified log bounds and `norm_num`, large angles `prop_5_1_large` from `Large.lean`) and the
bound `R m ≤ 3·10⁻¹⁵ S m` (`prop_5_1_R`, from `prop_5_1`, Proposition 3.2 and one rational
inequality checked by `norm_num`). The statements are multiplicative (bounds on the Sudler
product), see `Defs.lean`.
-/

open Real

namespace MaxCoeff.Analytic

/-- `φ_m(2πα) = Σ_m(α)`. -/
theorem phi_eq_Sig (m : ℕ) (α : ℝ) : phi m (2 * π * α) = Sig m α := by
  unfold phi Sig L
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (r : ℝ) * (2 * π * α) / 2 = π * (r * α) by ring]

/-- From Lemma 2.3(c) and maximality of `θ*`: `φ(θ*) ≥ Km - log 2`. -/
theorem phi_thetaStar_ge (m : ℕ) (hm : 19 ≤ m) :
    K * m - Real.log 2 ≤ phi m (thetaStar m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hπ := Real.pi_pos
  have hx0 := lemma_2_1.2.2.2.1
  have hmem : 2 * π * (x0 / m) ∈ Set.Ioo 0 (2 * π / m) := by
    constructor
    · exact mul_pos (by positivity) (div_pos (by linarith [hx0.1]) hm')
    · rw [mul_div_assoc']
      exact div_lt_div_of_pos_right (by nlinarith [hx0.2]) hm'
  have hmax := isMaxOn_iff.mp (thetaStar_spec m (by omega)).2 _ hmem
  rw [phi_eq_Sig] at hmax
  unfold Sig at hmax
  have h := lemma_2_3c m hm
  linarith

/-! ### Certified logarithm bounds and the small-angle range -/

/-- `log x ≤ k·0.6931471808 + (x/2^k - 1)`, from Mathlib's `log 2 < 0.6931471808`
and `log y ≤ y - 1`. -/
theorem log_le_of_pow_two (x : ℝ) (hx : 0 < x) (k : ℕ) :
    Real.log x ≤ k * 0.6931471808 + (x / 2 ^ k - 1) := by
  have h2 := Real.log_two_lt_d9
  have hpos : 0 < x / 2 ^ k := by positivity
  have hsplit : Real.log x = k * Real.log 2 + Real.log (x / 2 ^ k) := by
    rw [Real.log_div hx.ne' (by positivity), Real.log_pow]; ring
  have hl := Real.log_le_sub_one_of_pos hpos
  have hk : (k : ℝ) * Real.log 2 ≤ k * 0.6931471808 :=
    mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg k)
  rw [hsplit]
  linarith

/-- Common bounds for the small-angle range: the three terms of Lemma 2.3(a), per unit `m`. -/
theorem small_angle_terms (m : ℕ) (hm : 2000 ≤ m) (α : ℝ) (h1 : 1 / m ≤ α) (h2 : α ≤ 1 / 2) :
    0 < α ∧ 1 ≤ (m : ℝ) * α ∧ 0 ≤ 1 - Real.log (2 * α) ∧
    Real.log (1 / (2 * α)) = -Real.log (2 * α) ∧
    (m : ℝ) * (0.198607 - 0.02208 - 3 * 0.6931471808 / 2000) ≤
      (K - 0.02208) * m - 3 * Real.log 2 := by
  have hM : (2000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) h1
  refine ⟨hα0, ?_, ?_, by rw [one_div, Real.log_inv], ?_⟩
  · rw [div_le_iff₀ hm0] at h1; linarith
  · have : Real.log (2 * α) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
    linarith
  · have hK := lemma_2_1.2.2.2.2.1
    have hl2 := Real.log_two_lt_d9
    have h3 := mul_le_mul_of_nonneg_right hK.1 hm0.le
    nlinarith

/-- `Λ(mα)/α ≤ m·G*` and `Λ(mα)/α ≤ G*/α`. -/
theorem Lambda_div_bounds (m : ℕ) (α : ℝ) (hα0 : 0 < α) (hy1 : 1 ≤ (m : ℝ) * α) :
    Λ (m * α) / α ≤ m * Gstar ∧ Λ (m * α) / α ≤ Gstar / α := by
  have hΛ : Λ ((m : ℝ) * α) ≤ Gstar := by
    rw [Gstar_eq.1]; exact Gstar_eq.2.2 ⟨_, rfl⟩
  have hG0 : 0 ≤ Gstar := by
    rw [Gstar_eq.1]
    have := Gstar_eq.2.2 ⟨0, rfl⟩
    unfold Λ at this ⊢
    simpa using this
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  constructor
  · rw [div_le_iff₀ hα0]
    rcases le_total (Λ ((m : ℝ) * α)) 0 with h | h
    · nlinarith [mul_nonneg (mul_nonneg hm0 hG0) hα0.le]
    · nlinarith [mul_le_mul_of_nonneg_right hΛ (show 0 ≤ (m : ℝ) * α by positivity),
        mul_le_mul_of_nonneg_left hy1 h]
  · exact div_le_div_of_nonneg_right hΛ hα0.le

set_option maxHeartbeats 4000000 in
/-- One cell `[1/(2N₁), 1/(2N₂)]` of the small-angle range `α ≥ 1/2000`. -/
theorem small_angle_cell (m : ℕ) (hm : 2000 ≤ m) (α : ℝ) (h1 : 1 / m ≤ α)
    (N1 N2 k1 k2 : ℕ) (hN1 : 1 ≤ N1) (hN2 : 1 ≤ N2) (hN12 : N1 ≤ 1000)
    (ha1 : 1 / (2 * (N1 : ℝ)) ≤ α) (ha2 : α ≤ 1 / (2 * (N2 : ℝ)))
    (hnum : 0.161538 / (2000 * (1 / (2 * (N1 : ℝ)))) +
        1 / (2 * (N2 : ℝ)) * (1 + (k2 * 0.6931471808 + (N2 / 2 ^ k2 - 1))) +
        0.001 * (1 + (k1 * 0.6931471808 + (N1 / 2 ^ k1 - 1))) +
        (2 * (1 / (2 * (N2 : ℝ))) + 0.0015) * 0.6931471808 ≤
      0.198607 - 0.02208 - 3 * 0.6931471808 / 2000) :
    Λ (m * α) / α + (m * α + 2) * (Real.log (1 / (2 * α)) + 1) +
      (2 * (m * α) + 3) * Real.log 2 ≤ (K - 0.02208) * m - 3 * Real.log 2 := by
  have hM : (2000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hN1r : (1 : ℝ) ≤ N1 := by exact_mod_cast hN1
  have hN2r : (1 : ℝ) ≤ N2 := by exact_mod_cast hN2
  have hN1k : (N1 : ℝ) ≤ 1000 := by exact_mod_cast hN12
  have hN1ne : (N1 : ℝ) ≠ 0 := by positivity
  have hN2ne : (N2 : ℝ) ≠ 0 := by positivity
  have ha2half : 1 / (2 * (N2 : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hα0, hy1, hℓ0, hℓ, hRHS⟩ := small_angle_terms m hm α h1 (ha2.trans ha2half)
  obtain ⟨-, hT1⟩ := Lambda_div_bounds m α hα0 hy1
  have hG := lemma_2_1.2.2.2.2.2
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  rw [hℓ]
  -- `G*/α ≤ m · G*/(2000 a₁)`
  have ha1pos : 0 < 1 / (2 * (N1 : ℝ)) := by positivity
  have hG0 : 0 ≤ Gstar := by
    rw [Gstar_eq.1]
    have := Gstar_eq.2.2 ⟨0, rfl⟩
    unfold Λ at this ⊢
    simpa using this
  have hGα : Gstar / α ≤ m * (0.161538 / (2000 * (1 / (2 * (N1 : ℝ))))) := by
    rw [div_le_iff₀ hα0]
    have h2000 : 2000 * (1 / (2 * (N1 : ℝ))) ≤ m * α := mul_le_mul hM ha1 ha1pos.le hm0.le
    have hpos : 0 < 2000 * (1 / (2 * (N1 : ℝ))) := by positivity
    have : Gstar ≤ 0.161538 / (2000 * (1 / (2 * (N1 : ℝ)))) * (m * α) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      exact mul_le_mul hG h2000 hpos.le (by norm_num : (0 : ℝ) ≤ 0.161538)
    linarith
  -- `α(1 - log 2α) ≤ a₂(1 + LN(N₂))`
  have hh : α * (1 - Real.log (2 * α)) ≤
      1 / (2 * (N2 : ℝ)) * (1 + (k2 * 0.6931471808 + (N2 / 2 ^ k2 - 1))) := by
    have hmono := xlog2x_mono hα0.le ha2 ha2half
    have e : Real.log (2 * (1 / (2 * (N2 : ℝ)))) = -Real.log N2 := by
      rw [show 2 * (1 / (2 * (N2 : ℝ))) = (N2 : ℝ)⁻¹ by field_simp, Real.log_inv]
    rw [e] at hmono
    have hLN := log_le_of_pow_two (N2 : ℝ) (by positivity) k2
    linarith only [hmono, mul_le_mul_of_nonneg_left hLN (show (0 : ℝ) ≤ 1 / (2 * (N2 : ℝ)) by positivity)]
  -- `1 - log 2α ≤ 1 + LN(N₁)`
  have hℓ1 : 1 - Real.log (2 * α) ≤ 1 + (k1 * 0.6931471808 + (N1 / 2 ^ k1 - 1)) := by
    have hle : (N1 : ℝ)⁻¹ ≤ 2 * α := by
      have := mul_le_mul_of_nonneg_left ha1 (show (0 : ℝ) ≤ 2 by norm_num)
      rw [show 2 * (1 / (2 * (N1 : ℝ))) = (N1 : ℝ)⁻¹ by field_simp] at this
      exact this
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_inv] at hlog
    have hLN := log_le_of_pow_two (N1 : ℝ) (by positivity) k1
    linarith
  -- the three terms, per unit `m`
  have hT2 : ((m : ℝ) * α + 2) * (-Real.log (2 * α) + 1) ≤
      m * (α * (1 - Real.log (2 * α)) + 0.001 * (1 - Real.log (2 * α))) := by
    have h1 : (m : ℝ) * α + 2 ≤ m * (α + 0.001) := by linarith only [hM]
    have g := mul_le_mul_of_nonneg_right h1 hℓ0
    linarith only [g]
  have hT3 : (2 * ((m : ℝ) * α) + 3) * Real.log 2 ≤ m * ((2 * α + 0.0015) * Real.log 2) := by
    have h1 : 2 * ((m : ℝ) * α) + 3 ≤ m * (2 * α + 0.0015) := by linarith only [hM]
    have g := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.log 2 by linarith)
    linarith only [g]
  have hT3' : (2 * α + 0.0015) * Real.log 2 ≤ (2 * (1 / (2 * (N2 : ℝ))) + 0.0015) * 0.6931471808 :=
    mul_le_mul (by linarith) hl2.le (by linarith) (by positivity)
  have hbr : α * (1 - Real.log (2 * α)) + 0.001 * (1 - Real.log (2 * α)) +
      (2 * α + 0.0015) * Real.log 2 + 0.161538 / (2000 * (1 / (2 * (N1 : ℝ)))) ≤
      0.198607 - 0.02208 - 3 * 0.6931471808 / 2000 := by
    linarith [hh, hℓ1, hT3', hnum]
  have hfin := mul_le_mul_of_nonneg_left hbr hm0.le
  linarith only [hT1.trans hGα, hT2, hT3, hfin, hRHS]

/-- Proposition 5.1, small angles `1/m ≤ α ≤ 0.02`.

By Lemma 2.3(a) with `Δ = α`, `n = m`. For `α ≤ 1/2000` the bound is increasing in `α`
and is evaluated at `α = 1/2000`; on `[1/2000, 1/50]` four cells with endpoints `1/(2N)`,
`N ∈ {1000, 960, 500, 200, 25}`, are checked in rational arithmetic (`norm_num`), using
`log N ≤ k log 2 + (N/2^k - 1)`. The smallest margin is `1.8·10⁻⁴`. -/
theorem prop_5_1_small (m : ℕ) (hm : 2000 ≤ m) (α : ℝ) (h1 : 1 / m ≤ α) (h2 : α ≤ 0.02) :
    sudler m α ≤ Real.exp ((K - 0.02208) * m - 3 * Real.log 2) := by
  have hM : (2000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) h1
  have hsud : sudler m α = ∏ r ∈ Finset.Icc 1 m, |2 * Real.sin (π * (r * α))| := by
    unfold sudler
    exact Finset.prod_congr rfl fun r _ => by rw [mul_assoc]
  rw [hsud]
  refine (lemma_2_3a α hα0 (by linarith) m (by omega)).trans (Real.exp_le_exp.mpr ?_)
  rcases le_total α (1 / 2000) with hs | hs
  · -- `α ≤ 1/2000`: monotone up to `1/2000`
    obtain ⟨-, hy1, hℓ0, hℓ, hRHS⟩ := small_angle_terms m hm α h1 (by linarith)
    obtain ⟨hT1, -⟩ := Lambda_div_bounds m α hα0 hy1
    have hG := lemma_2_1.2.2.2.2.2
    have hl2 := Real.log_two_lt_d9
    have hl2' := Real.log_two_gt_d9
    rw [hℓ]
    have hh : α * (1 - Real.log (2 * α)) ≤
        1 / 2000 * (1 + (10 * 0.6931471808 + ((1000 : ℕ) / 2 ^ 10 - 1))) := by
      have hmono := xlog2x_mono hα0.le hs (by norm_num)
      have e : Real.log (2 * (1 / 2000 : ℝ)) = -Real.log ((1000 : ℕ) : ℝ) := by
        rw [show 2 * (1 / 2000 : ℝ) = (((1000 : ℕ) : ℝ))⁻¹ by norm_num, Real.log_inv]
      rw [e] at hmono
      have hLN := log_le_of_pow_two ((1000 : ℕ) : ℝ) (by norm_num) 10
      push_cast at hLN hmono ⊢
      nlinarith [hLN]
    have hT2 : ((m : ℝ) * α + 2) * (-Real.log (2 * α) + 1) ≤
        m * (3 * (α * (1 - Real.log (2 * α)))) := by
      have : (m : ℝ) * α + 2 ≤ 3 * ((m : ℝ) * α) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right this hℓ0]
    have hT3 : (2 * ((m : ℝ) * α) + 3) * Real.log 2 ≤ m * (5 * α * Real.log 2) := by
      have : 2 * ((m : ℝ) * α) + 3 ≤ 5 * ((m : ℝ) * α) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log 2 by linarith)]
    have hla : 5 * α * Real.log 2 ≤ 5 * (1 / 2000) * 0.6931471808 := by
      have := mul_le_mul hs hl2.le (by linarith) (by norm_num)
      nlinarith
    have hnum : (0.161538 : ℝ) + 3 * (1 / 2000 * (1 + (10 * 0.6931471808 + ((1000 : ℝ) / 2 ^ 10 - 1))))
        + 5 * (1 / 2000) * 0.6931471808 ≤ 0.198607 - 0.02208 - 3 * 0.6931471808 / 2000 := by
      norm_num
    have hbr : Gstar + 3 * (α * (1 - Real.log (2 * α))) + 5 * α * Real.log 2 ≤
        0.198607 - 0.02208 - 3 * 0.6931471808 / 2000 := by
      push_cast at hh
      linarith
    have hfin := mul_le_mul_of_nonneg_left hbr hm0.le
    nlinarith [hT1, hT2, hT3, hfin, hRHS]
  · -- `1/2000 ≤ α ≤ 1/50`: four cells
    have h50 : α ≤ 1 / (2 * ((25 : ℕ) : ℝ)) := by norm_num; linarith
    have h2000 : 1 / (2 * ((1000 : ℕ) : ℝ)) ≤ α := by norm_num; linarith
    rcases le_total α (1 / (2 * ((960 : ℕ) : ℝ))) with c1 | c1
    · exact small_angle_cell m hm α h1 1000 960 10 10 (by norm_num) (by norm_num) le_rfl
        h2000 c1 (by norm_num)
    rcases le_total α (1 / (2 * ((500 : ℕ) : ℝ))) with c2 | c2
    · exact small_angle_cell m hm α h1 960 500 10 9 (by norm_num) (by norm_num) (by norm_num)
        c1 c2 (by norm_num)
    rcases le_total α (1 / (2 * ((200 : ℕ) : ℝ))) with c3 | c3
    · exact small_angle_cell m hm α h1 500 200 9 8 (by norm_num) (by norm_num) (by norm_num)
        c2 c3 (by norm_num)
    · exact small_angle_cell m hm α h1 200 25 8 5 (by norm_num) (by norm_num) (by norm_num)
        c3 h50 (by norm_num)


/-- Proposition 5.1, large angles `0.02 ≤ α ≤ 1/2` (Dirichlet with `Q = 400`,
Cases L and S). -/
theorem prop_5_1_large (m : ℕ) (hm : 2000 ≤ m) (α : ℝ) (h1 : 0.02 ≤ α) (h2 : α ≤ 1 / 2) :
    sudler m α ≤ Real.exp ((K - 0.0358) * m - 3 * Real.log 2) := by
  exact prop_5_1_large' m hm α h1 h2

/-- Proposition 5.1: `|P_m(θ)| ≤ e^{φ(θ*) - 0.02208 m}` for `2π/m ≤ |θ| ≤ π`. -/
theorem prop_5_1 (m : ℕ) (hm : 2000 ≤ m) (θ : ℝ)
    (h1 : 2 * π / m ≤ |θ|) (h2 : |θ| ≤ π) :
    ‖P m θ‖ ≤ Real.exp (phi m (thetaStar m) - 0.02208 * m) := by
  have hπ := Real.pi_pos
  have hπne : π ≠ 0 := hπ.ne'
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmne : (m : ℝ) ≠ 0 := hm'.ne'
  -- reduce to the Sudler product at `α = |θ|/2π ∈ [1/m, 1/2]`
  have hnorm : ‖P m θ‖ = sudler m (|θ| / (2 * π)) := by
    have h := norm_P m (θ / (2 * π))
    rw [show 2 * π * (θ / (2 * π)) = θ by field_simp] at h
    rw [h]
    rcases le_total 0 θ with hθ | hθ
    · rw [abs_of_nonneg hθ]
    · rw [abs_of_nonpos hθ, neg_div, sudler_neg]
  have hα1 : 1 / (m : ℝ) ≤ |θ| / (2 * π) := by
    rw [div_le_div_iff₀ hm' (by positivity)]
    have e : 2 * π / m * m = 2 * π := by field_simp <;> ring
    nlinarith [mul_le_mul_of_nonneg_right h1 hm'.le]
  have hα2 : |θ| / (2 * π) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- small or large angle
  have hbound : sudler m (|θ| / (2 * π)) ≤ Real.exp ((K - 0.02208) * m - 3 * Real.log 2) := by
    rcases le_total (|θ| / (2 * π)) 0.02 with h | h
    · exact prop_5_1_small m hm _ hα1 h
    · refine (prop_5_1_large m hm _ h hα2).trans (Real.exp_le_exp.mpr ?_)
      nlinarith
  -- compare with `φ(θ*) ≥ Km - log 2`
  have hphi := phi_thetaStar_ge m (by omega)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [hnorm]
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  linarith

/-- Proposition 5.1, consequence: `R_m ≤ 3·10⁻¹⁵ S_m`. -/
theorem prop_5_1_R (m : ℕ) (hm : 2000 ≤ m) : R m ≤ 3e-15 * S m := by
  have hπ := Real.pi_pos
  have hM : (2000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set B := Real.exp (phi m (thetaStar m) - 0.02208 * m) with hB
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  -- Step 1: `R m ≤ B`, integrating the bound of Proposition 5.1 over `[2π/m, π]`
  have hcont : Continuous fun θ : ℝ => ‖P m θ‖ := by
    unfold P
    exact (continuous_finset_prod _ fun r _ => by fun_prop).norm
  have hle : 2 * π / m ≤ π := by
    rw [div_le_iff₀ hm0]
    nlinarith
  have hint : ∫ θ in (2 * π / m)..π, ‖P m θ‖ ≤ (π - 2 * π / m) * B := by
    have h := intervalIntegral.integral_mono_on hle
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      intervalIntegrable_const (fun θ hθ => by
        have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ.1
        exact prop_5_1 m hm θ (by rw [abs_of_nonneg hθ0]; exact hθ.1)
          (by rw [abs_of_nonneg hθ0]; exact hθ.2))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  have hRB : R m ≤ B := by
    unfold R
    have h2 : 0 ≤ 2 * π / m := by positivity
    calc 1 / π * ∫ θ in (2 * π / m)..π, ‖P m θ‖ ≤ 1 / π * ((π - 2 * π / m) * B) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ ≤ 1 / π * (π * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hB0) (by positivity)
      _ = B := by rw [← mul_assoc, one_div, inv_mul_cancel₀ hπ.ne', one_mul]
  -- Step 2: `π · 0.131906 · m³ ≤ 18·10⁻³⁰ · exp(0.04416 m)` for `m ≥ 2000`
  have hexp : π * 0.131906 * (m : ℝ) ^ 3 ≤ 18e-30 * Real.exp (0.04416 * m) := by
    obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (m : ℝ) - 2000 := ⟨_, rfl⟩
    have hh0 : 0 ≤ h := by rw [hh]; linarith
    have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he88 : (2.718 : ℝ) ^ 88 ≤ Real.exp 88 := by
      rw [show (88 : ℝ) = ((88 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left (by norm_num) he1 88
    have he032 : (1.32 : ℝ) ≤ Real.exp 0.32 := by linarith [Real.add_one_le_exp 0.32]
    have hcube : ((m : ℝ) / 2000) ^ 3 ≤ Real.exp (0.04416 * h) := by
      have h1 : (m : ℝ) / 2000 ≤ Real.exp (h / 2000) := by
        have := Real.add_one_le_exp (h / 2000)
        have e : (m : ℝ) / 2000 = h / 2000 + 1 := by rw [hh]; ring
        linarith
      calc ((m : ℝ) / 2000) ^ 3 ≤ Real.exp (h / 2000) ^ 3 :=
            pow_le_pow_left (by positivity) h1 3
        _ = Real.exp (((3 : ℕ) : ℝ) * (h / 2000)) := (Real.exp_nat_mul _ 3).symm
        _ ≤ Real.exp (0.04416 * h) := Real.exp_le_exp.mpr (by push_cast; nlinarith)
    have hsplit : Real.exp (0.04416 * m) =
        Real.exp 88 * Real.exp 0.32 * Real.exp (0.04416 * h) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hh]
      ring
    have hK : π * 0.131906 * 2000 ^ 3 ≤ 18e-30 * ((2.718 : ℝ) ^ 88 * 1.32) := by
      have hnum : (3.15 : ℝ) * 0.131906 * 2000 ^ 3 ≤ 18e-30 * ((2.718 : ℝ) ^ 88 * 1.32) := by
        norm_num
      nlinarith [Real.pi_lt_d2]
    have hprod : (2.718 : ℝ) ^ 88 * 1.32 ≤ Real.exp 88 * Real.exp 0.32 :=
      mul_le_mul he88 he032 (by norm_num) (Real.exp_pos _).le
    have hpos := Real.exp_pos (0.04416 * h)
    rw [hsplit]
    calc π * 0.131906 * (m : ℝ) ^ 3 = (π * 0.131906 * 2000 ^ 3) * ((m : ℝ) / 2000) ^ 3 := by
          ring
      _ ≤ (18e-30 * ((2.718 : ℝ) ^ 88 * 1.32)) * Real.exp (0.04416 * h) :=
          mul_le_mul hK hcube (by positivity) (by positivity)
      _ = 18e-30 * (((2.718 : ℝ) ^ 88 * 1.32) * Real.exp (0.04416 * h)) := by ring
      _ ≤ 18e-30 * ((Real.exp 88 * Real.exp 0.32) * Real.exp (0.04416 * h)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hpos.le) (by norm_num)
  -- Step 3: `B ≤ 3·10⁻¹⁵ · S m`
  have hA := (prop_3_2 m hm).2.1
  have hApos : 0 < A m := by
    have : (0 : ℝ) < 0.129501 * (m : ℝ) ^ 3 := by positivity
    linarith [hA.1]
  have hEφ := Real.exp_pos (phi m (thetaStar m))
  have hEa := Real.exp_pos (0.02208 * (m : ℝ))
  have hE2 : Real.exp (0.02208 * (m : ℝ)) ^ 2 = Real.exp (0.04416 * m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsq : π / (3e-15 * Real.exp (0.02208 * m)) ≤ Real.sqrt (2 * π / A m) := by
    have hx0 : 0 ≤ π / (3e-15 * Real.exp (0.02208 * m)) := by positivity
    rw [← Real.sqrt_sq hx0]
    apply Real.sqrt_le_sqrt
    rw [div_pow, div_le_div_iff₀ (by positivity) hApos, mul_pow, hE2]
    have h1 : π * A m ≤ 18e-30 * Real.exp (0.04416 * m) := by
      nlinarith [mul_le_mul_of_nonneg_left hA.2 hπ.le, hexp]
    nlinarith [mul_le_mul_of_nonneg_left h1 hπ.le]
  have hS : B ≤ 3e-15 * S m := by
    unfold S
    rw [hB, Real.exp_sub, div_le_iff₀ hEa]
    rw [div_le_iff₀ (by positivity)] at hsq
    have hm1 := mul_le_mul_of_nonneg_left hsq hEφ.le
    rw [show 3e-15 * (Real.exp (phi m (thetaStar m)) / π * Real.sqrt (2 * π / A m)) *
        Real.exp (0.02208 * m) =
        Real.exp (phi m (thetaStar m)) *
          (Real.sqrt (2 * π / A m) * (3e-15 * Real.exp (0.02208 * m))) / π by ring,
      le_div_iff₀ hπ]
    linarith
  exact hRB.trans hS

end MaxCoeff.Analytic
