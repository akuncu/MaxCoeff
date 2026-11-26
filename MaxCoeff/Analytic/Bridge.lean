import MaxCoeff.Analytic.Saddle
import MaxCoeff.Kernel
/-!
# Bridge between the computable coefficients and Mathlib (paper §1, §7.1)

**Status:** this file compiles with Lean v4.15.0 and Mathlib v4.15.0 and is checked by Lean (no `sorry`).
Main results: `M_eq_Mpoly` (the computed `MaxCoeff.M` is the largest coefficient of the
Mathlib polynomial `qPoch m`), `coeff_integral` (integral representation of the
coefficients) and `norm_P` (`‖P m θ‖` is the Sudler product).

Proof plan:
* `step_getD`: one multiplication by `(1 - q^m)` acts on coefficients by
  `a_k ↦ a_k - a_{k-m}`, for *all* `k`, with `getD` returning `0` out of range;
* `coeffs_getD'`: induction on `m`, matching `qPoch (m+1) = qPoch m * (1 - X^(m+1))`
  with `Polynomial.coeff_mul_X_pow'`;
* `M_eq_Mpoly`: both sides are the largest `|coefficient|`, compared by
  `le_antisymm` through `le_maxAbs` and `maxAbs_le`.
-/

open Real Polynomial

namespace MaxCoeff.Analytic

/-! ### Arrays and lists -/

theorem toList_getD (a : Array ℤ) (k : ℕ) : a.toList.getD k 0 = a.getD k 0 := by
  by_cases h : k < a.size
  · simp [List.getD, Array.getD, h]
  · have h' : a.toList.length ≤ k := by simp; omega
    simp [List.getD, Array.getD, h, List.getElem?_eq_none h']

theorem getD_of_lt (l : List ℤ) (i : ℕ) (hi : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD, hi]

/-- Multiplying by `(1 - q^m)`, coefficientwise, for every index `k`. -/
theorem step_getD (a : Array ℤ) (m k : ℕ) :
    (MaxCoeff.step a m).getD k 0 = a.getD k 0 - (if m ≤ k then a.getD (k - m) 0 else 0) := by
  by_cases hk : k < a.size + m
  · simp [MaxCoeff.step, Array.getD, hk]
  · have h1 : ¬k < a.size := by omega
    have h2 : ¬k - m < a.size := by omega
    have h3 : m ≤ k := by omega
    simp [MaxCoeff.step, Array.getD, hk, h1, h2, h3]

theorem le_maxAbs {l : List ℤ} {x : ℤ} (hx : x ∈ l) : x.natAbs ≤ MaxCoeff.maxAbs l := by
  induction l with
  | nil => cases hx
  | cons y t ih =>
    simp only [MaxCoeff.maxAbs, List.foldr_cons] at *
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem maxAbs_le {l : List ℤ} {n : ℕ} (h : ∀ x ∈ l, x.natAbs ≤ n) :
    MaxCoeff.maxAbs l ≤ n := by
  induction l with
  | nil => simp [MaxCoeff.maxAbs]
  | cons y t ih =>
    simp only [MaxCoeff.maxAbs, List.foldr_cons] at *
    exact max_le (h y (List.mem_cons_self _ _))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ### Coefficients -/

theorem coeffs_size (m : ℕ) : (MaxCoeff.coeffs m).size = D m + 1 := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [MaxCoeff.coeffs_succ, MaxCoeff.step, Array.size_ofFn, ih]
    unfold D
    have : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
    omega

theorem qPoch_succ (n : ℕ) : qPoch (n + 1) = qPoch n * (1 - X ^ (n + 1)) :=
  Finset.prod_Icc_succ_top (Nat.le_add_left 1 n) _

theorem coeffs_getD' (m k : ℕ) : (MaxCoeff.coeffs m).getD k 0 = (qPoch m).coeff k := by
  induction m generalizing k with
  | zero =>
    have h0 : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by norm_num)
    rcases k with _ | k
    · simp [MaxCoeff.coeffs, qPoch, h0, Array.getD]
    · simp [MaxCoeff.coeffs, qPoch, h0, Array.getD, Polynomial.coeff_one]
  | succ n ih =>
    rw [MaxCoeff.coeffs_succ, step_getD, ih, ih, qPoch_succ, mul_sub, mul_one,
      Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']

/-- The array computed in core Lean is the coefficient list of `(q;q)_m`. -/
theorem coeffs_getD (m k : ℕ) :
    (MaxCoeff.coeffs m).toList.getD k 0 = (qPoch m).coeff k := by
  rw [toList_getD, coeffs_getD']

/-- The computable `M` agrees with the polynomial definition. -/
theorem M_eq_Mpoly (m : ℕ) : MaxCoeff.M m = Mpoly m := by
  have hlen : (MaxCoeff.coeffs m).toList.length = D m + 1 := by simp [coeffs_size]
  unfold MaxCoeff.M Mpoly
  apply le_antisymm
  · apply maxAbs_le
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [← getD_of_lt _ _ hi, coeffs_getD]
    exact Finset.le_sup (f := fun k => ((qPoch m).coeff k).natAbs)
      (Finset.mem_range.mpr (by omega))
  · apply Finset.sup_le
    intro k hk
    have hk' : k < (MaxCoeff.coeffs m).toList.length := by
      rw [hlen]; exact Finset.mem_range.mp hk
    rw [← coeffs_getD]
    apply le_maxAbs
    rw [getD_of_lt _ _ hk']
    simp

/-! ### Analytic facts -/

/-- Coefficients vanish above the degree `D m`. -/
theorem coeff_eq_zero_of_gt (m N : ℕ) (hN : D m < N) : (qPoch m).coeff N = 0 := by
  have h : ¬N < (MaxCoeff.coeffs m).size := by rw [coeffs_size]; omega
  rw [← coeffs_getD']
  simp [Array.getD, h]

theorem natDegree_qPoch_lt (m : ℕ) : (qPoch m).natDegree < D m + 1 :=
  Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    fun N hN => coeff_eq_zero_of_gt m N hN)

/-- `P_m(θ)` is the polynomial `(q;q)_m` evaluated at `q = e^{iθ}`. -/
theorem P_eq_aeval (m : ℕ) (θ : ℝ) :
    P m θ = Polynomial.aeval (Complex.exp (Complex.I * θ)) (qPoch m) := by
  unfold P qPoch
  rw [map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [map_sub, map_one, map_pow, Polynomial.aeval_X, ← Complex.exp_nat_mul]
  congr 2
  ring

/-- Fourier expansion `P_m(θ) = Σ_{j ≤ D} a_{m,j} e^{ijθ}`. -/
theorem P_eq_sum (m : ℕ) (θ : ℝ) :
    P m θ = ∑ j ∈ Finset.range (D m + 1),
      ((qPoch m).coeff j : ℂ) * Complex.exp (Complex.I * j * θ) := by
  rw [P_eq_aeval, Polynomial.aeval_eq_sum_range' (natDegree_qPoch_lt m)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zsmul_eq_mul, ← Complex.exp_nat_mul]
  congr 2
  ring

/-- Orthogonality: `∫_{-π}^{π} e^{inθ} dθ = 2π [n = 0]`. -/
theorem integral_exp_int (n : ℤ) :
    ∫ θ in (-π)..π, Complex.exp (Complex.I * n * θ) = if n = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    simp
    try (push_cast; ring)
  · have hc : Complex.I * n ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)
    rw [integral_exp_mul_complex hc]
    have h2π : Complex.exp (Complex.I * n * (π : ℝ)) =
        Complex.exp (Complex.I * n * ((-π : ℝ) : ℂ)) := by
      rw [show Complex.I * n * ((π : ℝ) : ℂ) =
          Complex.I * n * ((-π : ℝ) : ℂ) + n * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2π, sub_self, zero_div]

/-- Integral representation `a_{m,k} = (1/2π) ∫_{-π}^{π} P_m(θ) e^{-ikθ} dθ`. -/
theorem coeff_integral (m k : ℕ) :
    (((qPoch m).coeff k : ℤ) : ℂ) =
      (1 / (2 * π)) * ∫ θ in (-π)..π, P m θ * Complex.exp (-(Complex.I * k * θ)) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpt : ∀ θ : ℝ, P m θ * Complex.exp (-(Complex.I * k * θ)) =
      ∑ j ∈ Finset.range (D m + 1), ((qPoch m).coeff j : ℂ) *
        Complex.exp (Complex.I * (((j : ℤ) - k : ℤ) : ℂ) * θ) := by
    intro θ
    rw [P_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finset_sum (fun j _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_int, sub_eq_zero, Nat.cast_inj,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hk
  · field_simp
    try ring
  · rw [mul_zero, coeff_eq_zero_of_gt m k (by omega), Int.cast_zero]

/-- `|P_m(2πα)|` is the Sudler product. -/
theorem norm_P (m : ℕ) (α : ℝ) : ‖P m (2 * π * α)‖ = sudler m α := by
  unfold P sudler
  rw [norm_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [one_sub_exp_I]
  have hw : Complex.I * ((r : ℂ) * ((2 * π * α : ℝ) : ℂ) / 2 - π / 2) =
      ((π * r * α - π / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hz : (r : ℂ) * ((2 * π * α : ℝ) : ℂ) / 2 = ((π * r * α : ℝ) : ℂ) := by push_cast; ring
  rw [hw, hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sin,
    show (2 : ℂ) * ((Real.sin (π * r * α) : ℝ) : ℂ) = ((2 * Real.sin (π * r * α) : ℝ) : ℂ) by
      norm_cast,
    Complex.norm_real, Real.norm_eq_abs]

end MaxCoeff.Analytic
