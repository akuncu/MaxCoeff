import MaxCoeff.Analytic.Saddle
import MaxCoeff.Analytic.Bridge
/-!
# §4 Local analysis and two-sided bounds

**Status:** this file compiles with Lean v4.15.0 and Mathlib v4.15.0 and is checked by Lean (no `sorry`).
It proves Lemma 4.1 (`lemma_4_1`: (i)–(ii) `lemma_4_1_gauss` via Gaussian moments, the Gaussian
Fourier transform and tail bounds; (iii) `lemma_4_1_tail` via the Taylor bound `taylor_window`
and concavity), Lemma 4.2 (`lemma_4_2`, with the explicit hypothesis `j* < m(m+1)/4`) and
Corollary 4.3 (`cor_4_3`, with the paper's constants `0.005533` and `0.004148`).

`R m` is defined with `‖P m θ‖` instead of `e^{φ(θ)}`; the two agree
wherever `P m θ ≠ 0` and this avoids `log 0`.
-/

open Real

namespace MaxCoeff.Analytic

section Constants
variable (m : ℕ)

/-- `λ = 4`. -/
noncomputable def lam : ℝ := 4
noncomputable def σ : ℝ := 1 / Real.sqrt (A m)
noncomputable def δ : ℝ := lam * σ m
noncomputable def a3 : ℝ := |iteratedDeriv 3 (phi m) (thetaStar m)| / 6
noncomputable def b4 : ℝ :=
  (1 / 24) * sSup ((fun t => |iteratedDeriv 4 (phi m) (thetaStar m + t)|) ''
    Set.Icc (-δ m) (δ m))
noncomputable def ρ : ℝ := a3 m * δ m ^ 3 + b4 m * δ m ^ 4
noncomputable def κ : ℝ := lam ^ 2 / 2 - ρ m
/-- `μ₇ = E|Z|⁷ = 48 √(2/π)`. -/
noncomputable def μ7 : ℝ := 48 * Real.sqrt (2 / π)
noncomputable def T1 : ℝ := 3 * b4 m * σ m ^ 4
noncomputable def T2 : ℝ := Real.exp (ρ m) / 2 *
  (15 * a3 m ^ 2 * σ m ^ 6 + 2 * a3 m * b4 m * μ7 * σ m ^ 7 + 105 * b4 m ^ 2 * σ m ^ 8)
noncomputable def T3 : ℝ := Real.exp (-lam ^ 2 / 2) / ((lam / Real.sqrt 2) * Real.sqrt π)
noncomputable def T5 : ℝ := 2 * lam * Real.exp (-κ m) / (κ m * Real.sqrt (2 * π))

/-- `I(j) = ∫_{-δ}^{δ} e^{φ(θ*+t) - φ(θ*)} e^{ijt} dt`. -/
noncomputable def I (j : ℝ) : ℂ :=
  ∫ t in (-δ m)..(δ m),
    Complex.exp (phi m (thetaStar m + t) - phi m (thetaStar m)) * Complex.exp (Complex.I * j * t)

/-- `S_m = e^{φ(θ*)}/π · √(2π/A)`. -/
noncomputable def S : ℝ := Real.exp (phi m (thetaStar m)) / π * Real.sqrt (2 * π / A m)

/-- `R_m = (1/π) ∫_{2π/m}^{π} |P_m(θ)| dθ`. -/
noncomputable def R : ℝ := (1 / π) * ∫ θ in (2 * π / m)..π, ‖P m θ‖

/-- `j* = π/θ* + 1/2`. -/
noncomputable def jstar : ℝ := π / thetaStar m + 1 / 2

end Constants

/-- Hypotheses of Lemma 4.1. Besides the paper's `θ* + δ < 2π/m` and `κ > 0`
we record `δ < θ*` (the window lies inside `(0, 2π/m)`) and `m ≥ 2` (so that
`cos(θ*/2) ≥ 0`); the paper uses both implicitly. -/
def WindowHyp (m : ℕ) : Prop :=
  2 ≤ m ∧ 0 < A m ∧ thetaStar m + δ m < 2 * π / m ∧ δ m < thetaStar m ∧ 0 < κ m


/-! ### Helpers for Lemma 4.2 -/

/-- `|P_m(θ)| ≤ e^{φ(θ)}` for every `θ`; with `log 0 = 0` the right side is
never smaller than the left. -/
theorem norm_P_le_exp_phi (m : ℕ) (θ : ℝ) : ‖P m θ‖ ≤ Real.exp (phi m θ) := by
  have hπ' : π ≠ 0 := Real.pi_pos.ne'
  have h := norm_P m (θ / (2 * π))
  rw [show 2 * π * (θ / (2 * π)) = θ by field_simp] at h
  rw [h]
  unfold sudler phi
  rw [Real.exp_sum]
  apply Finset.prod_le_prod (fun r _ => abs_nonneg _)
  intro r _
  rw [show π * (r : ℝ) * (θ / (2 * π)) = r * θ / 2 by field_simp <;> ring]
  rcases eq_or_ne (|2 * Real.sin (r * θ / 2)|) 0 with h0 | h0
  · rw [h0]; exact (Real.exp_pos _).le
  · exact (Real.exp_log (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))).symm.le

theorem exp_phi_le (m : ℕ) (θ : ℝ) : Real.exp (phi m θ) ≤ 2 ^ m := by
  unfold phi
  rw [Real.exp_sum]
  calc ∏ r ∈ Finset.Icc 1 m, Real.exp (Real.log |2 * Real.sin (r * θ / 2)|)
      ≤ ∏ _r ∈ Finset.Icc 1 m, (2 : ℝ) := by
        apply Finset.prod_le_prod (fun r _ => (Real.exp_pos _).le)
        intro r _
        rcases eq_or_ne (|2 * Real.sin (r * θ / 2)|) 0 with h0 | h0
        · rw [h0, Real.log_zero, Real.exp_zero]; norm_num
        · rw [Real.exp_log (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)), abs_mul, abs_two]
          linarith [Real.abs_sin_le_one (r * θ / 2)]
    _ = 2 ^ m := by rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

theorem measurable_phi (m : ℕ) : Measurable (phi m) := by
  unfold phi
  exact Finset.measurable_sum _ fun r _ => Real.measurable_log.comp
    (by fun_prop : Continuous fun θ : ℝ => |2 * Real.sin (r * θ / 2)|).measurable

/-- `e^{φ - c}` is integrable on every interval (it is bounded by `2^m e^{-c}`). -/
theorem intervalIntegrable_exp_phi_sub (m : ℕ) (c a b : ℝ) :
    IntervalIntegrable (fun θ => Real.exp (phi m θ - c)) MeasureTheory.volume a b := by
  refine (intervalIntegrable_const (c := (2 : ℝ) ^ m * Real.exp (-c))).mono_fun
    (Real.measurable_exp.comp ((measurable_phi m).sub measurable_const)).aestronglyMeasurable ?_
  rw [Filter.EventuallyLE]
  refine Filter.Eventually.of_forall fun θ => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity), sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (exp_phi_le m θ) (Real.exp_pos _).le

theorem continuous_F (m k : ℕ) :
    Continuous fun θ : ℝ => P m θ * Complex.exp (-(Complex.I * k * θ)) := by
  unfold P
  exact (continuous_finset_prod _ fun r _ => by fun_prop).mul (by fun_prop)

/-- Conjugate symmetry of the integrand. -/
theorem F_neg (m k : ℕ) (θ : ℝ) :
    P m (-θ) * Complex.exp (-(Complex.I * k * ((-θ : ℝ) : ℂ))) =
      (starRingEnd ℂ) (P m θ * Complex.exp (-(Complex.I * k * θ))) := by
  rw [map_mul, ← Complex.exp_conj]
  congr 1
  · unfold P
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [map_sub, map_one, ← Complex.exp_conj]
    congr 2
    simp <;> ring
  · congr 1
    simp <;> ring

/-- `a_{m,k} = (1/π) Re ∫_0^π P_m(θ) e^{-ikθ} dθ`. -/
theorem coeff_eq_re (m k : ℕ) :
    ((qPoch m).coeff k : ℝ) =
      (∫ θ in (0 : ℝ)..π, P m θ * Complex.exp (-(Complex.I * k * θ))).re / π := by
  have hπ := Real.pi_pos
  have hπ' : π ≠ 0 := hπ.ne'
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun θ => P m θ * Complex.exp (-(Complex.I * k * θ)) :=
    ⟨_, rfl⟩
  have hcont : Continuous F := by rw [hF]; exact continuous_F m k
  have hneg : ∀ θ, F (-θ) = (starRingEnd ℂ) (F θ) := fun θ => by rw [hF]; exact F_neg m k θ
  have hci := coeff_integral m k
  rw [← hF] at hci ⊢
  have hZ : ∫ θ in (-π)..π, F θ =
      (∫ θ in (0 : ℝ)..π, F θ) + (starRingEnd ℂ) (∫ θ in (0 : ℝ)..π, F θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-π) 0)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 π), add_comm]
    congr 1
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := π) F
    rw [neg_zero] at h1
    rw [← h1]
    simp only [hneg]
    have h2 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 π)
    simpa using h2
  rw [hZ, Complex.add_conj] at hci
  have hre := congrArg Complex.re hci
  simp at hre
  rw [hre]
  field_simp <;> ring

/-! ### Lemma 4.1 -/

/-- On an open set, iterated derivatives within the set agree with the global ones. -/
theorem iteratedDerivWithin_eqOn_of_isOpen {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) :
    ∀ n : ℕ, Set.EqOn (iteratedDerivWithin n f U) (iteratedDeriv n f) U := by
  intro n
  induction n with
  | zero => intro x _; rw [iteratedDerivWithin_zero, iteratedDeriv_zero]
  | succ n ih =>
    intro x hx
    rw [iteratedDerivWithin_succ (hU.uniqueDiffWithinAt hx), iteratedDeriv_succ,
      derivWithin_of_isOpen hU hx]
    exact Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) ih)

/-- If `f` is `C⁵` on an open `U`, then `iteratedDeriv n f` has derivative
`iteratedDeriv (n+1) f` at every point of `U`, for `n < 5`. -/
theorem hasDerivAt_iteratedDeriv_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 5 f U) {n : ℕ} (hn : n < 5) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
  have hd := (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hn)
    hU.uniqueDiffOn).differentiableAt (hU.mem_nhds hx)
  have heq := Filter.eventuallyEq_of_mem (hU.mem_nhds hx)
    (iteratedDerivWithin_eqOn_of_isOpen (f := f) hU n)
  rw [heq.differentiableAt_iff] at hd
  rw [iteratedDeriv_succ]
  exact hd.hasDerivAt

/-- `φ` is `C⁵` on `(0, 2π/m)`. -/
theorem phi_contDiffOn (m : ℕ) : ContDiffOn ℝ 5 (phi m) (Set.Ioo 0 (2 * π / m)) := by
  rw [phi_eq]
  apply ContDiffOn.sum
  intro r hr
  apply ContDiffOn.log
    (contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const 2)) :
      ContDiff ℝ 5 fun θ : ℝ => 2 * Real.sin (r * θ / 2)).contDiffOn
  intro θ hθ
  have hb := arg_bounds hr hθ
  exact mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2).ne'

/-- Taylor's theorem to order 3 with a sharp remainder bound `M T⁴/24`, by four
applications of `image_norm_le_of_norm_deriv_right_le_deriv_boundary`. -/
theorem taylor4_bound {f f1 f2 f3 f4 : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (h0 : ∀ s ∈ Set.Icc 0 T, HasDerivAt f (f1 s) s)
    (h1 : ∀ s ∈ Set.Icc 0 T, HasDerivAt f1 (f2 s) s)
    (h2 : ∀ s ∈ Set.Icc 0 T, HasDerivAt f2 (f3 s) s)
    (h3 : ∀ s ∈ Set.Icc 0 T, HasDerivAt f3 (f4 s) s)
    (hM : ∀ s ∈ Set.Icc 0 T, |f4 s| ≤ M) :
    |f T - f 0 - f1 0 * T - f2 0 * T ^ 2 / 2 - f3 0 * T ^ 3 / 6| ≤ M * T ^ 4 / 24 := by
  have hIco : ∀ x ∈ Set.Ico (0 : ℝ) T, x ∈ Set.Icc (0 : ℝ) T := fun x hx => ⟨hx.1, hx.2.le⟩
  have e3 : ∀ x ∈ Set.Icc (0 : ℝ) T, ‖f3 x - f3 0‖ ≤ M * x := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := f4) (B' := fun _ => M)
      (fun x hx => ((h3 x hx).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun x hx => ((h3 x (hIco x hx)).sub_const (f3 0)).hasDerivWithinAt)
      (by simp) (fun x => ?_) (fun x hx => ?_)
    · simpa using (hasDerivAt_id' x).const_mul M
    · rw [Real.norm_eq_abs]; exact hM x (hIco x hx)
  have e2 : ∀ x ∈ Set.Icc (0 : ℝ) T, ‖f2 x - f2 0 - f3 0 * x‖ ≤ M * x ^ 2 / 2 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f' := fun x => f3 x - f3 0) (B' := fun x => M * x)
      (fun x hx => (((h2 x hx).continuousAt.sub continuousAt_const).sub
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt)
      (fun x hx => ?_) (by simp) (fun x => ?_) (fun x hx => e3 x (hIco x hx))
    · have := ((h2 x (hIco x hx)).sub_const (f2 0)).sub ((hasDerivAt_id' x).const_mul (f3 0))
      exact (this.congr_deriv (by ring)).hasDerivWithinAt
    · have := ((hasDerivAt_pow 2 x).const_mul M).div_const 2
      exact this.congr_deriv (by push_cast; ring)
  have e1 : ∀ x ∈ Set.Icc (0 : ℝ) T,
      ‖f1 x - f1 0 - f2 0 * x - f3 0 * x ^ 2 / 2‖ ≤ M * x ^ 3 / 6 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f' := fun x => f2 x - f2 0 - f3 0 * x) (B' := fun x => M * x ^ 2 / 2)
      (fun x hx => ((((h1 x hx).continuousAt.sub continuousAt_const).sub
        (continuousAt_const.mul continuousAt_id)).sub
        ((continuousAt_const.mul (continuousAt_id.pow 2)).div_const 2)).continuousWithinAt)
      (fun x hx => ?_) (by simp) (fun x => ?_) (fun x hx => e2 x (hIco x hx))
    · have := (((h1 x (hIco x hx)).sub_const (f1 0)).sub ((hasDerivAt_id' x).const_mul (f2 0))).sub
        (((hasDerivAt_pow 2 x).const_mul (f3 0)).div_const 2)
      exact (this.congr_deriv (by push_cast; ring)).hasDerivWithinAt
    · have := ((hasDerivAt_pow 3 x).const_mul M).div_const 6
      exact this.congr_deriv (by push_cast; ring)
  have e0 : ∀ x ∈ Set.Icc (0 : ℝ) T,
      ‖f x - f 0 - f1 0 * x - f2 0 * x ^ 2 / 2 - f3 0 * x ^ 3 / 6‖ ≤ M * x ^ 4 / 24 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f' := fun x => f1 x - f1 0 - f2 0 * x - f3 0 * x ^ 2 / 2) (B' := fun x => M * x ^ 3 / 6)
      (fun x hx => (((((h0 x hx).continuousAt.sub continuousAt_const).sub
        (continuousAt_const.mul continuousAt_id)).sub
        ((continuousAt_const.mul (continuousAt_id.pow 2)).div_const 2)).sub
        ((continuousAt_const.mul (continuousAt_id.pow 3)).div_const 6)).continuousWithinAt)
      (fun x hx => ?_) (by simp) (fun x => ?_) (fun x hx => e1 x (hIco x hx))
    · have := ((((h0 x (hIco x hx)).sub_const (f 0)).sub
        ((hasDerivAt_id' x).const_mul (f1 0))).sub
        (((hasDerivAt_pow 2 x).const_mul (f2 0)).div_const 2)).sub
        (((hasDerivAt_pow 3 x).const_mul (f3 0)).div_const 6)
      exact (this.congr_deriv (by push_cast; ring)).hasDerivWithinAt
    · have := ((hasDerivAt_pow 4 x).const_mul M).div_const 24
      exact this.congr_deriv (by push_cast; ring)
  have := e0 T ⟨hT, le_rfl⟩
  rwa [Real.norm_eq_abs] at this

/-- Taylor expansion of `φ` at `θ*` on the window `|t| ≤ δ`, using `φ'(θ*) = 0`:
the remainder after the quadratic and cubic terms is at most `b₄ t⁴`. -/
theorem taylor_window (m : ℕ) (h : WindowHyp m) (t : ℝ) (ht : |t| ≤ δ m) :
    |phi m (thetaStar m + t) - phi m (thetaStar m) -
      iteratedDeriv 2 (phi m) (thetaStar m) * t ^ 2 / 2 -
      iteratedDeriv 3 (phi m) (thetaStar m) * t ^ 3 / 6| ≤ b4 m * t ^ 4 := by
  obtain ⟨hm2, hA, hwin, hδθ, hκ⟩ := h
  have hm1 : 1 ≤ m := by omega
  have hUo : IsOpen (Set.Ioo (0 : ℝ) (2 * π / m)) := isOpen_Ioo
  obtain ⟨hθU, hmax⟩ := thetaStar_spec m hm1
  have hD : ∀ n, n < 5 → ∀ x ∈ Set.Ioo (0 : ℝ) (2 * π / m),
      HasDerivAt (iteratedDeriv n (phi m)) (iteratedDeriv (n + 1) (phi m) x) x :=
    fun n hn x hx => hasDerivAt_iteratedDeriv_of_contDiffOn hUo (phi_contDiffOn m) hn hx
  have hD1 : iteratedDeriv 1 (phi m) (thetaStar m) = 0 := by
    rw [iteratedDeriv_one]
    exact (hmax.isLocalMax (hUo.mem_nhds hθU)).deriv_eq_zero
  have hwinU : ∀ s, |s| ≤ δ m → thetaStar m + s ∈ Set.Ioo (0 : ℝ) (2 * π / m) := fun s hs =>
    ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
  have hcont4 : ContinuousOn (fun s => |iteratedDeriv 4 (phi m) (thetaStar m + s)|)
      (Set.Icc (-δ m) (δ m)) := by
    intro s hs
    have h4 := (hD 4 (by norm_num) _ (hwinU s (abs_le.mpr ⟨hs.1, hs.2⟩))).continuousAt
    exact (continuous_abs.continuousAt.comp
      (h4.comp (continuousAt_const.add continuousAt_id))).continuousWithinAt
  have hbdd := isCompact_Icc.bddAbove_image hcont4
  have hM : ∀ s, |s| ≤ δ m → |iteratedDeriv 4 (phi m) (thetaStar m + s)| ≤ 24 * b4 m := by
    intro s hs
    have := le_csSup hbdd ⟨s, abs_le.mp hs, rfl⟩
    unfold b4
    linarith
  rcases le_total 0 t with htp | htn
  · have hmem : ∀ s ∈ Set.Icc (0 : ℝ) t, thetaStar m + s ∈ Set.Ioo (0 : ℝ) (2 * π / m) :=
      fun s hs => hwinU s (by rw [abs_of_nonneg hs.1]; linarith [hs.2, (abs_le.mp ht).2])
    have key := taylor4_bound (T := t) (M := 24 * b4 m)
      (f := fun s => phi m (thetaStar m + s))
      (f1 := fun s => iteratedDeriv 1 (phi m) (thetaStar m + s))
      (f2 := fun s => iteratedDeriv 2 (phi m) (thetaStar m + s))
      (f3 := fun s => iteratedDeriv 3 (phi m) (thetaStar m + s))
      (f4 := fun s => iteratedDeriv 4 (phi m) (thetaStar m + s)) htp
      (fun s hs => by
        have := (hD 0 (by norm_num) _ (hmem s hs)).comp_const_add (thetaStar m) s
        rwa [iteratedDeriv_zero] at this)
      (fun s hs => (hD 1 (by norm_num) _ (hmem s hs)).comp_const_add (thetaStar m) s)
      (fun s hs => (hD 2 (by norm_num) _ (hmem s hs)).comp_const_add (thetaStar m) s)
      (fun s hs => (hD 3 (by norm_num) _ (hmem s hs)).comp_const_add (thetaStar m) s)
      (fun s hs => hM s (by rw [abs_of_nonneg hs.1]; linarith [hs.2, (abs_le.mp ht).2]))
    simp only [add_zero, hD1, zero_mul, sub_zero] at key
    calc _ ≤ 24 * b4 m * t ^ 4 / 24 := key
      _ = b4 m * t ^ 4 := by ring
  · have hmem : ∀ s ∈ Set.Icc (0 : ℝ) (-t), thetaStar m - s ∈ Set.Ioo (0 : ℝ) (2 * π / m) :=
      fun s hs => by
        rw [sub_eq_add_neg]
        exact hwinU (-s) (by rw [abs_neg, abs_of_nonneg hs.1]; linarith [hs.2, (abs_le.mp ht).1])
    have key := taylor4_bound (T := -t) (M := 24 * b4 m)
      (f := fun s => phi m (thetaStar m - s))
      (f1 := fun s => -iteratedDeriv 1 (phi m) (thetaStar m - s))
      (f2 := fun s => iteratedDeriv 2 (phi m) (thetaStar m - s))
      (f3 := fun s => -iteratedDeriv 3 (phi m) (thetaStar m - s))
      (f4 := fun s => iteratedDeriv 4 (phi m) (thetaStar m - s)) (by linarith)
      (fun s hs => by
        have := (hD 0 (by norm_num) _ (hmem s hs)).comp_const_sub (thetaStar m) s
        rwa [iteratedDeriv_zero] at this)
      (fun s hs => by
        have := ((hD 1 (by norm_num) _ (hmem s hs)).comp_const_sub (thetaStar m) s).neg
        exact this.congr_deriv (by ring))
      (fun s hs => (hD 2 (by norm_num) _ (hmem s hs)).comp_const_sub (thetaStar m) s)
      (fun s hs => by
        have := ((hD 3 (by norm_num) _ (hmem s hs)).comp_const_sub (thetaStar m) s).neg
        exact this.congr_deriv (by ring))
      (fun s hs => by
        have := hM (-s) (by rw [abs_neg, abs_of_nonneg hs.1]; linarith [hs.2, (abs_le.mp ht).1])
        rwa [← sub_eq_add_neg] at this)
    simp only [sub_neg_eq_add, sub_zero, hD1, neg_zero, zero_mul] at key
    calc |phi m (thetaStar m + t) - phi m (thetaStar m) -
          iteratedDeriv 2 (phi m) (thetaStar m) * t ^ 2 / 2 -
          iteratedDeriv 3 (phi m) (thetaStar m) * t ^ 3 / 6|
        = |phi m (thetaStar m + t) - phi m (thetaStar m) -
          iteratedDeriv 2 (phi m) (thetaStar m) * (-t) ^ 2 / 2 -
          -iteratedDeriv 3 (phi m) (thetaStar m) * (-t) ^ 3 / 6| := by ring_nf
      _ ≤ 24 * b4 m * (-t) ^ 4 / 24 := key
      _ = b4 m * t ^ 4 := by ring

/-- Lemma 4.1(iii): the mass of `e^{φ - φ*}` in `(0, 2π/m)` outside the window.
At the window edges `φ - φ* ≤ -λ²/2 + ρ = -κ` (by `taylor_window`), and by
concavity `φ - φ* ≤ -κ |θ - θ*|/δ` beyond them. -/
theorem lemma_4_1_tail (m : ℕ) (h : WindowHyp m) :
    (∫ θ in (0 : ℝ)..(thetaStar m - δ m), Real.exp (phi m θ - phi m (thetaStar m))) +
    (∫ θ in (thetaStar m + δ m)..(2 * π / m), Real.exp (phi m θ - phi m (thetaStar m)))
      ≤ Real.sqrt (2 * π) * σ m * T5 m := by
  have h' := h
  obtain ⟨hm2, hA, hwin, hδθ, hκ⟩ := h
  have hm1 : 1 ≤ m := by omega
  have hπ := Real.pi_pos
  obtain ⟨hθU, hmax⟩ := thetaStar_spec m hm1
  have hσ0 : 0 < σ m := by unfold σ; exact one_div_pos.mpr (Real.sqrt_pos.mpr hA)
  have hδ : δ m = 4 * σ m := by simp only [δ, lam]
  have hδ0 : 0 < δ m := by rw [hδ]; linarith
  have hAσ : A m * σ m ^ 2 = 1 := by
    unfold σ; rw [div_pow, one_pow, Real.sq_sqrt hA.le]; field_simp <;> ring
  have hAδ : A m * δ m ^ 2 = 16 := by rw [hδ]; linear_combination 16 * hAσ
  have hD2 : iteratedDeriv 2 (phi m) (thetaStar m) = -A m := by unfold A; ring
  have hκdef : κ m = 8 - (a3 m * δ m ^ 3 + b4 m * δ m ^ 4) := by unfold κ ρ lam; norm_num
  -- the window edges
  have hedge : ∀ t, |t| = δ m → phi m (thetaStar m + t) - phi m (thetaStar m) ≤ -κ m := by
    intro t ht
    have hT := taylor_window m h' t ht.le
    have h3 : |iteratedDeriv 3 (phi m) (thetaStar m) * t ^ 3 / 6| = a3 m * δ m ^ 3 := by
      unfold a3
      rw [abs_div, abs_mul, abs_pow, ht, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      ring
    have ht2 : t ^ 2 = δ m ^ 2 := by rw [← sq_abs, ht]
    have ht4 : t ^ 4 = δ m ^ 4 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2]; ring
    have hq : iteratedDeriv 2 (phi m) (thetaStar m) * t ^ 2 / 2 = -8 := by
      rw [hD2, ht2]; linarith [hAδ]
    rw [ht4] at hT
    have hle := le_abs_self (iteratedDeriv 3 (phi m) (thetaStar m) * t ^ 3 / 6)
    have hT2 := (abs_le.mp hT).2
    linarith
  have hconc := (lemma_3_1_concave m hm1).concaveOn
  -- the chord bounds beyond the window
  have hright : ∀ θ, thetaStar m + δ m ≤ θ → θ < 2 * π / m →
      phi m θ - phi m (thetaStar m) ≤ -κ m / δ m * (θ - thetaStar m) := by
    intro θ h1 h2
    have hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * π / m) := ⟨by linarith [hθU.1], h2⟩
    have hd : 0 < θ - thetaStar m := by linarith
    obtain ⟨s, hs⟩ : ∃ s, s = δ m / (θ - thetaStar m) := ⟨_, rfl⟩
    have hsd : s * (θ - thetaStar m) = δ m := by rw [hs]; exact div_mul_cancel₀ _ hd.ne'
    have hs0 : 0 < s := by rw [hs]; positivity
    have hs1 : s ≤ 1 := by rw [hs, div_le_one hd]; linarith
    have hc := hconc.2 hθU hθ (by linarith : (0 : ℝ) ≤ 1 - s) hs0.le (by ring)
    simp only [smul_eq_mul] at hc
    rw [show (1 - s) * thetaStar m + s * θ = thetaStar m + δ m by linear_combination hsd] at hc
    have he := hedge (δ m) (abs_of_pos hδ0)
    have hsX : s * (phi m θ - phi m (thetaStar m)) ≤ -κ m := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsX hd.le
    rw [show (θ - thetaStar m) * (s * (phi m θ - phi m (thetaStar m))) =
      δ m * (phi m θ - phi m (thetaStar m)) by
        linear_combination (phi m θ - phi m (thetaStar m)) * hsd] at hmul
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
    linarith
  have hleft : ∀ θ, 0 < θ → θ ≤ thetaStar m - δ m →
      phi m θ - phi m (thetaStar m) ≤ -κ m / δ m * (thetaStar m - θ) := by
    intro θ h1 h2
    have hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * π / m) := ⟨h1, by linarith [hθU.2]⟩
    have hd : 0 < thetaStar m - θ := by linarith
    obtain ⟨s, hs⟩ : ∃ s, s = δ m / (thetaStar m - θ) := ⟨_, rfl⟩
    have hsd : s * (thetaStar m - θ) = δ m := by rw [hs]; exact div_mul_cancel₀ _ hd.ne'
    have hs0 : 0 < s := by rw [hs]; positivity
    have hs1 : s ≤ 1 := by rw [hs, div_le_one hd]; linarith
    have hc := hconc.2 hθU hθ (by linarith : (0 : ℝ) ≤ 1 - s) hs0.le (by ring)
    simp only [smul_eq_mul] at hc
    rw [show (1 - s) * thetaStar m + s * θ = thetaStar m + -δ m by
      linear_combination -hsd] at hc
    have he := hedge (-δ m) (by rw [abs_neg, abs_of_pos hδ0])
    have hsX : s * (phi m θ - phi m (thetaStar m)) ≤ -κ m := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsX hd.le
    rw [show (thetaStar m - θ) * (s * (phi m θ - phi m (thetaStar m))) =
      δ m * (phi m θ - phi m (thetaStar m)) by
        linear_combination (phi m θ - phi m (thetaStar m)) * hsd] at hmul
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
    linarith
  -- integrating the exponential bounds
  have hR : ∫ θ in (thetaStar m + δ m)..(2 * π / m), Real.exp (phi m θ - phi m (thetaStar m)) ≤
      δ m / κ m * Real.exp (-κ m) := by
    have hne : ∀ᵐ θ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), θ ≠ 2 * π / m := by
      rw [MeasureTheory.ae_iff]; simp [Real.volume_singleton]
    have hmono : ∫ θ in (thetaStar m + δ m)..(2 * π / m),
        Real.exp (phi m θ - phi m (thetaStar m)) ≤
        ∫ θ in (thetaStar m + δ m)..(2 * π / m), Real.exp (-κ m / δ m * (θ - thetaStar m)) := by
      apply intervalIntegral.integral_mono_ae_restrict hwin.le
        (intervalIntegrable_exp_phi_sub m _ _ _) (by
          apply Continuous.intervalIntegrable; fun_prop)
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hne] with θ hθa hθ
      exact Real.exp_le_exp.mpr (hright θ hθ.1 (lt_of_le_of_ne hθ.2 hθa))
    have hF : ∀ θ ∈ Set.uIcc (thetaStar m + δ m) (2 * π / m),
        HasDerivAt (fun θ => -(δ m / κ m) * Real.exp (-κ m / δ m * (θ - thetaStar m)))
          (Real.exp (-κ m / δ m * (θ - thetaStar m))) θ := by
      intro θ _
      have := ((((hasDerivAt_id' θ).sub_const (thetaStar m)).const_mul
        (-κ m / δ m)).exp).const_mul (-(δ m / κ m))
      exact this.congr_deriv (by field_simp <;> ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
      apply Continuous.intervalIntegrable; fun_prop)] at hmono
    have e1 : -κ m / δ m * (thetaStar m + δ m - thetaStar m) = -κ m := by field_simp <;> ring
    rw [e1] at hmono
    have h1 := Real.exp_pos (-κ m / δ m * (2 * π / m - thetaStar m))
    have h2 := div_pos hδ0 hκ
    nlinarith
  have hL : ∫ θ in (0 : ℝ)..(thetaStar m - δ m), Real.exp (phi m θ - phi m (thetaStar m)) ≤
      δ m / κ m * Real.exp (-κ m) := by
    have hne : ∀ᵐ θ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), θ ≠ 0 := by
      rw [MeasureTheory.ae_iff]; simp [Real.volume_singleton]
    have hmono : ∫ θ in (0 : ℝ)..(thetaStar m - δ m), Real.exp (phi m θ - phi m (thetaStar m)) ≤
        ∫ θ in (0 : ℝ)..(thetaStar m - δ m), Real.exp (-κ m / δ m * (thetaStar m - θ)) := by
      apply intervalIntegral.integral_mono_ae_restrict (by linarith)
        (intervalIntegrable_exp_phi_sub m _ _ _) (by
          apply Continuous.intervalIntegrable; fun_prop)
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hne] with θ hθ0 hθ
      exact Real.exp_le_exp.mpr (hleft θ (lt_of_le_of_ne hθ.1 (Ne.symm hθ0)) hθ.2)
    have hF : ∀ θ ∈ Set.uIcc 0 (thetaStar m - δ m),
        HasDerivAt (fun θ => δ m / κ m * Real.exp (-κ m / δ m * (thetaStar m - θ)))
          (Real.exp (-κ m / δ m * (thetaStar m - θ))) θ := by
      intro θ _
      have := ((((hasDerivAt_id' θ).const_sub (thetaStar m)).const_mul
        (-κ m / δ m)).exp).const_mul (δ m / κ m)
      exact this.congr_deriv (by field_simp <;> ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
      apply Continuous.intervalIntegrable; fun_prop)] at hmono
    have e1 : -κ m / δ m * (thetaStar m - (thetaStar m - δ m)) = -κ m := by field_simp <;> ring
    rw [e1] at hmono
    have h1 := Real.exp_pos (-κ m / δ m * (thetaStar m - 0))
    have h2 := div_pos hδ0 hκ
    nlinarith
  -- `√(2π) σ T₅ = 2 δ e^{-κ}/κ`
  have hT5 : Real.sqrt (2 * π) * σ m * T5 m = 2 * (δ m / κ m * Real.exp (-κ m)) := by
    have hs : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hκ' : κ m ≠ 0 := hκ.ne'
    unfold T5
    rw [hδ, show lam = 4 from rfl]
    field_simp
    ring
  rw [hT5]
  linarith

/-! ### Gaussian integrals (for Lemma 4.1 (i)–(ii)) -/

/-- `|e^{ix} - 1| ≤ |x|`. -/
theorem norm_exp_I_sub_one_le (x : ℝ) : ‖Complex.exp (Complex.I * x) - 1‖ ≤ |x| := by
  have hπ' : π ≠ 0 := Real.pi_pos.ne'
  have h := norm_one_sub_exp (x / (2 * π))
  rw [show 2 * π * (x / (2 * π)) = x by field_simp] at h
  rw [norm_sub_rev, h, show π * (x / (2 * π)) = x / 2 by field_simp <;> ring, abs_mul, abs_two]
  have := Real.abs_sin_le_abs (x := x / 2)
  rw [abs_div, abs_two] at this
  linarith

/-- Taylor to order 1 with remainder `M T²/2`. -/
theorem taylor2_bound {f f1 f2 : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (h0 : ∀ s ∈ Set.Icc 0 T, HasDerivAt f (f1 s) s)
    (h1 : ∀ s ∈ Set.Icc 0 T, HasDerivAt f1 (f2 s) s)
    (hM : ∀ s ∈ Set.Icc 0 T, |f2 s| ≤ M) :
    |f T - f 0 - f1 0 * T| ≤ M * T ^ 2 / 2 := by
  have hIco : ∀ x ∈ Set.Ico (0 : ℝ) T, x ∈ Set.Icc (0 : ℝ) T := fun x hx => ⟨hx.1, hx.2.le⟩
  have e1 : ∀ x ∈ Set.Icc (0 : ℝ) T, ‖f1 x - f1 0‖ ≤ M * x := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := f2) (B' := fun _ => M)
      (fun x hx => ((h1 x hx).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun x hx => ((h1 x (hIco x hx)).sub_const (f1 0)).hasDerivWithinAt)
      (by simp) (fun x => ?_) (fun x hx => ?_)
    · simpa using (hasDerivAt_id' x).const_mul M
    · rw [Real.norm_eq_abs]; exact hM x (hIco x hx)
  have e0 : ∀ x ∈ Set.Icc (0 : ℝ) T, ‖f x - f 0 - f1 0 * x‖ ≤ M * x ^ 2 / 2 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f' := fun x => f1 x - f1 0) (B' := fun x => M * x)
      (fun x hx => (((h0 x hx).continuousAt.sub continuousAt_const).sub
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt)
      (fun x hx => ?_) (by simp) (fun x => ?_) (fun x hx => e1 x (hIco x hx))
    · have := ((h0 x (hIco x hx)).sub_const (f 0)).sub ((hasDerivAt_id' x).const_mul (f1 0))
      exact (this.congr_deriv (by ring)).hasDerivWithinAt
    · have := ((hasDerivAt_pow 2 x).const_mul M).div_const 2
      exact this.congr_deriv (by push_cast; ring)
  have := e0 T ⟨hT, le_rfl⟩
  rwa [Real.norm_eq_abs] at this

/-- `|e^u - 1 - u| ≤ (u²/2) e^{|u|}`. -/
theorem abs_exp_sub_one_sub_le (u : ℝ) : |Real.exp u - 1 - u| ≤ u ^ 2 / 2 * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · have h := taylor2_bound (f := Real.exp) (f1 := Real.exp) (f2 := Real.exp) (T := u)
      (M := Real.exp u) hu (fun s _ => Real.hasDerivAt_exp s) (fun s _ => Real.hasDerivAt_exp s)
      (fun s hs => by rw [abs_of_pos (Real.exp_pos s)]; exact Real.exp_le_exp.mpr hs.2)
    rw [Real.exp_zero, one_mul] at h
    rw [abs_of_nonneg hu]
    linarith
  · have h := taylor2_bound (f := fun s => Real.exp (-s)) (f1 := fun s => -Real.exp (-s))
      (f2 := fun s => Real.exp (-s)) (T := -u) (M := 1) (by linarith)
      (fun s _ => by
        have := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        exact this.congr_deriv (by ring))
      (fun s _ => by
        have := ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).neg
        exact this.congr_deriv (by ring))
      (fun s hs => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by linarith [hs.1]))
    simp only [neg_neg, neg_zero, Real.exp_zero] at h
    rw [abs_of_nonpos hu]
    have he : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
    have h2 : 0 ≤ u ^ 2 / 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_left he h2
    have e : |Real.exp u - 1 - u| = |Real.exp u - 1 - -1 * -u| := by ring_nf
    rw [e]
    nlinarith [h]

/-- Moments over a symmetric window, bounded by the half-line Gamma integral:
`∫_{-δ}^{δ} |t|ⁿ e^{-bt²} ≤ b^{-(n+1)/2} Γ((n+1)/2)`. -/
theorem window_moment {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (n : ℕ) :
    ∫ t in (-δ)..δ, |t| ^ n * Real.exp (-b * t ^ 2) ≤
      b ^ (-((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => |t| ^ n * Real.exp (-b * t ^ 2) := ⟨_, rfl⟩
  have hFc : Continuous F := by rw [hF]; fun_prop
  have heven : ∀ t, F (-t) = F t := fun t => by rw [hF]; simp
  have hsym : ∫ t in (-δ)..0, F t = ∫ t in (0 : ℝ)..δ, F t := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := δ) F
    rw [neg_zero] at h
    rw [← h]
    simp only [heven]
  have hsplit : ∫ t in (-δ)..δ, F t = 2 * ∫ t in (0 : ℝ)..δ, F t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable (-δ) 0)
      (hFc.intervalIntegrable 0 δ), hsym]
    ring
  have hn1 : (-1 : ℝ) < n := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  have hIoi : MeasureTheory.IntegrableOn F (Set.Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hb hn1).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    rw [hF]
    try simp only []
    rw [abs_of_pos (Set.mem_Ioi.mp ht), Real.rpow_natCast]
  have hle : ∫ t in (0 : ℝ)..δ, F t ≤ ∫ t in Set.Ioi (0 : ℝ), F t := by
    rw [intervalIntegral.integral_of_le hδ]
    apply MeasureTheory.setIntegral_mono_set hIoi
    · exact Filter.Eventually.of_forall fun t => by simp only [Pi.zero_apply, hF]; positivity
    · exact Filter.Eventually.of_forall fun t (ht : t ∈ Set.Ioc 0 δ) => (ht.1 : t ∈ Set.Ioi 0)
  have hval : ∫ t in Set.Ioi (0 : ℝ), F t =
      b ^ (-((n : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
    rw [← integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2) hn1 hb]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    rw [hF]
    try simp only []
    rw [abs_of_pos (Set.mem_Ioi.mp ht), Real.rpow_natCast, Real.rpow_two]
  have hgoal : (∫ t in (-δ)..δ, |t| ^ n * Real.exp (-b * t ^ 2)) = ∫ t in (-δ)..δ, F t := by
    rw [hF]
  rw [hgoal, hsplit]
  linarith

/-- Explicit Gaussian moments over a window, with `b = 1/(2σ²)`. -/
theorem gauss_moments {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ) :
    (∫ t in (-δ)..δ, |t| ^ 0 * Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2)) ≤
        Real.sqrt (2 * π) * σ ∧
    (∫ t in (-δ)..δ, |t| ^ 4 * Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2)) ≤
        3 * Real.sqrt (2 * π) * σ ^ 5 ∧
    (∫ t in (-δ)..δ, |t| ^ 6 * Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2)) ≤
        15 * Real.sqrt (2 * π) * σ ^ 7 ∧
    (∫ t in (-δ)..δ, |t| ^ 7 * Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2)) ≤ 96 * σ ^ 8 ∧
    (∫ t in (-δ)..δ, |t| ^ 8 * Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2)) ≤
        105 * Real.sqrt (2 * π) * σ ^ 9 := by
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2π : Real.sqrt (2 * π) = Real.sqrt 2 * Real.sqrt π := Real.sqrt_mul (by norm_num) π
  have hr0 : 0 ≤ Real.sqrt 2 * σ := mul_nonneg hs0 hσ.le
  -- `(1/(2σ²))^{-(n+1)/2} = (√2 σ)^{n+1}`
  have hpow : ∀ n : ℕ, (1 / (2 * σ ^ 2)) ^ (-((n : ℝ) + 1) / 2) = (Real.sqrt 2 * σ) ^ (n + 1) := by
    intro n
    have hb' : 1 / (2 * σ ^ 2) = ((Real.sqrt 2 * σ) ^ 2)⁻¹ := by
      rw [mul_pow, h2, one_div]
    rw [hb', Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast (Real.sqrt 2 * σ) 2, ← Real.rpow_mul hr0, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := window_moment hb hδ 0
    rw [hpow 0, show (((0 : ℕ) : ℝ) + 1) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
    rw [h2π]
    calc _ ≤ _ := h
      _ = Real.sqrt 2 * Real.sqrt π * σ := by ring
  · have h := window_moment hb hδ 4
    rw [hpow 4, show (((4 : ℕ) : ℝ) + 1) / 2 = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num,
      Real.Gamma_nat_add_half 2, show Nat.doubleFactorial (2 * 2 - 1) = 3 by decide] at h
    rw [h2π]
    calc _ ≤ _ := h
      _ = 3 * (Real.sqrt 2 * Real.sqrt π) * σ ^ 5 := by
          linear_combination (3 * Real.sqrt π * σ ^ 5 * Real.sqrt 2 *
            (Real.sqrt 2 ^ 2 + 2) / 4) * h2
  · have h := window_moment hb hδ 6
    rw [hpow 6, show (((6 : ℕ) : ℝ) + 1) / 2 = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num,
      Real.Gamma_nat_add_half 3, show Nat.doubleFactorial (2 * 3 - 1) = 15 by decide] at h
    rw [h2π]
    calc _ ≤ _ := h
      _ = 15 * (Real.sqrt 2 * Real.sqrt π) * σ ^ 7 := by
          linear_combination (15 * Real.sqrt π * σ ^ 7 * Real.sqrt 2 *
            (Real.sqrt 2 ^ 4 + 2 * Real.sqrt 2 ^ 2 + 4) / 8) * h2
  · have h := window_moment hb hδ 7
    rw [hpow 7, show (((7 : ℕ) : ℝ) + 1) / 2 = ((3 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial 3, show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at h
    calc _ ≤ _ := h
      _ = 96 * σ ^ 8 := by
          linear_combination (6 * σ ^ 8 * (Real.sqrt 2 ^ 6 + 2 * Real.sqrt 2 ^ 4 +
            4 * Real.sqrt 2 ^ 2 + 8)) * h2
  · have h := window_moment hb hδ 8
    rw [hpow 8, show (((8 : ℕ) : ℝ) + 1) / 2 = ((4 : ℕ) : ℝ) + 1 / 2 by norm_num,
      Real.Gamma_nat_add_half 4, show Nat.doubleFactorial (2 * 4 - 1) = 105 by decide] at h
    rw [h2π]
    calc _ ≤ _ := h
      _ = 105 * (Real.sqrt 2 * Real.sqrt π) * σ ^ 9 := by
          linear_combination (105 * Real.sqrt π * σ ^ 9 * Real.sqrt 2 *
            (Real.sqrt 2 ^ 6 + 2 * Real.sqrt 2 ^ 4 + 4 * Real.sqrt 2 ^ 2 + 8) / 16) * h2

/-- An odd function integrates to `0` over a symmetric interval. -/
theorem integral_odd_eq_zero {f : ℝ → ℝ} (hf : ∀ t, f (-t) = -f t) (c : ℝ) :
    ∫ t in (-c)..c, f t = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -c) (b := c) f
  rw [neg_neg] at h
  simp only [hf, intervalIntegral.integral_neg] at h
  linarith

/-- The Fourier transform of the Gaussian: `∫ e^{-bt²} e^{ijt} dt = √(π/b) e^{-j²/(4b)}`. -/
theorem gauss_fourier {b : ℝ} (hb : 0 < b) (j : ℝ) :
    ∫ t : ℝ, (Real.exp (-b * t ^ 2) : ℂ) * Complex.exp (Complex.I * j * t) =
      ((Real.sqrt (π / b) * Real.exp (-(j ^ 2) / (4 * b)) : ℝ) : ℂ) := by
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hre : (-(b : ℂ)).re < 0 := by simp [hb]
  have h := integral_cexp_quadratic hre (Complex.I * j) 0
  have e1 : ∀ t : ℝ, (Real.exp (-b * t ^ 2) : ℂ) * Complex.exp (Complex.I * j * t) =
      Complex.exp (-(b : ℂ) * t ^ 2 + Complex.I * j * t + 0) := fun t => by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [e1]
  rw [h]
  have e2 : (π : ℂ) / -(-(b : ℂ)) = ((π / b : ℝ) : ℂ) := by push_cast; ring
  have e3 : ((π / b : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (π / b) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  have e4 : (0 : ℂ) - (Complex.I * j) ^ 2 / (4 * -(b : ℂ)) = ((-(j ^ 2) / (4 * b) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    field_simp
    try ring
  rw [e2, e3, e4]
  push_cast
  try ring

/-- Gaussian tail: `∫_{(δ,∞)} e^{-bt²} ≤ e^{-bδ²}/(2bδ)`. -/
theorem gauss_tail {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∫ t in Set.Ioi δ, Real.exp (-b * t ^ 2) ≤ Real.exp (-b * δ ^ 2) / (2 * b * δ) := by
  have hint1 := (integrable_exp_neg_mul_sq hb).integrableOn (s := Set.Ioi δ)
  have hint2 := ((integrable_mul_exp_neg_mul_sq hb).const_mul (1 / δ)).integrableOn
    (s := Set.Ioi δ)
  have hmono : ∫ t in Set.Ioi δ, Real.exp (-b * t ^ 2) ≤
      ∫ t in Set.Ioi δ, 1 / δ * (t * Real.exp (-b * t ^ 2)) := by
    apply MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Ioi
    intro t ht
    have ht' : δ < t := ht
    have he := Real.exp_pos (-b * t ^ 2)
    rw [← mul_assoc, one_div_mul_eq_div]
    have : 1 ≤ t / δ := by rw [le_div_iff₀ hδ]; linarith
    nlinarith
  have hFTC : ∫ t in Set.Ioi δ, t * Real.exp (-b * t ^ 2) =
      0 - (-(1 / (2 * b)) * Real.exp (-b * δ ^ 2)) := by
    refine MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun t => -(1 / (2 * b)) * Real.exp (-b * t ^ 2)) ?_ ?_ ?_ ?_
    · exact (continuous_const.mul (Real.continuous_exp.comp
        (by fun_prop : Continuous fun t : ℝ => -b * t ^ 2))).continuousAt.continuousWithinAt
    · intro t _
      have := ((((hasDerivAt_pow 2 t).const_mul (-b))).exp).const_mul (-(1 / (2 * b)))
      exact this.congr_deriv (by field_simp <;> ring)
    · exact (integrable_mul_exp_neg_mul_sq hb).integrableOn
    · have h1 : Filter.Tendsto (fun t : ℝ => b * t ^ 2) Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop hb
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      have h3 := h2.const_mul (-(1 / (2 * b)))
      rw [mul_zero] at h3
      refine h3.congr (fun t => ?_)
      simp only [Function.comp]
      ring_nf
  rw [MeasureTheory.integral_mul_left, hFTC] at hmono
  have hEq : 1 / δ * (0 - (-(1 / (2 * b)) * Real.exp (-b * δ ^ 2))) =
      Real.exp (-b * δ ^ 2) / (2 * b * δ) := by
    field_simp <;> ring
  linarith

set_option maxHeartbeats 4000000 in
/-- Lemma 4.1 (i)–(ii): the Gaussian approximation inside the window.

With `b = 1/(2σ²)` (so `A = 2b`), write `ψ(t) = φ(θ*+t) - φ(θ*)`, `u = ψ + bt²`,
`R₃ = φ⁽³⁾(θ*) t³/6`. Then `e^ψ = e^{-bt²}(1 + R₃ + r)` with `r = e^u - 1 - R₃` and, on
the window, `|r| ≤ K(t) := b₄|t|⁴ + (e^ρ/2)(a₃²|t|⁶ + 2a₃b₄|t|⁷ + b₄²|t|⁸)` by
`taylor_window` and `abs_exp_sub_one_sub_le`. The `R₃` term is odd; the rest is
controlled by `gauss_moments`, `gauss_fourier` and `gauss_tail`. -/
theorem lemma_4_1_gauss (m : ℕ) (h : WindowHyp m) :
    (∀ j : ℝ, ‖I m j‖ ≤ Real.sqrt (2 * π) * σ m * (1 + T1 m + T2 m)) ∧
    (∀ j : ℝ, ‖I m j - Real.sqrt (2 * π) * σ m * Real.exp (-(j ^ 2 * σ m ^ 2) / 2)‖ ≤
      Real.sqrt (2 * π) * σ m * (T1 m + T2 m + T3 + 3 * a3 m * |j| * σ m ^ 4)) := by
  have h' := h
  obtain ⟨hm2, hA, hwin, hδθ, hκ⟩ := h
  have hm1 : 1 ≤ m := by omega
  have hπ := Real.pi_pos
  obtain ⟨hθU, hmax⟩ := thetaStar_spec m hm1
  have hσ0 : 0 < σ m := by unfold σ; exact one_div_pos.mpr (Real.sqrt_pos.mpr hA)
  have hδ : δ m = 4 * σ m := by simp only [δ, lam]
  have hδ0 : 0 < δ m := by rw [hδ]; linarith
  have hAσ : A m * σ m ^ 2 = 1 := by
    unfold σ; rw [div_pow, one_pow, Real.sq_sqrt hA.le]; field_simp <;> ring
  -- `b = 1/(2σ²)`
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = 1 / (2 * σ m ^ 2) := ⟨_, rfl⟩
  have hb : 0 < b := by rw [hbdef]; positivity
  have hAb : A m = 2 * b := by rw [hbdef]; field_simp; linarith [hAσ]
  have hD2 : iteratedDeriv 2 (phi m) (thetaStar m) = -(2 * b) := by unfold A at hAb; linarith
  obtain ⟨D3, hD3⟩ : ∃ D3 : ℝ, D3 = iteratedDeriv 3 (phi m) (thetaStar m) := ⟨_, rfl⟩
  have ha3 : a3 m = |D3| / 6 := by unfold a3; rw [hD3]
  have ha30 : 0 ≤ a3 m := by rw [ha3]; positivity
  -- the window
  have hUo : IsOpen (Set.Ioo (0 : ℝ) (2 * π / m)) := isOpen_Ioo
  have hwinU : ∀ t ∈ Set.Icc (-δ m) (δ m), thetaStar m + t ∈ Set.Ioo (0 : ℝ) (2 * π / m) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hφc : ContinuousOn (fun t => phi m (thetaStar m + t)) (Set.Icc (-δ m) (δ m)) := by
    intro t ht
    have := (phi_contDiffOn m).continuousOn.continuousAt (hUo.mem_nhds (hwinU t ht))
    exact (this.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have hIcc : Set.uIcc (-δ m) (δ m) = Set.Icc (-δ m) (δ m) := Set.uIcc_of_le (by linarith)
  -- the pieces
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => Real.exp (-b * t ^ 2) := ⟨_, rfl⟩
  obtain ⟨R3, hR3⟩ : ∃ R3 : ℝ → ℝ, R3 = fun t => D3 * t ^ 3 / 6 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun t => b4 m * |t| ^ 4 + Real.exp (ρ m) / 2 *
      (a3 m ^ 2 * |t| ^ 6 + 2 * a3 m * b4 m * |t| ^ 7 + b4 m ^ 2 * |t| ^ 8) := ⟨_, rfl⟩
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hR3c : Continuous R3 := by rw [hR3]; fun_prop
  have hKc : Continuous K := by rw [hK]; fun_prop
  have hg0 : ∀ t, 0 < g t := fun t => by rw [hg]; exact Real.exp_pos _
  -- `b₄ ≥ 0`
  have hb40 : 0 ≤ b4 m := by
    have hT := taylor_window m h' (δ m) (by rw [abs_of_pos hδ0])
    have := (abs_nonneg _).trans hT
    nlinarith [pow_pos hδ0 4]
  -- the remainder bound on the window
  have hrem : ∀ t ∈ Set.Icc (-δ m) (δ m),
      |Real.exp (phi m (thetaStar m + t) - phi m (thetaStar m) + b * t ^ 2) - 1 - R3 t| ≤ K t := by
    intro t ht
    have hTay := taylor_window m h' t (abs_le.mpr ⟨ht.1, ht.2⟩)
    rw [hD2, ← hD3] at hTay
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = phi m (thetaStar m + t) - phi m (thetaStar m) + b * t ^ 2 :=
      ⟨_, rfl⟩
    rw [← hu]
    have hu3 : |u - R3 t| ≤ b4 m * |t| ^ 4 := by
      rw [hu, hR3]
      try simp only []
      have e : phi m (thetaStar m + t) - phi m (thetaStar m) + b * t ^ 2 - D3 * t ^ 3 / 6 =
          phi m (thetaStar m + t) - phi m (thetaStar m) - -(2 * b) * t ^ 2 / 2 -
            D3 * t ^ 3 / 6 := by ring
      rw [e, show |t| ^ 4 = t ^ 4 by rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring]
      exact hTay
    have hR3abs : |R3 t| = a3 m * |t| ^ 3 := by
      rw [hR3, ha3]
      try simp only []
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      ring
    have hX : |u| ≤ a3 m * |t| ^ 3 + b4 m * |t| ^ 4 := by
      calc |u| = |(u - R3 t) + R3 t| := by ring_nf
        _ ≤ |u - R3 t| + |R3 t| := abs_add _ _
        _ ≤ _ := by rw [hR3abs]; linarith
    have hX0 : 0 ≤ a3 m * |t| ^ 3 + b4 m * |t| ^ 4 := by positivity
    have htδ : |t| ≤ δ m := abs_le.mpr ⟨ht.1, ht.2⟩
    have hXρ : a3 m * |t| ^ 3 + b4 m * |t| ^ 4 ≤ ρ m := by
      unfold ρ
      have h3 := pow_le_pow_left (abs_nonneg t) htδ 3
      have h4 := pow_le_pow_left (abs_nonneg t) htδ 4
      linarith only [mul_le_mul_of_nonneg_left h3 ha30, mul_le_mul_of_nonneg_left h4 hb40]
    have hE := abs_exp_sub_one_sub_le u
    have hu2 : u ^ 2 ≤ (a3 m * |t| ^ 3 + b4 m * |t| ^ 4) ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left (abs_nonneg u) hX 2
    have heu : Real.exp |u| ≤ Real.exp (ρ m) := Real.exp_le_exp.mpr (hX.trans hXρ)
    have hEb : u ^ 2 / 2 * Real.exp |u| ≤
        (a3 m * |t| ^ 3 + b4 m * |t| ^ 4) ^ 2 / 2 * Real.exp (ρ m) :=
      mul_le_mul (by linarith) heu (Real.exp_pos _).le (by positivity)
    calc |Real.exp u - 1 - R3 t| = |(u - R3 t) + (Real.exp u - 1 - u)| := by ring_nf
      _ ≤ |u - R3 t| + |Real.exp u - 1 - u| := abs_add _ _
      _ ≤ K t := by
          rw [hK]
          try simp only []
          linarith only [hu3, hE, hEb]
  -- `e^ψ = g (1 + R₃ + r)`
  have hsplit : ∀ t, Real.exp (phi m (thetaStar m + t) - phi m (thetaStar m)) =
      g t + g t * R3 t +
        g t * (Real.exp (phi m (thetaStar m + t) - phi m (thetaStar m) + b * t ^ 2) - 1 - R3 t) := by
    intro t
    rw [hg]
    try simp only []
    rw [show phi m (thetaStar m + t) - phi m (thetaStar m) =
      -b * t ^ 2 + (phi m (thetaStar m + t) - phi m (thetaStar m) + b * t ^ 2) by ring,
      Real.exp_add]
    ring_nf
  -- the integrals of the pieces
  have hmom := gauss_moments hσ0 hδ0.le (δ := δ m)
  rw [← hbdef] at hmom
  obtain ⟨m0, m4, m6, m7, m8⟩ := hmom
  have hgK : ∀ n : ℕ, (fun t => |t| ^ n * Real.exp (-b * t ^ 2)) =
      fun t => |t| ^ n * g t := fun n => by rw [hg]
  have hint : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable f MeasureTheory.volume (-δ m) (δ m) := fun f hf => hf.intervalIntegrable _ _
  have hR3odd : ∫ t in (-δ m)..(δ m), g t * R3 t = 0 := by
    apply integral_odd_eq_zero
    intro t
    rw [hg, hR3]
    try simp only []
    ring
  have hg_le : ∫ t in (-δ m)..(δ m), g t ≤ Real.sqrt (2 * π) * σ m := by
    have := m0
    simp only [pow_zero, one_mul] at this
    rw [hg]
    exact this
  have hμ : Real.sqrt (2 * π) * μ7 = 96 := by
    unfold μ7
    rw [mul_left_comm, ← Real.sqrt_mul (by positivity),
      show 2 * π * (2 / π) = (2 : ℝ) ^ 2 by field_simp; ring, Real.sqrt_sq (by norm_num)]
    norm_num
  have hgK_le : ∫ t in (-δ m)..(δ m), g t * K t ≤
      Real.sqrt (2 * π) * σ m * (T1 m + T2 m) := by
    have hlin : ∫ t in (-δ m)..(δ m), g t * K t =
        b4 m * (∫ t in (-δ m)..(δ m), |t| ^ 4 * Real.exp (-b * t ^ 2)) +
        Real.exp (ρ m) / 2 * (a3 m ^ 2 * (∫ t in (-δ m)..(δ m), |t| ^ 6 * Real.exp (-b * t ^ 2)) +
          2 * a3 m * b4 m * (∫ t in (-δ m)..(δ m), |t| ^ 7 * Real.exp (-b * t ^ 2)) +
          b4 m ^ 2 * (∫ t in (-δ m)..(δ m), |t| ^ 8 * Real.exp (-b * t ^ 2))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
        ← intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop))]
      apply intervalIntegral.integral_congr
      intro t _
      rw [hg, hK]
      try simp only []
      ring
    rw [hlin]
    have hT1 : T1 m = 3 * b4 m * σ m ^ 4 := rfl
    have hT2 : T2 m = Real.exp (ρ m) / 2 *
        (15 * a3 m ^ 2 * σ m ^ 6 + 2 * a3 m * b4 m * μ7 * σ m ^ 7 + 105 * b4 m ^ 2 * σ m ^ 8) := rfl
    rw [hT1, hT2]
    have he0 : 0 ≤ Real.exp (ρ m) / 2 := by positivity
    have k4 := mul_le_mul_of_nonneg_left m4 hb40
    have k6 := mul_le_mul_of_nonneg_left m6 (by positivity : 0 ≤ Real.exp (ρ m) / 2 * a3 m ^ 2)
    have k7 := mul_le_mul_of_nonneg_left m7
      (by positivity : 0 ≤ Real.exp (ρ m) / 2 * (2 * a3 m * b4 m))
    have k8 := mul_le_mul_of_nonneg_left m8 (by positivity : 0 ≤ Real.exp (ρ m) / 2 * b4 m ^ 2)
    have hμ' : Real.sqrt (2 * π) * σ m * (Real.exp (ρ m) / 2 * (2 * a3 m * b4 m * μ7 * σ m ^ 7)) =
        Real.exp (ρ m) / 2 * (2 * a3 m * b4 m) * (96 * σ m ^ 8) := by
      rw [← hμ]; ring
    nlinarith [k4, k6, k7, k8, hμ']
  -- the integrand of `I`, and its norm
  have hIdef : ∀ j : ℝ, I m j = ∫ t in (-δ m)..(δ m),
      (Real.exp (phi m (thetaStar m + t) - phi m (thetaStar m)) : ℂ) *
        Complex.exp (Complex.I * j * t) := by
    intro j
    unfold I
    apply intervalIntegral.integral_congr
    intro t _
    try simp only []
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  have hnormE : ∀ j t : ℝ, ‖Complex.exp (Complex.I * j * t)‖ = 1 := fun j t => by
    rw [show Complex.I * (j : ℂ) * t = ((j * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hψc : ContinuousOn (fun t => Real.exp (phi m (thetaStar m + t) - phi m (thetaStar m)))
      (Set.Icc (-δ m) (δ m)) := (hφc.sub continuousOn_const).rexp
  have hψint : IntervalIntegrable (fun t => Real.exp (phi m (thetaStar m + t) - phi m (thetaStar m)))
      MeasureTheory.volume (-δ m) (δ m) := by
    apply ContinuousOn.intervalIntegrable
    rw [hIcc]; exact hψc
  -- the pointwise bound `e^ψ ≤ g + g R₃ + g K`
  have hψle : ∀ t ∈ Set.Icc (-δ m) (δ m),
      Real.exp (phi m (thetaStar m + t) - phi m (thetaStar m)) ≤ g t + g t * R3 t + g t * K t := by
    intro t ht
    rw [hsplit t]
    have := mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (hrem t ht)) (hg0 t).le
    linarith
  -- `∫ e^ψ ≤ √(2π)σ(1 + T₁ + T₂)`
  have hψ_le : ∫ t in (-δ m)..(δ m), Real.exp (phi m (thetaStar m + t) - phi m (thetaStar m)) ≤
      Real.sqrt (2 * π) * σ m * (1 + T1 m + T2 m) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith) hψint
      (((hint _ hgc).add (hint _ (hgc.mul hR3c))).add (hint _ (hgc.mul hKc))) hψle
    rw [intervalIntegral.integral_add ((hint _ hgc).add (hint _ (hgc.mul hR3c)))
      (hint _ (hgc.mul hKc)), intervalIntegral.integral_add (hint _ hgc)
      (hint _ (hgc.mul hR3c)), hR3odd] at hmono
    nlinarith [hg_le, hgK_le]
  constructor
  · /- (i) -/
    intro j
    rw [hIdef j]
    calc ‖∫ t in (-δ m)..(δ m), (Real.exp (phi m (thetaStar m + t) - phi m (thetaStar m)) : ℂ) *
          Complex.exp (Complex.I * j * t)‖
        ≤ ∫ t in (-δ m)..(δ m), ‖(Real.exp (phi m (thetaStar m + t) - phi m (thetaStar m)) : ℂ) *
          Complex.exp (Complex.I * j * t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = ∫ t in (-δ m)..(δ m), Real.exp (phi m (thetaStar m + t) - phi m (thetaStar m)) := by
          apply intervalIntegral.integral_congr
          intro t _
          try simp only []
          rw [norm_mul, hnormE, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
      _ ≤ _ := hψ_le
  · /- (ii) -/
    intro j
    -- the Gaussian on all of `ℝ`
    obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, G = fun t => (g t : ℂ) * Complex.exp (Complex.I * j * t) :=
      ⟨_, rfl⟩
    have hGc : Continuous G := by rw [hG, hg]; fun_prop
    have hGnorm : ∀ t, ‖G t‖ = g t := fun t => by
      rw [hG]; try simp only []
      rw [norm_mul, hnormE, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hg0 t)]
    have hgint : MeasureTheory.Integrable g := by rw [hg]; exact integrable_exp_neg_mul_sq hb
    have hGint : MeasureTheory.Integrable G :=
      hgint.mono' hGc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => (hGnorm t).le)
    have hfour : ∫ t : ℝ, G t = (Real.sqrt (2 * π) * σ m * Real.exp (-(j ^ 2 * σ m ^ 2) / 2) : ℝ) := by
      rw [hG, hg]
      try simp only []
      rw [gauss_fourier hb j]
      congr 2
      · rw [hbdef, show π / (1 / (2 * σ m ^ 2)) = 2 * π * σ m ^ 2 by field_simp <;> ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hσ0.le]
      · rw [hbdef]; congr 1; field_simp; ring
    -- tails
    have hsplitR := intervalIntegral.integral_Iic_add_Ioi (b := δ m) hGint.integrableOn
      hGint.integrableOn
    have hsubI := intervalIntegral.integral_Iic_sub_Iic (a := -δ m) (b := δ m)
      hGint.integrableOn hGint.integrableOn
    have hA1 : (∫ t in (-δ m)..(δ m), G t) - ∫ t : ℝ, G t =
        -((∫ t in Set.Iic (-δ m), G t) + ∫ t in Set.Ioi (δ m), G t) := by
      rw [← hsubI, ← hsplitR]; ring
    have hgeven : ∀ t, g (-t) = g t := fun t => by rw [hg]; simp
    have htailI : ∫ t in Set.Iic (-δ m), g t = ∫ t in Set.Ioi (δ m), g t := by
      have := integral_comp_neg_Iic (-δ m) g
      rw [neg_neg] at this
      rw [← this]
      simp only [hgeven]
    have hn1 : ‖∫ t in Set.Iic (-δ m), G t‖ ≤ ∫ t in Set.Iic (-δ m), g t :=
      MeasureTheory.norm_integral_le_of_norm_le hgint.integrableOn
        (Filter.Eventually.of_forall fun t => (hGnorm t).le)
    have hn2 : ‖∫ t in Set.Ioi (δ m), G t‖ ≤ ∫ t in Set.Ioi (δ m), g t :=
      MeasureTheory.norm_integral_le_of_norm_le hgint.integrableOn
        (Filter.Eventually.of_forall fun t => (hGnorm t).le)
    have htail := gauss_tail hb hδ0
    rw [show (fun t => Real.exp (-b * t ^ 2)) = g from hg.symm] at htail
    -- `2 · tail bound = √(2π) σ T₃`
    have hT3 : 2 * (Real.exp (-b * δ m ^ 2) / (2 * b * δ m)) ≤
        Real.sqrt (2 * π) * σ m * T3 := by
      have hsπ : 0 < Real.sqrt π := Real.sqrt_pos.mpr hπ
      have hs2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hbδ : -b * δ m ^ 2 = -8 := by rw [hbdef, hδ]; field_simp; ring
      have hL : 2 * (Real.exp (-8) / (2 * b * δ m)) = σ m * Real.exp (-8) / 2 := by
        rw [hbdef, hδ]; field_simp <;> ring
      have e4 : 4 / Real.sqrt 2 * Real.sqrt π = 2 * Real.sqrt 2 * Real.sqrt π := by
        rw [div_mul_eq_mul_div, div_eq_iff hs2p.ne']
        linear_combination (-2 * Real.sqrt π) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have hT3e : T3 = Real.exp (-8) / (2 * Real.sqrt 2 * Real.sqrt π) := by
        unfold T3 lam
        rw [show -(4 : ℝ) ^ 2 / 2 = -8 by norm_num, e4]
      have hR : Real.sqrt (2 * π) * σ m * T3 = σ m * Real.exp (-8) / 2 := by
        rw [hT3e, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) π]
        field_simp <;> ring
      rw [hbδ, hL, hR]
    have hA1n : ‖(∫ t in (-δ m)..(δ m), G t) - ∫ t : ℝ, G t‖ ≤
        Real.sqrt (2 * π) * σ m * T3 := by
      rw [hA1, norm_neg]
      calc ‖(∫ t in Set.Iic (-δ m), G t) + ∫ t in Set.Ioi (δ m), G t‖
          ≤ ‖∫ t in Set.Iic (-δ m), G t‖ + ‖∫ t in Set.Ioi (δ m), G t‖ := norm_add_le _ _
        _ ≤ (∫ t in Set.Iic (-δ m), g t) + ∫ t in Set.Ioi (δ m), g t := add_le_add hn1 hn2
        _ = 2 * ∫ t in Set.Ioi (δ m), g t := by rw [htailI]; ring
        _ ≤ 2 * (Real.exp (-b * δ m ^ 2) / (2 * b * δ m)) := by linarith [htail]
        _ ≤ _ := hT3
    -- decomposition of `I m j`
    obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ, r = fun t =>
        Real.exp (phi m (thetaStar m + t) - phi m (thetaStar m) + b * t ^ 2) - 1 - R3 t :=
      ⟨_, rfl⟩
    have hEint : IntervalIntegrable (fun t => (Real.exp (phi m (thetaStar m + t) -
        phi m (thetaStar m)) : ℂ) * Complex.exp (Complex.I * j * t)) MeasureTheory.volume
        (-δ m) (δ m) := by
      apply ContinuousOn.intervalIntegrable
      rw [hIcc]
      exact (Complex.continuous_ofReal.comp_continuousOn hψc).mul
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * j * t)).continuousOn
    have hGwin : IntervalIntegrable G MeasureTheory.volume (-δ m) (δ m) :=
      hGc.intervalIntegrable _ _
    have hR3e : Continuous fun t : ℝ => ((g t * R3 t : ℝ) : ℂ) * Complex.exp (Complex.I * j * t) := by
      rw [hg, hR3]; fun_prop
    have hdecomp : I m j - (∫ t in (-δ m)..(δ m), G t) -
        (∫ t in (-δ m)..(δ m), ((g t * R3 t : ℝ) : ℂ) * Complex.exp (Complex.I * j * t)) =
        ∫ t in (-δ m)..(δ m), ((g t * r t : ℝ) : ℂ) * Complex.exp (Complex.I * j * t) := by
      rw [hIdef j, ← intervalIntegral.integral_sub hEint hGwin,
        ← intervalIntegral.integral_sub (hEint.sub hGwin) (hR3e.intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [hG, hr]
      rw [hsplit t]
      push_cast
      ring
    -- the remainder term
    have hrem_norm : ‖∫ t in (-δ m)..(δ m), ((g t * r t : ℝ) : ℂ) *
        Complex.exp (Complex.I * j * t)‖ ≤ Real.sqrt (2 * π) * σ m * (T1 m + T2 m) := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
        (f := fun t => ((g t * r t : ℝ) : ℂ) * Complex.exp (Complex.I * j * t))
        (g := fun t => g t * K t) (a := -δ m) (b := δ m) (by
          rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
          refine Filter.Eventually.of_forall fun t ht => ?_
          rw [Set.uIoc_of_le (by linarith)] at ht
          try simp only []
          rw [norm_mul, hnormE, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (hg0 t)]
          refine mul_le_mul_of_nonneg_left ?_ (hg0 t).le
          simp only [hr]
          exact hrem t ⟨ht.1.le, ht.2⟩)
        (hint _ (hgc.mul hKc))
      have hK0 : ∀ t, 0 ≤ g t * K t := fun t => mul_nonneg (hg0 t).le (by rw [hK]; positivity)
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun t _ => hK0 t)] at hbd
      linarith [hgK_le]
    -- the `R₃` term: subtract its (vanishing) real integral and use `|e^{ix} - 1| ≤ |x|`
    have hR3_norm : ‖∫ t in (-δ m)..(δ m), ((g t * R3 t : ℝ) : ℂ) *
        Complex.exp (Complex.I * j * t)‖ ≤ Real.sqrt (2 * π) * σ m * (3 * a3 m * |j| * σ m ^ 4) := by
      have hzero : ∫ t in (-δ m)..(δ m), ((g t * R3 t : ℝ) : ℂ) = 0 := by
        rw [intervalIntegral.integral_ofReal, hR3odd]; simp
      have hcont1 : Continuous fun t : ℝ => ((g t * R3 t : ℝ) : ℂ) := by rw [hg, hR3]; fun_prop
      have hrw : (∫ t in (-δ m)..(δ m), ((g t * R3 t : ℝ) : ℂ) * Complex.exp (Complex.I * j * t)) =
          ∫ t in (-δ m)..(δ m), ((g t * R3 t : ℝ) : ℂ) * (Complex.exp (Complex.I * j * t) - 1) := by
        have hsub := intervalIntegral.integral_sub
          (hR3e.intervalIntegrable (μ := MeasureTheory.volume) (-δ m) (δ m))
          (hcont1.intervalIntegrable (μ := MeasureTheory.volume) (-δ m) (δ m))
        rw [hzero, sub_zero] at hsub
        rw [← hsub]
        apply intervalIntegral.integral_congr
        intro t _
        try simp only []
        ring
      rw [hrw]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
        (f := fun t => ((g t * R3 t : ℝ) : ℂ) * (Complex.exp (Complex.I * j * t) - 1))
        (g := fun t => a3 m * |j| * (|t| ^ 4 * Real.exp (-b * t ^ 2))) (a := -δ m) (b := δ m) (by
          refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
            (Filter.Eventually.of_forall fun t _ => ?_)
          try simp only []
          have he := norm_exp_I_sub_one_le (j * t)
          rw [show Complex.I * ((j * t : ℝ) : ℂ) = Complex.I * j * t by push_cast; ring] at he
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hg0 t)]
          have hR3a : |R3 t| = a3 m * |t| ^ 3 := by
            rw [hR3, ha3]; try simp only []
            rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; ring
          rw [hR3a]
          rw [abs_mul] at he
          have hgt : g t = Real.exp (-b * t ^ 2) := by rw [hg]
          rw [hgt]
          have h1 : 0 ≤ Real.exp (-b * t ^ 2) * (a3 m * |t| ^ 3) := by positivity
          calc Real.exp (-b * t ^ 2) * (a3 m * |t| ^ 3) * ‖Complex.exp (Complex.I * j * t) - 1‖
              ≤ Real.exp (-b * t ^ 2) * (a3 m * |t| ^ 3) * (|j| * |t|) :=
                mul_le_mul_of_nonneg_left he h1
            _ = a3 m * |j| * (|t| ^ 4 * Real.exp (-b * t ^ 2)) := by ring)
        (hint _ (by fun_prop))
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity),
        intervalIntegral.integral_const_mul] at hbd
      have := mul_le_mul_of_nonneg_left m4 (by positivity : 0 ≤ a3 m * |j|)
      nlinarith [hbd, this]
    -- assemble (ii)
    have hfour' : (∫ t : ℝ, G t) = (Real.sqrt (2 * π) : ℂ) * (σ m : ℂ) *
        (Real.exp (-(j ^ 2 * σ m ^ 2) / 2) : ℂ) := by
      rw [hfour, Complex.ofReal_mul, Complex.ofReal_mul]
    have key : I m j - (Real.sqrt (2 * π) : ℂ) * (σ m : ℂ) * (Real.exp (-(j ^ 2 * σ m ^ 2) / 2) : ℂ) =
        ((∫ t in (-δ m)..(δ m), G t) - ∫ t : ℝ, G t) +
        (∫ t in (-δ m)..(δ m), ((g t * R3 t : ℝ) : ℂ) * Complex.exp (Complex.I * j * t)) +
        (∫ t in (-δ m)..(δ m), ((g t * r t : ℝ) : ℂ) * Complex.exp (Complex.I * j * t)) := by
      rw [← hfour', ← hdecomp]; ring
    rw [key]
    calc ‖((∫ t in (-δ m)..(δ m), G t) - ∫ t : ℝ, G t) +
          (∫ t in (-δ m)..(δ m), ((g t * R3 t : ℝ) : ℂ) * Complex.exp (Complex.I * j * t)) +
          (∫ t in (-δ m)..(δ m), ((g t * r t : ℝ) : ℂ) * Complex.exp (Complex.I * j * t))‖
        ≤ ‖(∫ t in (-δ m)..(δ m), G t) - ∫ t : ℝ, G t‖ +
          ‖∫ t in (-δ m)..(δ m), ((g t * R3 t : ℝ) : ℂ) * Complex.exp (Complex.I * j * t)‖ +
          ‖∫ t in (-δ m)..(δ m), ((g t * r t : ℝ) : ℂ) * Complex.exp (Complex.I * j * t)‖ :=
          norm_add₃_le
      _ ≤ _ := by nlinarith [hA1n, hR3_norm, hrem_norm]


set_option maxHeartbeats 4000000 in
/-- Lemma 4.1 (Gaussian window). -/
theorem lemma_4_1 (m : ℕ) (h : WindowHyp m) :
    (∀ j : ℝ, ‖I m j‖ ≤ Real.sqrt (2 * π) * σ m * (1 + T1 m + T2 m)) ∧
    (∀ j : ℝ, ‖I m j - Real.sqrt (2 * π) * σ m * Real.exp (-(j ^ 2 * σ m ^ 2) / 2)‖ ≤
      Real.sqrt (2 * π) * σ m * (T1 m + T2 m + T3 + 3 * a3 m * |j| * σ m ^ 4)) ∧
    ((∫ θ in (0 : ℝ)..(thetaStar m - δ m), Real.exp (phi m θ - phi m (thetaStar m))) +
     (∫ θ in (thetaStar m + δ m)..(2 * π / m), Real.exp (phi m θ - phi m (thetaStar m)))
      ≤ Real.sqrt (2 * π) * σ m * T5 m) := by
  exact ⟨(lemma_4_1_gauss m h).1, (lemma_4_1_gauss m h).2, lemma_4_1_tail m h⟩

set_option maxHeartbeats 4000000 in
/-- Lemma 4.2. The condition `j* < N` (needed so that `k = N - j ∈ [0, D]`)
is used implicitly in the paper and is made an explicit hypothesis here. -/
theorem lemma_4_2 (m : ℕ) (h : WindowHyp m) (hj : jstar m < (m * (m + 1) / 4 : ℝ)) :
    S m * (1 - jstar m ^ 2 * σ m ^ 2 / 2 - thetaStar m ^ 2 / 8 - T1 m - T2 m - T3
        - 3 * a3 m * jstar m * σ m ^ 4 - T5 m) - R m ≤ Mpoly m ∧
    (Mpoly m : ℝ) ≤ S m * (1 + T1 m + T2 m + T5 m) + R m := by
  obtain ⟨hm2, hA, hwin, hδθ, hκ⟩ := h
  obtain ⟨h41, h42, h43⟩ := lemma_4_1 m ⟨hm2, hA, hwin, hδθ, hκ⟩
  have hπ := Real.pi_pos
  have hπ' : π ≠ 0 := hπ.ne'
  have hm1 : 1 ≤ m := by omega
  have hM0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hM2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  obtain ⟨hθ0, hθa⟩ := (thetaStar_spec m hm1).1
  have hσ0 : 0 < σ m := by unfold σ; exact one_div_pos.mpr (Real.sqrt_pos.mpr hA)
  have hδ : δ m = 4 * σ m := by simp only [δ, lam]
  have hδ0 : 0 ≤ δ m := by rw [hδ]; linarith
  have haπ : 2 * π / (m : ℝ) ≤ π := by rw [div_le_iff₀ hM0]; nlinarith
  have ha30 : 0 ≤ a3 m := by unfold a3; positivity
  have hEφ := Real.exp_pos (phi m (thetaStar m))
  -- `S = e^{φ*} √(2π) σ / π`
  have hS : S m = Real.exp (phi m (thetaStar m)) * (Real.sqrt (2 * π) * σ m) / π := by
    unfold S σ
    rw [Real.sqrt_div (by positivity) (A m)]
    ring
  have hK0 : 0 ≤ Real.exp (phi m (thetaStar m)) * (Real.sqrt (2 * π) * σ m) := by positivity
  -- the integrand
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ → ℂ,
      F = fun (k : ℕ) (θ : ℝ) => P m θ * Complex.exp (-(Complex.I * k * θ)) := ⟨_, rfl⟩
  have hFc : ∀ k, Continuous (F k) := fun k => by rw [hF]; exact continuous_F m k
  have hnormF : ∀ k θ, ‖F k θ‖ = ‖P m θ‖ := fun k θ => by
    rw [hF]
    simp only []
    rw [norm_mul, show -(Complex.I * k * θ) = ((-(k * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcoeff : ∀ k : ℕ, ((qPoch m).coeff k : ℝ) = (∫ θ in (0 : ℝ)..π, F k θ).re / π :=
    fun k => by rw [hF]; exact coeff_eq_re m k
  -- the tail `[2π/m, π]`
  have houter : ∀ k, ‖∫ θ in (2 * π / m)..π, F k θ‖ ≤ π * R m := by
    intro k
    calc ‖∫ θ in (2 * π / m)..π, F k θ‖ ≤ ∫ θ in (2 * π / m)..π, ‖F k θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm haπ
      _ = ∫ θ in (2 * π / m)..π, ‖P m θ‖ := by simp_rw [hnormF]
      _ = π * R m := by unfold R; rw [← mul_assoc, mul_one_div, div_self hπ', one_mul]
  -- off the window, inside `(0, 2π/m)`
  have hoff : ∀ k, ‖∫ θ in (0 : ℝ)..(thetaStar m - δ m), F k θ‖ +
      ‖∫ θ in (thetaStar m + δ m)..(2 * π / m), F k θ‖ ≤
      Real.exp (phi m (thetaStar m)) * (Real.sqrt (2 * π) * σ m * T5 m) := by
    intro k
    have hb : ∀ a b : ℝ, a ≤ b → ‖∫ θ in a..b, F k θ‖ ≤ Real.exp (phi m (thetaStar m)) *
        ∫ θ in a..b, Real.exp (phi m θ - phi m (thetaStar m)) := by
      intro a b hab
      calc ‖∫ θ in a..b, F k θ‖ ≤ ∫ θ in a..b, ‖F k θ‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ θ in a..b, Real.exp (phi m (thetaStar m)) *
              Real.exp (phi m θ - phi m (thetaStar m)) := by
            apply intervalIntegral.integral_mono_on hab ((hFc k).norm.intervalIntegrable _ _)
              ((intervalIntegrable_exp_phi_sub m _ a b).const_mul _)
            intro θ _
            rw [hnormF, ← Real.exp_add,
              show phi m (thetaStar m) + (phi m θ - phi m (thetaStar m)) = phi m θ by ring]
            exact norm_P_le_exp_phi m θ
        _ = Real.exp (phi m (thetaStar m)) *
              ∫ θ in a..b, Real.exp (phi m θ - phi m (thetaStar m)) :=
            intervalIntegral.integral_const_mul _ _
    have h1 := hb 0 (thetaStar m - δ m) (by linarith)
    have h2 := hb (thetaStar m + δ m) (2 * π / m) hwin.le
    have h3 := mul_le_mul_of_nonneg_left h43 hEφ.le
    nlinarith
  -- the window, exactly
  have hwinI : ∀ k : ℕ, ∫ θ in (thetaStar m - δ m)..(thetaStar m + δ m), F k θ =
      Real.exp (phi m (thetaStar m)) *
        (Complex.exp (Complex.I * ((((m * (m + 1) / 4 : ℝ) - k) * thetaStar m - m * π / 2 : ℝ) : ℂ)) *
          I m ((m * (m + 1) / 4 : ℝ) - k)) := by
    intro k
    have hshift := intervalIntegral.integral_comp_add_left (F k) (thetaStar m)
      (a := -δ m) (b := δ m)
    rw [show thetaStar m + -δ m = thetaStar m - δ m by ring] at hshift
    rw [← hshift]
    unfold I
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hmem : thetaStar m + t ∈ Set.Ioo 0 (2 * π / m) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [hF]
    rw [lemma_3_1_polar m hm1 _ hmem, Complex.ofReal_exp]
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- the decomposition of `∫_0^π`
  have hdec : ∀ k, ∫ θ in (0 : ℝ)..π, F k θ =
      (∫ θ in (0 : ℝ)..(thetaStar m - δ m), F k θ) +
      (∫ θ in (thetaStar m - δ m)..(thetaStar m + δ m), F k θ) +
      (∫ θ in (thetaStar m + δ m)..(2 * π / m), F k θ) +
      (∫ θ in (2 * π / m)..π, F k θ) := by
    intro k
    have hi := fun a b => (hFc k).intervalIntegrable (μ := MeasureTheory.volume) a b
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (thetaStar m - δ m))
      (hi (thetaStar m - δ m) π)
    have e2 := intervalIntegral.integral_add_adjacent_intervals
      (hi (thetaStar m - δ m) (thetaStar m + δ m)) (hi (thetaStar m + δ m) π)
    have e3 := intervalIntegral.integral_add_adjacent_intervals
      (hi (thetaStar m + δ m) (2 * π / m)) (hi (2 * π / m) π)
    linear_combination -e1 - e2 - e3
  -- `‖e^{iβ}‖ = 1` for real `β`
  have hnexp : ∀ β : ℝ, ‖Complex.exp (Complex.I * (β : ℂ))‖ = 1 := fun β => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I β
  -- the basic two-sided estimate, for every `k`
  have hcore : ∀ k : ℕ, |(∫ θ in (0 : ℝ)..π, F k θ).re -
      Real.exp (phi m (thetaStar m)) *
        (Complex.exp (Complex.I * ((((m * (m + 1) / 4 : ℝ) - k) * thetaStar m - m * π / 2 : ℝ) : ℂ)) *
          I m ((m * (m + 1) / 4 : ℝ) - k)).re| ≤
      Real.exp (phi m (thetaStar m)) * (Real.sqrt (2 * π) * σ m * T5 m) + π * R m := by
    intro k
    rw [hdec k, hwinI k]
    simp only [Complex.add_re]
    rw [Complex.re_ofReal_mul]
    have r1 := Complex.abs_re_le_abs (∫ θ in (0 : ℝ)..(thetaStar m - δ m), F k θ)
    have r2 := Complex.abs_re_le_abs (∫ θ in (thetaStar m + δ m)..(2 * π / m), F k θ)
    have r3 := Complex.abs_re_le_abs (∫ θ in (2 * π / m)..π, F k θ)
    have o1 := hoff k
    have o2 := houter k
    rw [Complex.norm_eq_abs, Complex.norm_eq_abs] at o1
    rw [Complex.norm_eq_abs] at o2
    rw [abs_le] at r1 r2 r3 ⊢
    constructor <;> linarith [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2]
  constructor
  · /- lower bound: a good choice of `k` -/
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℤ, ℓ = round ((m : ℝ) / 4) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = m * π / 2 - 2 * π * ℓ := ⟨_, rfl⟩
    have hcπ : |c| ≤ π := by
      have h := abs_sub_round ((m : ℝ) / 4)
      rw [← hℓ] at h
      have : c = 2 * π * ((m : ℝ) / 4 - ℓ) := by rw [hc]; ring
      rw [this, abs_mul, abs_of_pos (by positivity)]
      nlinarith
    obtain ⟨K, hKdef⟩ : ∃ K : ℤ, K = round ((m * (m + 1) / 4 : ℝ) - c / thetaStar m) := ⟨_, rfl⟩
    obtain ⟨j, hjdef⟩ : ∃ j : ℝ, j = (m * (m + 1) / 4 : ℝ) - K := ⟨_, rfl⟩
    have hjc : |j * thetaStar m - c| ≤ thetaStar m / 2 := by
      have h := abs_sub_round ((m * (m + 1) / 4 : ℝ) - c / thetaStar m)
      rw [← hKdef] at h
      have : j * thetaStar m - c =
          ((m * (m + 1) / 4 : ℝ) - c / thetaStar m - K) * thetaStar m := by
        rw [hjdef]; field_simp; ring
      rw [this, abs_mul, abs_of_pos hθ0]
      have hm := mul_le_mul_of_nonneg_right h hθ0.le
      linarith only [hm]
    have hjbound : |j| ≤ jstar m := by
      have h1 : |j * thetaStar m| ≤ π + thetaStar m / 2 := by
        calc |j * thetaStar m| = |(j * thetaStar m - c) + c| := by ring_nf
          _ ≤ |j * thetaStar m - c| + |c| := abs_add _ _
          _ ≤ π + thetaStar m / 2 := by linarith
      rw [abs_mul, abs_of_pos hθ0] at h1
      unfold jstar
      rw [← le_div_iff₀ hθ0] at h1
      have hθne : thetaStar m ≠ 0 := hθ0.ne'
      rw [show (π + thetaStar m / 2) / thetaStar m = π / thetaStar m + 1 / 2 by
        rw [add_div, div_div, mul_comm (2 : ℝ), ← div_div, div_self hθne]] at h1
      exact h1
    have hjle := (abs_le.mp hjbound)
    have hKpos : (0 : ℝ) < K := by rw [hjdef] at hjle; linarith [hjle.2]
    have hKz : 0 ≤ K := by exact_mod_cast hKpos.le
    have hKD : (K : ℝ) ≤ (m : ℝ) * (m + 1) / 2 := by rw [hjdef] at hjle; linarith [hjle.1]
    obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = K.toNat := ⟨_, rfl⟩
    have hkK : (k : ℝ) = K := by
      rw [hkdef]
      have := Int.toNat_of_nonneg hKz
      exact_mod_cast this
    have hD : ((D m : ℕ) : ℝ) = (m : ℝ) * (m + 1) / 2 := by
      unfold D
      rw [Nat.cast_div (Nat.even_mul_succ_self m).two_dvd (by norm_num)]
      push_cast; ring
    have hkmem : k ∈ Finset.range (D m + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have : (k : ℝ) ≤ (D m : ℝ) := by rw [hkK, hD]; exact hKD
      exact_mod_cast this
    have hjk : (m * (m + 1) / 4 : ℝ) - k = j := by rw [hkK, hjdef]
    -- `cos β ≥ cos(θ*/2) ≥ 1 - θ*²/8`
    have hcosβ : Real.cos (thetaStar m / 2) ≤ Real.cos (j * thetaStar m - m * π / 2) := by
      have e : j * thetaStar m - m * π / 2 = (j * thetaStar m - c) - ℓ * (2 * π) := by
        rw [hc]; ring
      rw [e, Real.cos_sub_int_mul_two_pi, ← Real.cos_abs (j * thetaStar m - c)]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hjc
    have hcc0 : 0 ≤ Real.cos (thetaStar m / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hcc1 : 1 - thetaStar m ^ 2 / 8 ≤ Real.cos (thetaStar m / 2) := by
      have := Real.one_sub_sq_div_two_le_cos (x := thetaStar m / 2)
      nlinarith
    have hcc2 : Real.cos (thetaStar m / 2) ≤ 1 := Real.cos_le_one _
    -- the window term
    have hIG := h42 j
    obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = j ^ 2 * σ m ^ 2 / 2 := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hxdef]; positivity
    have hex : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hex0 := Real.exp_pos (-x)
    have hreW : Real.cos (j * thetaStar m - m * π / 2) * (Real.sqrt (2 * π) * σ m * Real.exp (-x)) -
        Real.sqrt (2 * π) * σ m * (T1 m + T2 m + T3 + 3 * a3 m * |j| * σ m ^ 4) ≤
        (Complex.exp (Complex.I * ((j * thetaStar m - m * π / 2 : ℝ) : ℂ)) * I m j).re := by
      have hsplitc : Complex.exp (Complex.I * ((j * thetaStar m - m * π / 2 : ℝ) : ℂ)) * I m j =
          Complex.exp (Complex.I * ((j * thetaStar m - m * π / 2 : ℝ) : ℂ)) *
            ((Real.sqrt (2 * π) * σ m * Real.exp (-x) : ℝ) : ℂ) +
          Complex.exp (Complex.I * ((j * thetaStar m - m * π / 2 : ℝ) : ℂ)) *
            (I m j - ((Real.sqrt (2 * π) * σ m * Real.exp (-x) : ℝ) : ℂ)) := by ring
      rw [hsplitc, Complex.add_re, Complex.re_mul_ofReal,
        mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      have hn := Complex.abs_re_le_abs (Complex.exp (((j * thetaStar m - m * π / 2 : ℝ) : ℂ) *
        Complex.I) * (I m j - ((Real.sqrt (2 * π) * σ m * Real.exp (-x) : ℝ) : ℂ)))
      have hne : Complex.abs (Complex.exp (((j * thetaStar m - m * π / 2 : ℝ) : ℂ) *
          Complex.I)) = 1 := by
        rw [← Complex.norm_eq_abs]; exact Complex.norm_exp_ofReal_mul_I _
      rw [map_mul, hne, one_mul] at hn
      have hIG' : Complex.abs (I m j - ((Real.sqrt (2 * π) * σ m * Real.exp (-x) : ℝ) : ℂ)) ≤
          Real.sqrt (2 * π) * σ m * (T1 m + T2 m + T3 + 3 * a3 m * |j| * σ m ^ 4) := by
        rw [← Complex.norm_eq_abs, hxdef, show -(j ^ 2 * σ m ^ 2 / 2) = -(j ^ 2 * σ m ^ 2) / 2 by ring]
        push_cast at hIG ⊢
        exact hIG
      linarith [(abs_le.mp hn).1]
    -- `cos β e^{-x} ≥ 1 - θ*²/8 - x`
    have hcosx : 1 - thetaStar m ^ 2 / 8 - x ≤
        Real.cos (j * thetaStar m - m * π / 2) * Real.exp (-x) := by
      have p1 := mul_le_mul_of_nonneg_right hcosβ hex0.le
      have p2 := mul_le_mul_of_nonneg_left hex hcc0
      have p3 := mul_nonneg (sub_nonneg.mpr hcc2) hx0
      nlinarith
    -- assemble
    have hc := hcore k
    rw [hjk] at hc
    have hWre := mul_le_mul_of_nonneg_left hreW hEφ.le
    have hj2 : x ≤ jstar m ^ 2 * σ m ^ 2 / 2 := by
      rw [hxdef]
      have : j ^ 2 ≤ jstar m ^ 2 := by
        rw [← sq_abs j]; exact pow_le_pow_left (abs_nonneg _) hjbound 2
      have := mul_le_mul_of_nonneg_right this (sq_nonneg (σ m))
      linarith
    have hj3 : 3 * a3 m * |j| * σ m ^ 4 ≤ 3 * a3 m * jstar m * σ m ^ 4 := by
      have := mul_le_mul_of_nonneg_left hjbound (by positivity : (0 : ℝ) ≤ 3 * a3 m)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hKx := mul_le_mul_of_nonneg_left hj2 hK0
    have hKj := mul_le_mul_of_nonneg_left hj3 hK0
    have hKc := mul_le_mul_of_nonneg_left hcosx hK0
    have hlow : Real.exp (phi m (thetaStar m)) * (Real.sqrt (2 * π) * σ m) *
        (1 - jstar m ^ 2 * σ m ^ 2 / 2 - thetaStar m ^ 2 / 8 - T1 m - T2 m - T3 -
          3 * a3 m * jstar m * σ m ^ 4 - T5 m) - π * R m ≤ (∫ θ in (0 : ℝ)..π, F k θ).re := by
      rw [abs_le] at hc
      nlinarith [hc.1, hWre, hKx, hKj, hKc]
    have hfin : S m * (1 - jstar m ^ 2 * σ m ^ 2 / 2 - thetaStar m ^ 2 / 8 - T1 m - T2 m - T3 -
        3 * a3 m * jstar m * σ m ^ 4 - T5 m) - R m ≤ ((qPoch m).coeff k : ℝ) := by
      rw [hcoeff k, hS]
      rw [show Real.exp (phi m (thetaStar m)) * (Real.sqrt (2 * π) * σ m) / π *
          (1 - jstar m ^ 2 * σ m ^ 2 / 2 - thetaStar m ^ 2 / 8 - T1 m - T2 m - T3 -
            3 * a3 m * jstar m * σ m ^ 4 - T5 m) - R m =
          (Real.exp (phi m (thetaStar m)) * (Real.sqrt (2 * π) * σ m) *
            (1 - jstar m ^ 2 * σ m ^ 2 / 2 - thetaStar m ^ 2 / 8 - T1 m - T2 m - T3 -
              3 * a3 m * jstar m * σ m ^ 4 - T5 m) - π * R m) / π by field_simp <;> ring]
      exact div_le_div_of_nonneg_right hlow hπ.le
    calc S m * (1 - jstar m ^ 2 * σ m ^ 2 / 2 - thetaStar m ^ 2 / 8 - T1 m - T2 m - T3 -
          3 * a3 m * jstar m * σ m ^ 4 - T5 m) - R m ≤ ((qPoch m).coeff k : ℝ) := hfin
      _ ≤ |((qPoch m).coeff k : ℝ)| := le_abs_self _
      _ = (((qPoch m).coeff k).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      _ ≤ (Mpoly m : ℝ) := by
          unfold Mpoly
          exact_mod_cast Finset.le_sup (f := fun k => ((qPoch m).coeff k).natAbs) hkmem
  · /- upper bound, for every `k` -/
    have hall : ∀ k : ℕ, |((qPoch m).coeff k : ℝ)| ≤ S m * (1 + T1 m + T2 m + T5 m) + R m := by
      intro k
      have hc := hcore k
      have hW : |(Complex.exp (Complex.I * ((((m * (m + 1) / 4 : ℝ) - k) * thetaStar m -
          m * π / 2 : ℝ) : ℂ)) * I m ((m * (m + 1) / 4 : ℝ) - k)).re| ≤
          Real.sqrt (2 * π) * σ m * (1 + T1 m + T2 m) := by
        refine (Complex.abs_re_le_abs _).trans ?_
        rw [map_mul, ← Complex.norm_eq_abs, hnexp, one_mul, ← Complex.norm_eq_abs]
        exact h41 _
      have hWa := abs_le.mp hW
      have hW1 := mul_le_mul_of_nonneg_left hWa.2 hEφ.le
      have hW2 := mul_le_mul_of_nonneg_left hWa.1 hEφ.le
      have htot : |(∫ θ in (0 : ℝ)..π, F k θ).re| ≤
          Real.exp (phi m (thetaStar m)) * (Real.sqrt (2 * π) * σ m) *
            (1 + T1 m + T2 m + T5 m) + π * R m := by
        rw [abs_le] at hc ⊢
        constructor <;> nlinarith [hc.1, hc.2, hW1, hW2]
      rw [hcoeff k, abs_div, abs_of_pos hπ, div_le_iff₀ hπ, hS]
      have e : (Real.exp (phi m (thetaStar m)) * (Real.sqrt (2 * π) * σ m) / π *
          (1 + T1 m + T2 m + T5 m) + R m) * π =
          Real.exp (phi m (thetaStar m)) * (Real.sqrt (2 * π) * σ m) *
            (1 + T1 m + T2 m + T5 m) + π * R m := by
        field_simp <;> ring
      rw [e]
      exact htot
    obtain ⟨k0, hk0, hk0eq⟩ := Finset.exists_mem_eq_sup (Finset.range (D m + 1))
      ⟨0, by simp⟩ (fun k => ((qPoch m).coeff k).natAbs)
    unfold Mpoly
    rw [hk0eq]
    show (((qPoch m).coeff k0).natAbs : ℝ) ≤ _
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hall k0

set_option maxHeartbeats 8000000 in
/-- Corollary 4.3.

With `e = 1/√m` and `s = 2.7788521 ≥ 1/√0.129501`, Proposition 3.2 gives
`σ ≤ s e³`, `a₃ ≤ (0.057737/6) m⁴`, `b₄ ≤ (0.852654/24) m⁵`. Since `m e² = 1`, every
error term of Lemma 4.2 is then at most a polynomial in `e` with nonnegative
coefficients, so it is enough to evaluate at `e₀ = 0.02236068 ≥ 1/√2000`. The
transcendental constants are replaced by rational enclosures:
`π ∈ (3.141592, 3.141593)`, `√π ≥ 1.7724536`, `√2 ≤ 1.4142136`,
`√(2π) ≥ 2.5066280`, `√(2/π) ≤ 0.7978847`, `e^{0.56667} ≤ 1.76238852` (Taylor
with 12 terms), `e^{-8} ≤ 0.00033546263`. The totals are `0.0055322030` and
`0.0041472712`, against the paper's `0.005533` and `0.004148`; both were
checked in exact rational arithmetic before being written here. -/
theorem cor_4_3 (m : ℕ) (hm : 2000 ≤ m) :
    S m * (1 - 0.005533) - R m ≤ Mpoly m ∧ (Mpoly m : ℝ) ≤ S m * (1 + 0.004148) + R m := by
  obtain ⟨⟨hc1, hc2⟩, ⟨hA1, hA2⟩, h3, h4⟩ := prop_3_2 m hm
  have hπ := Real.pi_pos
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have hM : (2000 : ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : (0 : ℝ) < m := by linarith
  have hApos : 0 < A m := by
    have : (0 : ℝ) < 0.129501 * (m : ℝ) ^ 3 := mul_pos (by norm_num) (pow_pos hM0 3)
    linarith
  /- `e = 1/√m` -/
  have hMne : (m : ℝ) ≠ 0 := hM0.ne'
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = 1 / Real.sqrt m := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [hedef]; exact one_div_pos.mpr (Real.sqrt_pos.mpr hM0)
  have hMe : (m : ℝ) * e ^ 2 = 1 := by
    rw [hedef, div_pow, one_pow, Real.sq_sqrt hM0.le]
    field_simp
  have he_le : e ≤ 0.02236068 := by
    have h2 : e ^ 2 ≤ (0.02236068 : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hM (sq_nonneg e)]
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq he0.le, Real.sqrt_sq (by norm_num)] at this
  have hek : ∀ k : ℕ, e ^ k ≤ (0.02236068 : ℝ) ^ k := fun k => pow_le_pow_left he0.le he_le k
  /- `σ ≤ s e³` -/
  have hσ0 : 0 ≤ σ m := by unfold σ; positivity
  have hσ : σ m ≤ e ^ 3 * 2.7788521 := by
    have hA' : 1 ≤ A m * (e ^ 3 * 2.7788521) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hA1 (sq_nonneg (e ^ 3 * 2.7788521))
      have h2 : 0.129501 * (m : ℝ) ^ 3 * (e ^ 3 * 2.7788521) ^ 2 =
          0.129501 * 2.7788521 ^ 2 * ((m : ℝ) * e ^ 2) ^ 3 := by ring
      rw [h2, hMe] at h1
      have h3' : (1 : ℝ) ≤ 0.129501 * 2.7788521 ^ 2 * 1 ^ 3 := by norm_num
      linarith
    have h := Real.sqrt_le_sqrt hA'
    rw [Real.sqrt_one, Real.sqrt_mul hApos.le,
      Real.sqrt_sq (mul_pos (pow_pos he0 3) (by norm_num)).le] at h
    unfold σ
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hApos)]
    linarith
  /- `δ`, `a₃`, `b₄` -/
  have hδ : δ m = 4 * σ m := by simp only [δ, lam]
  have hδ0 : 0 ≤ δ m := by rw [hδ]; linarith
  have ha3 : a3 m ≤ 0.057737 / 6 * (m : ℝ) ^ 4 := by unfold a3; linarith
  have ha30 : 0 ≤ a3 m := by unfold a3; positivity
  have hbd : ∀ y ∈ (fun t => |iteratedDeriv 4 (phi m) (thetaStar m + t)|) ''
      Set.Icc (-δ m) (δ m), y ≤ 0.852654 * (m : ℝ) ^ 5 := by
    rintro _ ⟨t, ht, rfl⟩
    apply h4
    rw [show thetaStar m + t - thetaStar m = t by ring]
    calc |t| ≤ δ m := abs_le.mpr ⟨ht.1, ht.2⟩
      _ = 4 / Real.sqrt (A m) := by rw [hδ]; unfold σ; ring
  have hmem : |iteratedDeriv 4 (phi m) (thetaStar m + 0)| ∈
      (fun t => |iteratedDeriv 4 (phi m) (thetaStar m + t)|) '' Set.Icc (-δ m) (δ m) :=
    ⟨0, ⟨by linarith, hδ0⟩, rfl⟩
  have hb4 : b4 m ≤ 0.852654 / 24 * (m : ℝ) ^ 5 := by
    unfold b4
    have := csSup_le ⟨_, hmem⟩ hbd
    linarith
  have hb40 : 0 ≤ b4 m := by
    unfold b4
    have h1 := le_csSup ⟨_, hbd⟩ hmem
    have h2 := abs_nonneg (iteratedDeriv 4 (phi m) (thetaStar m + 0))
    linarith
  /- `θ*` and `j*` -/
  have hθ0 : 0 < thetaStar m := (thetaStar_spec m (by omega)).1.1
  have hθlo : 2 * π * 0.790624 ≤ (m : ℝ) * thetaStar m := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp hc1
    linarith
  have hθhi : (m : ℝ) * thetaStar m ≤ 2 * π * 0.791829 := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp hc2
    linarith
  have hθid : thetaStar m = (m : ℝ) * thetaStar m * e ^ 2 := by
    calc thetaStar m = thetaStar m * ((m : ℝ) * e ^ 2) := by rw [hMe, mul_one]
      _ = (m : ℝ) * thetaStar m * e ^ 2 := by ring
  have hθe' : thetaStar m ≤ 2 * π * 0.791829 * e ^ 2 := by
    have := mul_le_mul_of_nonneg_right hθhi (sq_nonneg e)
    linarith [hθid]
  have hθe : thetaStar m ≤ 2 * 3.141593 * 0.791829 * e ^ 2 := by
    have := mul_le_mul_of_nonneg_right hpi2.le (sq_nonneg e)
    nlinarith [hθe']
  have hjs : jstar m ≤ (m : ℝ) / 1.581248 + 1 / 2 := by
    unfold jstar
    have : π / thetaStar m ≤ (m : ℝ) / 1.581248 := by
      rw [div_le_div_iff₀ hθ0 (by norm_num)]
      linarith
    linarith
  have hjs0 : 0 ≤ jstar m := by
    unfold jstar
    have := div_nonneg hπ.le hθ0.le
    linarith
  /- the error terms as polynomials in `e` -/
  have hT1 : T1 m ≤ 3 * (0.852654 / 24) * 2.7788521 ^ 4 * e ^ 2 := by
    have h := mul_le_mul hb4 (pow_le_pow_left hσ0 hσ 4) (pow_nonneg hσ0 4) (by positivity)
    calc T1 m = 3 * (b4 m * σ m ^ 4) := by unfold T1; ring
      _ ≤ 3 * (0.852654 / 24 * (m : ℝ) ^ 5 * (e ^ 3 * 2.7788521) ^ 4) := by linarith
      _ = 3 * (0.852654 / 24) * 2.7788521 ^ 4 * e ^ 2 * ((m : ℝ) * e ^ 2) ^ 5 := by ring
      _ = 3 * (0.852654 / 24) * 2.7788521 ^ 4 * e ^ 2 := by rw [hMe]; ring
  have hρ : ρ m ≤ 64 * (0.057737 / 6) * 2.7788521 ^ 3 * e +
      256 * (0.852654 / 24) * 2.7788521 ^ 4 * e ^ 2 := by
    have h1 := mul_le_mul ha3 (pow_le_pow_left hσ0 hσ 3) (pow_nonneg hσ0 3) (by positivity)
    have h2 := mul_le_mul hb4 (pow_le_pow_left hσ0 hσ 4) (pow_nonneg hσ0 4) (by positivity)
    have e1 : 0.057737 / 6 * (m : ℝ) ^ 4 * (e ^ 3 * 2.7788521) ^ 3 =
        0.057737 / 6 * 2.7788521 ^ 3 * e * ((m : ℝ) * e ^ 2) ^ 4 := by ring
    have e2 : 0.852654 / 24 * (m : ℝ) ^ 5 * (e ^ 3 * 2.7788521) ^ 4 =
        0.852654 / 24 * 2.7788521 ^ 4 * e ^ 2 * ((m : ℝ) * e ^ 2) ^ 5 := by ring
    rw [e1, hMe] at h1
    rw [e2, hMe] at h2
    have hr : ρ m = 64 * (a3 m * σ m ^ 3) + 256 * (b4 m * σ m ^ 4) := by
      unfold ρ; rw [hδ]; ring
    rw [hr]
    linarith
  have hρ' : ρ m ≤ 0.56667 := by linarith [he_le, hek 2]
  have hjsb : jstar m ^ 2 * σ m ^ 2 / 2 ≤
      2.7788521 ^ 2 / 2 * (e ^ 2 / 1.581248 ^ 2 + e ^ 4 / 1.581248 + e ^ 6 / 4) := by
    have h := mul_le_mul (pow_le_pow_left hjs0 hjs 2) (pow_le_pow_left hσ0 hσ 2)
      (pow_nonneg hσ0 2) (by positivity)
    have e1 : ((m : ℝ) / 1.581248 + 1 / 2) ^ 2 * (e ^ 3 * 2.7788521) ^ 2 =
        2.7788521 ^ 2 * (e ^ 2 / 1.581248 ^ 2 * ((m : ℝ) * e ^ 2) ^ 2 +
          e ^ 4 / 1.581248 * ((m : ℝ) * e ^ 2) + e ^ 6 / 4) := by ring
    rw [e1, hMe] at h
    linarith
  have hθb : thetaStar m ^ 2 / 8 ≤ (2 * 3.141593 * 0.791829) ^ 2 * e ^ 4 / 8 := by
    have h := pow_le_pow_left hθ0.le hθe 2
    have e1 : (2 * 3.141593 * 0.791829 * e ^ 2) ^ 2 = (2 * 3.141593 * 0.791829) ^ 2 * e ^ 4 := by
      ring
    rw [e1] at h
    linarith
  have ha3j : 3 * a3 m * jstar m * σ m ^ 4 ≤
      3 * (0.057737 / 6) * 2.7788521 ^ 4 * (e ^ 2 / 1.581248 + e ^ 4 / 2) := by
    have h1 := mul_le_mul ha3 hjs hjs0 (by positivity)
    have h2 := mul_le_mul h1 (pow_le_pow_left hσ0 hσ 4) (pow_nonneg hσ0 4) (by positivity)
    have e1 : 0.057737 / 6 * (m : ℝ) ^ 4 * ((m : ℝ) / 1.581248 + 1 / 2) *
        (e ^ 3 * 2.7788521) ^ 4 = 0.057737 / 6 * 2.7788521 ^ 4 *
          (e ^ 2 / 1.581248 * ((m : ℝ) * e ^ 2) ^ 5 + e ^ 4 / 2 * ((m : ℝ) * e ^ 2) ^ 4) := by
      ring
    rw [e1, hMe] at h2
    have : 3 * a3 m * jstar m * σ m ^ 4 = 3 * (a3 m * jstar m * σ m ^ 4) := by ring
    rw [this]
    linarith
  /- certified constants -/
  have hexpρ : Real.exp (ρ m) ≤ 1.76238852 := by
    have hb := Real.exp_bound (x := (0.56667 : ℝ))
      (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 12) (by norm_num)
    have hb' := (abs_le.mp hb).2
    set E := Real.exp (0.56667 : ℝ) with hE
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg] at hb'
    calc Real.exp (ρ m) ≤ E := by rw [hE]; exact Real.exp_le_exp.mpr hρ'
      _ ≤ 1.76238852 := by linarith
  have hexp8 : Real.exp (-8) ≤ 0.00033546263 := by
    have h8 : (2.7182818283 : ℝ) ^ 8 ≤ Real.exp 8 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left (by norm_num) Real.exp_one_gt_d9.le 8
    calc Real.exp (-8) = 1 / Real.exp 8 := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / (2.7182818283 : ℝ) ^ 8 := one_div_le_one_div_of_le (by positivity) h8
      _ ≤ 0.00033546263 := by norm_num
  have hsp : (1.7724536 : ℝ) ≤ Real.sqrt π := by
    rw [show (1.7724536 : ℝ) = Real.sqrt (1.7724536 ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hs2 : Real.sqrt 2 ≤ 1.4142136 := by
    rw [show (1.4142136 : ℝ) = Real.sqrt (1.4142136 ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs2p : (2.5066280 : ℝ) ≤ Real.sqrt (2 * π) := by
    rw [show (2.5066280 : ℝ) = Real.sqrt (2.5066280 ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hs2op : Real.sqrt (2 / π) ≤ 0.7978847 := by
    rw [show (0.7978847 : ℝ) = Real.sqrt (0.7978847 ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hπ]
    nlinarith
  have hμ7 : μ7 ≤ 48 * 0.7978847 := by unfold μ7; linarith
  have hμ70 : 0 ≤ μ7 := by unfold μ7; positivity
  /- `T₂` -/
  have hT2 : T2 m ≤ 1.76238852 / 2 *
      (15 * (0.057737 / 6) ^ 2 * 2.7788521 ^ 6 * 0.02236068 ^ 2 +
        2 * (0.057737 / 6) * (0.852654 / 24) * (48 * 0.7978847) * 2.7788521 ^ 7 *
          0.02236068 ^ 3 +
        105 * (0.852654 / 24) ^ 2 * 2.7788521 ^ 8 * 0.02236068 ^ 4) := by
    have k1 := mul_le_mul (pow_le_pow_left ha30 ha3 2) (pow_le_pow_left hσ0 hσ 6)
      (pow_nonneg hσ0 6) (by positivity)
    have k2a := mul_le_mul ha3 hb4 hb40 (by positivity)
    have k2b := mul_le_mul k2a hμ7 hμ70 (by positivity)
    have k2 := mul_le_mul k2b (pow_le_pow_left hσ0 hσ 7) (pow_nonneg hσ0 7) (by positivity)
    have k3 := mul_le_mul (pow_le_pow_left hb40 hb4 2) (pow_le_pow_left hσ0 hσ 8)
      (pow_nonneg hσ0 8) (by positivity)
    have f1 : (0.057737 / 6 * (m : ℝ) ^ 4) ^ 2 * (e ^ 3 * 2.7788521) ^ 6 =
        (0.057737 / 6) ^ 2 * 2.7788521 ^ 6 * e ^ 2 * ((m : ℝ) * e ^ 2) ^ 8 := by ring
    have f2 : 0.057737 / 6 * (m : ℝ) ^ 4 * (0.852654 / 24 * (m : ℝ) ^ 5) * (48 * 0.7978847) *
        (e ^ 3 * 2.7788521) ^ 7 = (0.057737 / 6) * (0.852654 / 24) * (48 * 0.7978847) *
          2.7788521 ^ 7 * e ^ 3 * ((m : ℝ) * e ^ 2) ^ 9 := by ring
    have f3 : (0.852654 / 24 * (m : ℝ) ^ 5) ^ 2 * (e ^ 3 * 2.7788521) ^ 8 =
        (0.852654 / 24) ^ 2 * 2.7788521 ^ 8 * e ^ 4 * ((m : ℝ) * e ^ 2) ^ 10 := by ring
    rw [f1, hMe] at k1
    rw [f2, hMe] at k2
    rw [f3, hMe] at k3
    have hbr0 : 0 ≤ 15 * a3 m ^ 2 * σ m ^ 6 + 2 * a3 m * b4 m * μ7 * σ m ^ 7 +
        105 * b4 m ^ 2 * σ m ^ 8 := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha30)
        hb40) hμ70) (pow_nonneg hσ0 7)
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) (sq_nonneg (a3 m)))
        (pow_nonneg hσ0 6)
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 105) (sq_nonneg (b4 m)))
        (pow_nonneg hσ0 8)
      linarith
    have hbr : 15 * a3 m ^ 2 * σ m ^ 6 + 2 * a3 m * b4 m * μ7 * σ m ^ 7 +
        105 * b4 m ^ 2 * σ m ^ 8 ≤
        15 * (0.057737 / 6) ^ 2 * 2.7788521 ^ 6 * 0.02236068 ^ 2 +
        2 * (0.057737 / 6) * (0.852654 / 24) * (48 * 0.7978847) * 2.7788521 ^ 7 *
          0.02236068 ^ 3 +
        105 * (0.852654 / 24) ^ 2 * 2.7788521 ^ 8 * 0.02236068 ^ 4 := by
      have r2 : 2 * a3 m * b4 m * μ7 * σ m ^ 7 = 2 * (a3 m * b4 m * μ7 * σ m ^ 7) := by ring
      have r1 : 15 * a3 m ^ 2 * σ m ^ 6 = 15 * (a3 m ^ 2 * σ m ^ 6) := by ring
      have r3 : 105 * b4 m ^ 2 * σ m ^ 8 = 105 * (b4 m ^ 2 * σ m ^ 8) := by ring
      rw [r1, r2, r3]
      have := hek 2
      have := hek 3
      have := hek 4
      nlinarith
    unfold T2
    exact mul_le_mul (by linarith [hexpρ]) hbr hbr0 (by norm_num)
  /- `T₃` -/
  have hT3 : T3 ≤ 0.00033546263 / (4 / 1.4142136 * 1.7724536) := by
    have hE : Real.exp (-lam ^ 2 / 2) = Real.exp (-8) := by norm_num [lam]
    unfold T3
    rw [hE]
    have hd1 : 4 / 1.4142136 ≤ 4 / Real.sqrt 2 :=
      div_le_div (by norm_num) le_rfl (Real.sqrt_pos.mpr two_pos) hs2
    have hd : 4 / 1.4142136 * 1.7724536 ≤ 4 / Real.sqrt 2 * Real.sqrt π :=
      mul_le_mul hd1 hsp (by norm_num) (by positivity)
    have hlam : lam = 4 := rfl
    rw [hlam]
    exact div_le_div (by norm_num) hexp8 (by norm_num) hd
  /- `T₅` -/
  have hκ : κ m = 8 - ρ m := by unfold κ lam; norm_num
  have hκlo : 8 - 0.56667 ≤ κ m := by rw [hκ]; linarith
  have hT5 : T5 m ≤ 8 * (1.76238852 * 0.00033546263) / ((8 - 0.56667) * 2.5066280) := by
    have hexpκ : Real.exp (-κ m) ≤ 1.76238852 * 0.00033546263 := by
      rw [hκ, show -(8 - ρ m) = ρ m + -8 by ring, Real.exp_add]
      exact mul_le_mul hexpρ hexp8 (Real.exp_pos _).le (by norm_num)
    have hden : (8 - 0.56667) * 2.5066280 ≤ κ m * Real.sqrt (2 * π) :=
      mul_le_mul hκlo hs2p (by norm_num) (by linarith)
    unfold T5
    have hlam : lam = 4 := rfl
    rw [hlam]
    exact div_le_div (by norm_num) (by linarith) (by norm_num) hden
  /- the two totals -/
  have hlow : jstar m ^ 2 * σ m ^ 2 / 2 + thetaStar m ^ 2 / 8 + T1 m + T2 m + T3 +
      3 * a3 m * jstar m * σ m ^ 4 + T5 m ≤ 0.005533 := by
    have h2' := hek 2
    have h4' := hek 4
    have h6' := hek 6
    norm_num at hjsb hθb hT1 ha3j hT2 hT3 hT5 h2' h4' h6'
    linarith
  have hup : T1 m + T2 m + T5 m ≤ 0.004148 := by
    have h2' := hek 2
    norm_num at hT1 hT2 hT5 h2'
    linarith
  /- the hypotheses of Lemma 4.2 -/
  have h2pi : 2 * π / (m : ℝ) = 2 * π * e ^ 2 := by
    rw [div_eq_iff hM0.ne']
    linear_combination (-2 * π) * hMe
  have hwin : thetaStar m + δ m < 2 * π / m := by
    have hpos : 0 < 2 * π * 0.208171 - 4 * 2.7788521 * e := by
      linarith only [he_le, Real.pi_gt_three]
    have := mul_pos (pow_pos he0 2) hpos
    rw [h2pi, hδ]
    linarith only [hθe', hσ, this]
  have hκpos : 0 < κ m := by linarith
  have hδθ : δ m < thetaStar m := by
    have hθlo' : 2 * π * 0.790624 * e ^ 2 ≤ thetaStar m := by
      have := mul_le_mul_of_nonneg_right hθlo (sq_nonneg e)
      linarith [hθid]
    have hpos : 0 < 2 * π * 0.790624 - 4 * 2.7788521 * e := by
      linarith only [he_le, Real.pi_gt_three]
    have := mul_pos (pow_pos he0 2) hpos
    rw [hδ]
    linarith only [hθlo', hσ, this]
  have hjN : jstar m < (m * (m + 1) / 4 : ℝ) := by
    have hsq := mul_le_mul_of_nonneg_left hM hM0.le
    have e : (m * (m + 1) / 4 : ℝ) = ((m : ℝ) * m + m) / 4 := by ring
    calc jstar m ≤ (m : ℝ) / 1.581248 + 1 / 2 := hjs
      _ < 2 * (m : ℝ) := by
          -- `linarith` treats `m / 1.581248` as an atom, so bound it by `m` first
          have h1 : (m : ℝ) / 1.581248 ≤ m := div_le_self hM0.le (by norm_num)
          linarith only [h1, hM]
      _ ≤ ((m : ℝ) * m + m) / 4 := by linarith only [hsq]
      _ = (m * (m + 1) / 4 : ℝ) := e.symm
  obtain ⟨hl, hu⟩ := lemma_4_2 m ⟨by omega, hApos, hwin, hδθ, hκpos⟩ hjN
  have hS0 : 0 ≤ S m := by unfold S; positivity
  constructor
  · have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) - 0.005533 ≤ 1 - jstar m ^ 2 * σ m ^ 2 / 2
      - thetaStar m ^ 2 / 8 - T1 m - T2 m - T3 - 3 * a3 m * jstar m * σ m ^ 4 - T5 m by
        linarith) hS0
    linarith
  · have h := mul_le_mul_of_nonneg_left
      (show 1 + T1 m + T2 m + T5 m ≤ (1 : ℝ) + 0.004148 by linarith) hS0
    linarith

end MaxCoeff.Analytic
