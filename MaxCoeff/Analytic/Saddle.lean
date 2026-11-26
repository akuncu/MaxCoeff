import MaxCoeff.Analytic.Prelim
/-!
# §3 The saddle

**Status:** this file compiles with Lean v4.15.0 and Mathlib v4.15.0 and is checked by Lean (no `sorry`).
It proves Lemma 3.1 and Proposition 3.2 (`prop_3_2`).
The derivative formulas `θ^j φ^{(j)}(θ) = Σ_r w_j(rθ/2)` (`iteratedDeriv_phi`, `phiD_sums`),
monotonicity of `w₁ = u cot u`, `s² = (u/sin u)²` and `w₃ = 2s³cos u`, the monotone
Riemann-sum brackets and the crude bound `-w₄ ≤ 6s⁴` reduce Proposition 3.2 to five
numerical facts `num32_*`. These are certified in namespace `Cert32`: rational Taylor
bounds for `sin`/`cos` on the grid `r/8192` give brackets for `J_j(n/8192)`, monotonicity in
the upper limit covers the `U`-ranges by a few cells, and `native_decide` checks the
resulting rational inequalities (trust base includes `Lean.ofReduceBool`). The checkers
`chk_*` are evaluated through the equal fast versions `chk_*_fast` (`chk_*_eq`), which use
the tail-recursive sum `ssum` so that the interpreter does not overflow its stack.

Structure of the proof of Lemma 3.1:
* `one_sub_exp_I`: `1 - e^{iz} = 2 sin(z/2) e^{i(z/2 - π/2)}`;
* `P_eq_prod_sin`: `P_m(θ) = ∏ 2 sin(rθ/2) · e^{i(Nθ - mπ/2)}`, valid for all `θ`;
* `prod_two_sin_eq_exp_phi`: on `(0, 2π/m)` all factors are positive, so the
  product equals `e^{φ(θ)}`;
* `hasDerivAt_phi`: `φ'(θ) = Σ (r/2) cot(rθ/2)`; each term is strictly
  decreasing (`cot_strictAnti`), so `φ` is strictly concave;
* existence of the maximum: `φ(θ) ≤ log(2 sin(r₀θ/2)) + m log 2` for every `r₀`
  (`phi_le_term`). With `r₀ = 1` near `0` and `r₀ = m` near `2π/m`, `φ` is below
  `φ(π/m)` outside a compact subinterval, where a maximum exists.
  Uniqueness comes from strict concavity.
-/

open Real

namespace MaxCoeff.Analytic

/-! ### Elementary facts -/

/-- For `1 ≤ r ≤ m` and `0 < θ < 2π/m` the angle `rθ/2` lies in `(0, π)`. -/
theorem arg_bounds {m r : ℕ} {θ : ℝ} (hr : r ∈ Finset.Icc 1 m)
    (hθ : θ ∈ Set.Ioo 0 (2 * π / m)) : 0 < (r : ℝ) * θ / 2 ∧ (r : ℝ) * θ / 2 < π := by
  obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
  obtain ⟨h0, hT⟩ := hθ
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrm' : (r : ℝ) ≤ m := by exact_mod_cast hrm
  have h1 : θ * m < 2 * π := (lt_div_iff₀ hm).mp hT
  have h2 : (r : ℝ) * θ ≤ m * θ := mul_le_mul_of_nonneg_right hrm' h0.le
  have h3 : 0 < (r : ℝ) * θ := mul_pos (by linarith) h0
  constructor <;> linarith

-- `cot_strictAnti` now lives in `Prelim.lean`.

theorem log_two_sin_le (u : ℝ) (hu : 0 < Real.sin u) :
    Real.log (2 * Real.sin u) ≤ Real.log 2 :=
  Real.log_le_log (by linarith) (by linarith [Real.sin_le_one u])

/-! ### Polar form -/

-- `one_sub_exp_I` now lives in `Prelim.lean`.

theorem sum_Icc_natCast (m : ℕ) : ∑ r ∈ Finset.Icc 1 m, (r : ℂ) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]
    push_cast
    ring

theorem exponent_sum (m : ℕ) (θ : ℝ) :
    ∑ r ∈ Finset.Icc 1 m, Complex.I * ((r : ℂ) * θ / 2 - π / 2) =
      Complex.I * ((m * (m + 1) / 4 : ℂ) * θ - m * π / 2) := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have h1 : ∑ r ∈ Finset.Icc 1 m, (r : ℂ) * θ / 2 = (∑ r ∈ Finset.Icc 1 m, (r : ℂ)) * θ / 2 := by
    rw [Finset.sum_mul, Finset.sum_div]
  rw [h1, sum_Icc_natCast]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- Polar form with signed sines; valid for every `θ`. -/
theorem P_eq_prod_sin (m : ℕ) (θ : ℝ) :
    P m θ = (∏ r ∈ Finset.Icc 1 m, (2 * Complex.sin ((r : ℂ) * θ / 2))) *
      Complex.exp (Complex.I * ((m * (m + 1) / 4 : ℂ) * θ - m * π / 2)) := by
  rw [← exponent_sum m θ, Complex.exp_sum, ← Finset.prod_mul_distrib]
  unfold P
  refine Finset.prod_congr rfl fun r _ => ?_
  exact one_sub_exp_I _

/-- On `(0, 2π/m)` the product of sines equals `e^{φ(θ)}`. -/
theorem prod_two_sin_eq_exp_phi (m : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (2 * π / m)) :
    (∏ r ∈ Finset.Icc 1 m, (2 * Complex.sin ((r : ℂ) * θ / 2))) =
      ((Real.exp (phi m θ) : ℝ) : ℂ) := by
  have hpos : ∀ r ∈ Finset.Icc 1 m, 0 < 2 * Real.sin (r * θ / 2) := fun r hr => by
    have hb := arg_bounds hr hθ
    have := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
    linarith
  simp only [phi]
  rw [Real.exp_sum, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [abs_of_pos (hpos r hr), Real.exp_log (hpos r hr)]
  push_cast
  try ring

/-- Lemma 3.1, polar form. -/
theorem lemma_3_1_polar (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (2 * π / m)) :
    P m θ = Complex.exp (phi m θ) *
      Complex.exp (Complex.I * (((m * (m + 1) / 4 : ℝ) : ℂ) * θ - m * π / 2)) := by
  rw [P_eq_prod_sin, prod_two_sin_eq_exp_phi m θ hθ, Complex.ofReal_exp]
  push_cast
  try ring

/-! ### Strict concavity -/

theorem phi_eq (m : ℕ) :
    phi m = fun θ => ∑ r ∈ Finset.Icc 1 m, Real.log (2 * Real.sin (r * θ / 2)) := by
  funext θ
  simp only [phi, Real.log_abs]

theorem hasDerivAt_term (r : ℕ) (θ : ℝ) (h : Real.sin (r * θ / 2) ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log (2 * Real.sin (r * t / 2)))
      ((r / 2 : ℝ) * (Real.cos (r * θ / 2) / Real.sin (r * θ / 2))) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (r : ℝ) * t / 2) ((r : ℝ) * 1 / 2) θ :=
    ((hasDerivAt_id' θ).const_mul (r : ℝ)).div_const 2
  have h2 := ((h1.sin).const_mul 2).log (mul_ne_zero two_ne_zero h)
  convert h2 using 1
  field_simp
  ring

theorem hasDerivAt_phi (m : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (2 * π / m)) :
    HasDerivAt (phi m)
      (∑ r ∈ Finset.Icc 1 m, (r / 2 : ℝ) * (Real.cos (r * θ / 2) / Real.sin (r * θ / 2))) θ := by
  rw [phi_eq]
  apply HasDerivAt.sum
  intro r hr
  have hb := arg_bounds hr hθ
  exact hasDerivAt_term r θ (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2).ne'

theorem deriv_phi_strictAnti (m : ℕ) (hm : 1 ≤ m) :
    StrictAntiOn (deriv (phi m)) (Set.Ioo 0 (2 * π / m)) := by
  intro x hx y hy hxy
  rw [(hasDerivAt_phi m x hx).deriv, (hasDerivAt_phi m y hy).deriv]
  apply Finset.sum_lt_sum_of_nonempty
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hm⟩⟩
  · intro r hr
    have bx := arg_bounds hr hx
    have byy := arg_bounds hr hy
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    have hrpos : (0 : ℝ) < r := by linarith
    have hr0 : (0 : ℝ) < r / 2 := by linarith
    refine mul_lt_mul_of_pos_left ?_ hr0
    refine cot_strictAnti bx.1 ?_ byy.2
    have := mul_lt_mul_of_pos_left hxy hrpos
    linarith

/-- Lemma 3.1: `φ'' < 0`, i.e. `φ` is strictly concave on `(0, 2π/m)`. -/
theorem lemma_3_1_concave (m : ℕ) (hm : 1 ≤ m) :
    StrictConcaveOn ℝ (Set.Ioo 0 (2 * π / m)) (phi m) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo _ _)
  · intro x hx
    exact (hasDerivAt_phi m x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact deriv_phi_strictAnti m hm

/-! ### Existence and uniqueness of the maximum -/

/-- `φ(θ) ≤ log(2 sin(r₀θ/2)) + m log 2`: every other term is at most `log 2`. -/
theorem phi_le_term (m : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (2 * π / m)) (r₀ : ℕ)
    (hr₀ : r₀ ∈ Finset.Icc 1 m) :
    phi m θ ≤ Real.log (2 * Real.sin (r₀ * θ / 2)) + m * Real.log 2 := by
  have hsum : phi m θ = Real.log (2 * Real.sin (r₀ * θ / 2)) +
      ∑ r ∈ (Finset.Icc 1 m).erase r₀, Real.log (2 * Real.sin (r * θ / 2)) := by
    rw [phi_eq]
    exact (Finset.add_sum_erase (Finset.Icc 1 m)
      (fun r : ℕ => Real.log (2 * Real.sin (r * θ / 2))) hr₀).symm
  have hcard : (((Finset.Icc 1 m).erase r₀).card : ℝ) ≤ m := by
    have h := Finset.card_erase_le (s := Finset.Icc 1 m) (a := r₀)
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hrest : ∑ r ∈ (Finset.Icc 1 m).erase r₀, Real.log (2 * Real.sin (r * θ / 2))
      ≤ m * Real.log 2 := by
    calc ∑ r ∈ (Finset.Icc 1 m).erase r₀, Real.log (2 * Real.sin (r * θ / 2))
        ≤ ((Finset.Icc 1 m).erase r₀).card • Real.log 2 := by
          apply Finset.sum_le_card_nsmul
          intro r hr
          have hb := arg_bounds (Finset.mem_of_mem_erase hr) hθ
          exact log_two_sin_le _ (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2)
      _ = (((Finset.Icc 1 m).erase r₀).card : ℝ) * Real.log 2 := nsmul_eq_mul _ _
      _ ≤ m * Real.log 2 := mul_le_mul_of_nonneg_right hcard (Real.log_nonneg one_le_two)
  rw [hsum]
  linarith

/-- Lemma 3.1: `φ` has a unique maximiser `θ*` on `(0, 2π/m)`. -/
theorem lemma_3_1_max (m : ℕ) (hm : 1 ≤ m) :
    ∃! θ, θ ∈ Set.Ioo 0 (2 * π / m) ∧ IsMaxOn (phi m) (Set.Ioo 0 (2 * π / m)) θ := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmne : (m : ℝ) ≠ 0 := hm'.ne'
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmT : (m : ℝ) * (2 * π / m) = 2 * π := by field_simp
  have hcm : 2 * π / m = 2 * (π / m) := by ring
  -- the comparison level `E = exp(φ(π/m) - m log 2)`
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (phi m (π / m) - m * Real.log 2) := ⟨_, rfl⟩
  have hEpos : 0 < E := hE ▸ Real.exp_pos _
  have hlogE : Real.log E = phi m (π / m) - m * Real.log 2 := by rw [hE, Real.log_exp]
  have hmE : (m : ℝ) * (E / m) = E := by field_simp
  -- if one factor `2 sin(r₀θ/2)` is below `E`, then `φ(θ) < φ(π/m)`
  have key : ∀ θ ∈ Set.Ioo 0 (2 * π / m), ∀ r₀ ∈ Finset.Icc 1 m,
      2 * Real.sin (r₀ * θ / 2) < E → phi m θ < phi m (π / m) := by
    intro θ hθ r₀ hr₀ hlt
    have hb := arg_bounds hr₀ hθ
    have hpos : 0 < 2 * Real.sin (r₀ * θ / 2) := by
      have := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
      linarith
    have h1 := Real.log_lt_log hpos hlt
    have h2 := phi_le_term m θ hθ r₀ hr₀
    linarith
  have h1mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_refl 1, hm⟩
  have hmmem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm, le_refl m⟩
  -- the compact window `[a, 2π/m - a]`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min (E / m) (π / m) / 2 := ⟨_, rfl⟩
  have hmin1 := min_le_left (E / m) (π / m)
  have hmin2 := min_le_right (E / m) (π / m)
  have hminpos : 0 < min (E / m) (π / m) := lt_min (div_pos hEpos hm') (div_pos Real.pi_pos hm')
  have ha0 : 0 < a := by rw [ha]; linarith
  have haE : a < E / m := by rw [ha]; linarith
  have hac : a < π / m := by rw [ha]; linarith
  have near0 : ∀ θ ∈ Set.Ioo 0 (2 * π / m), θ < a → phi m θ < phi m (π / m) := by
    intro θ hθ hθa
    apply key θ hθ 1 h1mem
    have e1 : ((1 : ℕ) : ℝ) * θ / 2 = θ / 2 := by simp
    rw [e1]
    have hs := Real.sin_le (show (0 : ℝ) ≤ θ / 2 by linarith [hθ.1])
    have hEm := div_le_self hEpos.le hm1
    linarith
  have nearT : ∀ θ ∈ Set.Ioo 0 (2 * π / m), 2 * π / m - a < θ → phi m θ < phi m (π / m) := by
    intro θ hθ hθa
    apply key θ hθ m hmmem
    have hb := arg_bounds hmmem hθ
    have hsin : Real.sin (m * θ / 2) ≤ π - m * θ / 2 := by
      rw [← Real.sin_pi_sub]
      exact Real.sin_le (by linarith [hb.2])
    have h1 : (m : ℝ) * (2 * π / m - a) < m * θ := mul_lt_mul_of_pos_left hθa hm'
    rw [mul_sub, hmT] at h1
    have h2 : (m : ℝ) * a < E := by
      have := mul_lt_mul_of_pos_left haE hm'
      rwa [hmE] at this
    linarith
  have hab : a ≤ 2 * π / m - a := by linarith
  have hsub : Set.Icc a (2 * π / m - a) ⊆ Set.Ioo 0 (2 * π / m) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn (phi m) (Set.Icc a (2 * π / m - a)) := fun x hx =>
    (hasDerivAt_phi m x (hsub hx)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont
  have hcIcc : π / m ∈ Set.Icc a (2 * π / m - a) := ⟨hac.le, by linarith⟩
  have hcx : phi m (π / m) ≤ phi m x := isMaxOn_iff.mp hxmax _ hcIcc
  have hglob : IsMaxOn (phi m) (Set.Ioo 0 (2 * π / m)) x := by
    rw [isMaxOn_iff]
    intro y hy
    by_cases hya : y < a
    · have := near0 y hy hya
      linarith
    · by_cases hyb : 2 * π / m - a < y
      · have := nearT y hy hyb
        linarith
      · exact isMaxOn_iff.mp hxmax y ⟨not_lt.mp hya, not_lt.mp hyb⟩
  refine ⟨x, ⟨hsub hx, hglob⟩, ?_⟩
  rintro y ⟨hy, hymax⟩
  by_contra hne
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x ∈ Set.Ioo 0 (2 * π / m) :=
    convex_Ioo _ _ hy (hsub hx) (by norm_num) (by norm_num) (by norm_num)
  have hlt := (lemma_3_1_concave m hm).2 hy (hsub hx) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 := isMaxOn_iff.mp hymax _ hmid
  have h2 := isMaxOn_iff.mp hglob y hy
  have h3 := isMaxOn_iff.mp hymax x (hsub hx)
  simp only [smul_eq_mul] at hlt h1
  linarith

/-! ### The saddle point and Proposition 3.2 -/

/-- `θ*_m` (junk value `0` for `m = 0`). -/
noncomputable def thetaStar (m : ℕ) : ℝ :=
  if h : 1 ≤ m then Classical.choose (lemma_3_1_max m h).exists else 0

theorem thetaStar_spec (m : ℕ) (hm : 1 ≤ m) :
    thetaStar m ∈ Set.Ioo 0 (2 * π / m) ∧
    IsMaxOn (phi m) (Set.Ioo 0 (2 * π / m)) (thetaStar m) := by
  simp only [thetaStar, dif_pos hm]
  exact Classical.choose_spec (lemma_3_1_max m hm).exists

/-- `A = -φ''(θ*)`. -/
noncomputable def A (m : ℕ) : ℝ := -iteratedDeriv 2 (phi m) (thetaStar m)

/-! ### Derivatives of `φ` (formula (3.1))

`φ^{(k)}(θ) = Σ_r (r/2)^k dls_k(rθ/2)` with `dls₁ = cot`, `dls₂ = -1/sin²`,
`dls₃ = 2cos/sin³`, `dls₄ = -2(1 + 2cos²)/sin⁴` (the derivatives of `log sin`). -/

noncomputable def dls1 (u : ℝ) : ℝ := Real.cos u / Real.sin u
noncomputable def dls2 (u : ℝ) : ℝ := -1 / Real.sin u ^ 2
noncomputable def dls3 (u : ℝ) : ℝ := 2 * Real.cos u / Real.sin u ^ 3
noncomputable def dls4 (u : ℝ) : ℝ := -2 * (1 + 2 * Real.cos u ^ 2) / Real.sin u ^ 4

theorem hasDerivAt_dls1 {u : ℝ} (hs : Real.sin u ≠ 0) : HasDerivAt dls1 (dls2 u) u := by
  have e := Real.sin_sq_add_cos_sq u
  have h := (Real.hasDerivAt_cos u).div (Real.hasDerivAt_sin u) hs
  refine h.congr_deriv ?_
  unfold dls2
  rw [div_eq_div_iff (pow_ne_zero 2 hs) (pow_ne_zero 2 hs)]
  linear_combination (-(Real.sin u ^ 2)) * e

theorem hasDerivAt_dls2 {u : ℝ} (hs : Real.sin u ≠ 0) : HasDerivAt dls2 (dls3 u) u := by
  have h := (hasDerivAt_const u (-1 : ℝ)).div ((Real.hasDerivAt_sin u).pow 2) (pow_ne_zero 2 hs)
  refine h.congr_deriv ?_
  unfold dls3
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hs)) (pow_ne_zero 3 hs)]
  push_cast
  ring

theorem hasDerivAt_dls3 {u : ℝ} (hs : Real.sin u ≠ 0) : HasDerivAt dls3 (dls4 u) u := by
  have e := Real.sin_sq_add_cos_sq u
  have h := ((Real.hasDerivAt_cos u).const_mul 2).div ((Real.hasDerivAt_sin u).pow 3)
    (pow_ne_zero 3 hs)
  refine h.congr_deriv ?_
  unfold dls4
  simp only [show (3 : ℕ) - 1 = 2 from rfl]
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 hs)) (pow_ne_zero 4 hs)]
  push_cast
  linear_combination (-2 * Real.sin u ^ 6) * e

/-- `Σ_r (r/2)^k d(rθ/2)`. -/
noncomputable def phiD (k : ℕ) (d : ℝ → ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 m, ((r : ℝ) / 2) ^ k * d (r * θ / 2)

theorem hasDerivAt_phiD (k : ℕ) {d d' : ℝ → ℝ}
    (hd : ∀ u, Real.sin u ≠ 0 → HasDerivAt d (d' u) u) (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (2 * π / m)) :
    HasDerivAt (phiD k d m) (phiD (k + 1) d' m θ) θ := by
  unfold phiD
  apply HasDerivAt.sum
  intro r hr
  have hb := arg_bounds hr hθ
  have hs : Real.sin ((r : ℝ) * θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2).ne'
  have h1 : HasDerivAt (fun t : ℝ => (r : ℝ) * t / 2) ((r : ℝ) * 1 / 2) θ :=
    ((hasDerivAt_id' θ).const_mul (r : ℝ)).div_const 2
  have h2 := ((hd _ hs).comp θ h1).const_mul (((r : ℝ) / 2) ^ k)
  exact h2.congr_deriv (by ring)

/-- `φ^{(k)} = phiD k dls_k` on `(0, 2π/m)` for `k = 2, 3, 4`. -/
theorem iteratedDeriv_phi (m : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π / m)) :
    iteratedDeriv 2 (phi m) θ = phiD 2 dls2 m θ ∧
    iteratedDeriv 3 (phi m) θ = phiD 3 dls3 m θ ∧
    iteratedDeriv 4 (phi m) θ = phiD 4 dls4 m θ := by
  have hU : IsOpen (Set.Ioo (0 : ℝ) (2 * π / m)) := isOpen_Ioo
  have step : ∀ (k : ℕ) (D D' : ℝ → ℝ),
      Set.EqOn (iteratedDeriv k (phi m)) D (Set.Ioo 0 (2 * π / m)) →
      (∀ x ∈ Set.Ioo (0 : ℝ) (2 * π / m), HasDerivAt D (D' x) x) →
      Set.EqOn (iteratedDeriv (k + 1) (phi m)) D' (Set.Ioo 0 (2 * π / m)) := by
    intro k D D' hEq hD x hx
    rw [iteratedDeriv_succ, (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hEq).deriv_eq]
    exact (hD x hx).deriv
  have e1 : Set.EqOn (iteratedDeriv 1 (phi m)) (phiD 1 dls1 m) (Set.Ioo 0 (2 * π / m)) := by
    intro x hx
    rw [iteratedDeriv_one, (hasDerivAt_phi m x hx).deriv]
    unfold phiD dls1
    simp only [pow_one]
  have e2 := step 1 _ _ e1 (fun x hx => hasDerivAt_phiD 1 (fun u hs => hasDerivAt_dls1 hs) m hx)
  have e3 := step 2 _ _ e2 (fun x hx => hasDerivAt_phiD 2 (fun u hs => hasDerivAt_dls2 hs) m hx)
  have e4 := step 3 _ _ e3 (fun x hx => hasDerivAt_phiD 3 (fun u hs => hasDerivAt_dls3 hs) m hx)
  exact ⟨e2 hθ, e3 hθ, e4 hθ⟩

/-! ### Riemann sums of monotone functions -/

/-- For `g` antitone on `[0, U]` and `Δ = U/m`:
`Δ Σ_{r=1}^m g(rΔ) ≤ ∫_0^U g ≤ Δ (Σ_{r=1}^m g(rΔ) + g(0) - g(U))`. -/
theorem antitone_bracket {g : ℝ → ℝ} {U : ℝ} (hU : 0 < U) (m : ℕ) (hm : 1 ≤ m)
    (hg : AntitoneOn g (Set.Icc 0 U)) :
    (U / m) * ∑ r ∈ Finset.Icc 1 m, g (r * (U / m)) ≤ ∫ u in (0 : ℝ)..U, g u ∧
    ∫ u in (0 : ℝ)..U, g u ≤
      (U / m) * (∑ r ∈ Finset.Icc 1 m, g (r * (U / m)) + (g 0 - g U)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = U / m := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by rw [hΔ]; positivity
  rw [← hΔ]
  have hmΔ : (m : ℝ) * Δ = U := by rw [hΔ]; field_simp
  have hmem : ∀ k : ℕ, k ≤ m → (k : ℝ) * Δ ∈ Set.Icc 0 U := by
    intro k hk
    have : (k : ℝ) ≤ m := by exact_mod_cast hk
    exact ⟨by positivity, by nlinarith⟩
  have hint : ∀ k < m, IntervalIntegrable g MeasureTheory.volume ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) := by
    intro k hk
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le (by push_cast; nlinarith)]
    exact hg.mono (Set.Icc_subset_Icc (hmem k hk.le).1 (hmem (k + 1) hk).2)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * Δ) hint
  simp only [Nat.cast_zero, zero_mul] at hsum
  rw [hmΔ] at hsum
  have hcell : ∀ k ∈ Finset.range m,
      Δ * g (((k + 1 : ℕ) : ℝ) * Δ) ≤ ∫ u in ((k : ℝ) * Δ)..(((k + 1 : ℕ) : ℝ) * Δ), g u ∧
      ∫ u in ((k : ℝ) * Δ)..(((k + 1 : ℕ) : ℝ) * Δ), g u ≤ Δ * g ((k : ℝ) * Δ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hle : (k : ℝ) * Δ ≤ ((k + 1 : ℕ) : ℝ) * Δ := by push_cast; nlinarith
    have hlen : ((k + 1 : ℕ) : ℝ) * Δ - (k : ℝ) * Δ = Δ := by push_cast; ring
    have hA := hmem k hk.le
    have hB := hmem (k + 1) hk
    constructor
    · have := intervalIntegral.integral_mono_on hle intervalIntegrable_const (hint k hk)
        (fun x hx => hg ⟨le_trans hA.1 hx.1, le_trans hx.2 hB.2⟩ hB hx.2)
      rwa [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
    · have := intervalIntegral.integral_mono_on hle (hint k hk) intervalIntegrable_const
        (fun x hx => hg hA ⟨le_trans hA.1 hx.1, le_trans hx.2 hB.2⟩ hx.1)
      rwa [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
  have hlo := Finset.sum_le_sum fun k hk => (hcell k hk).1
  have hhi := Finset.sum_le_sum fun k hk => (hcell k hk).2
  rw [hsum, ← Finset.mul_sum] at hlo hhi
  have hreidx : ∑ r ∈ Finset.Icc 1 m, g (r * Δ) = ∑ k ∈ Finset.range m, g (((k + 1 : ℕ) : ℝ) * Δ) :=
    sum_Icc_one_eq_sum_range (fun r => g (r * Δ)) m
  have htel : ∑ k ∈ Finset.range m, g ((k : ℝ) * Δ) =
      ∑ k ∈ Finset.range m, g (((k + 1 : ℕ) : ℝ) * Δ) + (g 0 - g U) := by
    have h1 := Finset.sum_range_succ (fun k : ℕ => g ((k : ℝ) * Δ)) m
    have h2 := Finset.sum_range_succ' (fun k : ℕ => g ((k : ℝ) * Δ)) m
    simp only [Nat.cast_zero, zero_mul] at h2
    rw [hmΔ] at h1
    linarith
  rw [hreidx]
  constructor
  · exact hlo
  · rw [htel] at hhi; exact hhi

/-- The monotone (increasing) version: `∫_0^U f ≤ Δ Σ f(rΔ) ≤ ∫_0^U f + Δ (f(U) - f(0))`. -/
theorem monotone_bracket {f : ℝ → ℝ} {U : ℝ} (hU : 0 < U) (m : ℕ) (hm : 1 ≤ m)
    (hf : MonotoneOn f (Set.Icc 0 U)) :
    ∫ u in (0 : ℝ)..U, f u ≤ (U / m) * ∑ r ∈ Finset.Icc 1 m, f (r * (U / m)) ∧
    (U / m) * ∑ r ∈ Finset.Icc 1 m, f (r * (U / m)) ≤
      (∫ u in (0 : ℝ)..U, f u) + (U / m) * (f U - f 0) := by
  have h := antitone_bracket hU m hm (g := fun u => -f u) (fun x hx y hy hxy => neg_le_neg (hf hx hy hxy))
  simp only [Finset.sum_neg_distrib, intervalIntegral.integral_neg] at h
  constructor <;> nlinarith [h.1, h.2]

/-! ### The weights `w_j` and their monotonicity -/

/-- `s(u) = u/sin u`, with `s(0) = 1`. -/
noncomputable def sfun (u : ℝ) : ℝ := if u = 0 then 1 else u / Real.sin u
/-- `w₁(u) = u cot u`, with `w₁(0) = 1`. -/
noncomputable def w1f (u : ℝ) : ℝ := if u = 0 then 1 else u * Real.cos u / Real.sin u
/-- `w₃(u) = 2u³cos u/sin³u`, with the value `5 ≥ sup w₃` at `0`. -/
noncomputable def w3f (u : ℝ) : ℝ := if u = 0 then 5 else 2 * u ^ 3 * Real.cos u / Real.sin u ^ 3

/-- `sin u - u cos u ≥ 0` on `[0, π]`. -/
theorem sin_sub_mul_cos_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ π) :
    0 ≤ Real.sin u - u * Real.cos u := by
  have hmono : MonotoneOn (fun x => Real.sin x - x * Real.cos x) (Set.Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
    · exact (by fun_prop : Continuous fun x : ℝ => Real.sin x - x * Real.cos x).continuousOn
    · exact (by fun_prop : Differentiable ℝ fun x : ℝ => Real.sin x - x * Real.cos x).differentiableOn
    · intro x hx
      rw [interior_Icc] at hx
      have hd := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))
      rw [hd.deriv]
      have := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
      nlinarith [mul_nonneg hx.1.le this]
  have := hmono ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h0, h1⟩ h0
  simpa using this

/-- `H(u) = u(sin²u + 3cos²u) - 3 sin u cos u ≥ 0` on `[0, π]` (`H' = 4 sin u (sin u - u cos u)`). -/
theorem w3_aux_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ π) :
    0 ≤ u * (Real.sin u ^ 2 + 3 * Real.cos u ^ 2) - 3 * Real.sin u * Real.cos u := by
  have hmono : MonotoneOn (fun x => x * (Real.sin x ^ 2 + 3 * Real.cos x ^ 2) -
      3 * Real.sin x * Real.cos x) (Set.Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
    · exact (by fun_prop : Continuous fun x : ℝ =>
        x * (Real.sin x ^ 2 + 3 * Real.cos x ^ 2) - 3 * Real.sin x * Real.cos x).continuousOn
    · exact (by fun_prop : Differentiable ℝ fun x : ℝ =>
        x * (Real.sin x ^ 2 + 3 * Real.cos x ^ 2) - 3 * Real.sin x * Real.cos x).differentiableOn
    · intro x hx
      rw [interior_Icc] at hx
      have hs := Real.hasDerivAt_sin x
      have hc := Real.hasDerivAt_cos x
      have hd := ((hasDerivAt_id' x).mul ((hs.pow 2).add ((hc.pow 2).const_mul 3))).sub
        ((hs.const_mul 3).mul hc)
      rw [hd.deriv]
      have e := Real.sin_sq_add_cos_sq x
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
      have hq := sin_sub_mul_cos_nonneg hx.1.le hx.2.le
      have key : 0 ≤ 4 * Real.sin x * (Real.sin x - x * Real.cos x) := by positivity
      push_cast
      try simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      nlinarith [key, e]
  have := hmono ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h0, h1⟩ h0
  simpa using this

/-- An antitone function on `(0, U]` with `g ≤ g 0` is antitone on `[0, U]`. -/
theorem antitoneOn_Icc_of {g : ℝ → ℝ} {U : ℝ} (h1 : AntitoneOn g (Set.Ioc 0 U))
    (h0 : ∀ y ∈ Set.Ioc 0 U, g y ≤ g 0) : AntitoneOn g (Set.Icc 0 U) := by
  intro x hx y hy hxy
  rcases hx.1.lt_or_eq with hx0 | hx0
  · exact h1 ⟨hx0, hx.2⟩ ⟨lt_of_lt_of_le hx0 hxy, hy.2⟩ hxy
  · rw [← hx0]
    rcases hy.1.lt_or_eq with hy0 | hy0
    · exact h0 y ⟨hy0, hy.2⟩
    · rw [← hy0]

theorem monotoneOn_Icc_of {g : ℝ → ℝ} {U : ℝ} (h1 : MonotoneOn g (Set.Ioc 0 U))
    (h0 : ∀ y ∈ Set.Ioc 0 U, g 0 ≤ g y) : MonotoneOn g (Set.Icc 0 U) := by
  have := antitoneOn_Icc_of (g := fun u => -g u) (U := U)
    (fun x hx y hy hxy => neg_le_neg (h1 hx hy hxy)) (fun y hy => neg_le_neg (h0 y hy))
  intro x hx y hy hxy
  have := this hx hy hxy
  simp only [neg_le_neg_iff] at this
  exact this

/-- `s` is increasing on `[0, U]`, `U < π`, and `s ≥ 1` there. -/
theorem sfun_monotoneOn {U : ℝ} (hU : U < π) : MonotoneOn sfun (Set.Icc 0 U) := by
  apply monotoneOn_Icc_of
  · apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 U)
    · intro x hx
      have hs : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])).ne'
      have hd : HasDerivAt (fun y => y / Real.sin y)
          ((1 * Real.sin x - x * Real.cos x) / Real.sin x ^ 2) x :=
        (hasDerivAt_id' x).div (Real.hasDerivAt_sin x) hs
      have heq : sfun =ᶠ[nhds x] fun y => y / Real.sin y := by
        filter_upwards [lt_mem_nhds hx.1] with y hy
        simp [sfun, hy.ne']
      exact (hd.congr_of_eventuallyEq heq).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hs : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])).ne'
      have hd : HasDerivAt (fun y => y / Real.sin y)
          ((1 * Real.sin x - x * Real.cos x) / Real.sin x ^ 2) x :=
        (hasDerivAt_id' x).div (Real.hasDerivAt_sin x) hs
      have heq : sfun =ᶠ[nhds x] fun y => y / Real.sin y := by
        filter_upwards [lt_mem_nhds hx.1] with y hy
        simp [sfun, hy.ne']
      exact (hd.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hs : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])).ne'
      have hd : HasDerivAt (fun y => y / Real.sin y)
          ((1 * Real.sin x - x * Real.cos x) / Real.sin x ^ 2) x :=
        (hasDerivAt_id' x).div (Real.hasDerivAt_sin x) hs
      have heq : sfun =ᶠ[nhds x] fun y => y / Real.sin y := by
        filter_upwards [lt_mem_nhds hx.1] with y hy
        simp [sfun, hy.ne']
      rw [(hd.congr_of_eventuallyEq heq).deriv]
      have := sin_sub_mul_cos_nonneg hx.1.le (by linarith [hx.2])
      have hn : 0 ≤ 1 * Real.sin x - x * Real.cos x := by linarith
      exact div_nonneg hn (sq_nonneg _)
  · intro y hy
    have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
    have e0 : sfun 0 = 1 := by simp [sfun]
    have ey : sfun y = y / Real.sin y := by simp [sfun, hy.1.ne']
    rw [e0, ey, le_div_iff₀ hs, one_mul]
    exact Real.sin_le hy.1.le

theorem one_le_sfun {U : ℝ} (hU : U < π) {u : ℝ} (hu : u ∈ Set.Icc 0 U) : 1 ≤ sfun u := by
  have := sfun_monotoneOn hU ⟨le_refl 0, le_trans hu.1 hu.2⟩ hu hu.1
  rwa [show sfun 0 = 1 by simp [sfun]] at this

/-- `w₁` is decreasing on `[0, U]`, `U < π`. -/
theorem w1f_antitoneOn {U : ℝ} (hU : U < π) : AntitoneOn w1f (Set.Icc 0 U) := by
  apply antitoneOn_Icc_of
  · have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) π, HasDerivAt w1f
        (((1 * Real.cos x + x * -Real.sin x) * Real.sin x - x * Real.cos x * Real.cos x) /
          Real.sin x ^ 2) x := by
      intro x hx
      have hs : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
      have hd := ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)).div (Real.hasDerivAt_sin x) hs
      have heq : w1f =ᶠ[nhds x] fun y => y * Real.cos y / Real.sin y := by
        filter_upwards [lt_mem_nhds hx.1] with y hy
        simp [w1f, hy.ne']
      exact hd.congr_of_eventuallyEq heq
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 U)
    · intro x hx
      exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hderiv x ⟨hx.1, by linarith [hx.2]⟩).deriv]
      have e := Real.sin_sq_add_cos_sq x
      have e' : x * (Real.sin x ^ 2 + Real.cos x ^ 2) = x := by rw [e, mul_one]
      have h2 := Real.sin_le (show 0 ≤ 2 * x by linarith [hx.1])
      rw [Real.sin_two_mul] at h2
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      nlinarith [e', h2]
  · intro y hy
    have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
    have e0 : w1f 0 = 1 := by simp [w1f]
    have ey : w1f y = y * Real.cos y / Real.sin y := by simp [w1f, hy.1.ne']
    rw [e0, ey, div_le_iff₀ hs, one_mul]
    linarith [sin_sub_mul_cos_nonneg hy.1.le (by linarith [hy.2] : y ≤ π)]

/-- `w₃` (with the value `5` at `0`) is decreasing on `[0, U]`, `U < π`. -/
theorem w3f_antitoneOn {U : ℝ} (hU : U < π) : AntitoneOn w3f (Set.Icc 0 U) := by
  have hπ := Real.pi_pos
  have hπne : π ≠ 0 := hπ.ne'
  apply antitoneOn_Icc_of
  · have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) π, HasDerivAt w3f
        (-(2 * x ^ 2) * (x * (Real.sin x ^ 2 + 3 * Real.cos x ^ 2) -
          3 * Real.sin x * Real.cos x) / Real.sin x ^ 4) x := by
      intro x hx
      have hs : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
      have hd := ((((hasDerivAt_id' x).pow 3).const_mul 2).mul (Real.hasDerivAt_cos x)).div
        ((Real.hasDerivAt_sin x).pow 3) (pow_ne_zero 3 hs)
      have heq : w3f =ᶠ[nhds x] fun y => 2 * y ^ 3 * Real.cos y / Real.sin y ^ 3 := by
        filter_upwards [lt_mem_nhds hx.1] with y hy
        simp [w3f, hy.ne']
      refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
      try simp only [show (3 : ℕ) - 1 = 2 from rfl]
      rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 hs)) (pow_ne_zero 4 hs)]
      push_cast
      ring
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 U)
    · intro x hx
      exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hderiv x ⟨hx.1, by linarith [hx.2]⟩).deriv]
      have hH := w3_aux_nonneg hx.1.le (by linarith [hx.2] : x ≤ π)
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      have : 0 ≤ 2 * x ^ 2 := by positivity
      nlinarith [mul_nonneg this hH]
  · -- `w₃ ≤ 5`: for `cos y ≤ 0` it is `≤ 0`; otherwise `w₃ = 2 s² w₁ ≤ 2 s(π/2)² = π²/2 < 5`
    intro y hy
    have hy0 := hy.1
    have hyπ : y < π := by linarith [hy.2]
    have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 hyπ
    have e0 : w3f 0 = 5 := by simp [w3f]
    have ey : w3f y = 2 * y ^ 3 * Real.cos y / Real.sin y ^ 3 := by simp [w3f, hy0.ne']
    rw [e0, ey]
    rcases le_or_lt (Real.cos y) 0 with hc | hc
    · have : 2 * y ^ 3 * Real.cos y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
      have : 2 * y ^ 3 * Real.cos y / Real.sin y ^ 3 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg this (by positivity)
      linarith
    · have hyh : y < π / 2 := by
        by_contra h
        push_neg at h
        have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
        linarith
      -- `y cos y ≤ sin y` and `y ≤ (π/2) sin y` (Jordan)
      have h1 : y * Real.cos y ≤ Real.sin y := by
        linarith [sin_sub_mul_cos_nonneg hy0.le hyπ.le]
      have hJ := Real.mul_le_sin hy0.le hyh.le
      have hJ' : y ≤ π / 2 * Real.sin y := by
        have : 2 / π * y * (π / 2) = y := by field_simp
        nlinarith [mul_le_mul_of_nonneg_right hJ (by positivity : (0 : ℝ) ≤ π / 2)]
      rw [div_le_iff₀ (by positivity)]
      have hπ4 := Real.pi_lt_d6
      have hy2 : y ^ 2 ≤ (π / 2) ^ 2 * Real.sin y ^ 2 := by
        have := mul_self_le_mul_self hy0.le hJ'
        nlinarith [this]
      have hc1 : 0 ≤ y * Real.cos y := by positivity
      calc 2 * y ^ 3 * Real.cos y = 2 * y ^ 2 * (y * Real.cos y) := by ring
        _ ≤ 2 * ((π / 2) ^ 2 * Real.sin y ^ 2) * Real.sin y := by
            apply mul_le_mul (by linarith) h1 hc1 (by positivity)
        _ ≤ 5 * Real.sin y ^ 3 := by
            have : (π / 2) ^ 2 ≤ 5 / 2 := by nlinarith
            have hs3 : 0 ≤ Real.sin y ^ 3 := by positivity
            nlinarith [mul_le_mul_of_nonneg_right this hs3]

/-! ### `θ^j φ^{(j)}(θ)` as sums of the weights -/

theorem phiD_sums (m : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π / m)) :
    θ * phiD 1 dls1 m θ = ∑ r ∈ Finset.Icc 1 m, w1f (r * ((m * θ / 2) / m)) ∧
    θ ^ 2 * phiD 2 dls2 m θ = -∑ r ∈ Finset.Icc 1 m, sfun (r * ((m * θ / 2) / m)) ^ 2 ∧
    θ ^ 3 * phiD 3 dls3 m θ = ∑ r ∈ Finset.Icc 1 m, w3f (r * ((m * θ / 2) / m)) ∧
    θ ^ 4 * phiD 4 dls4 m θ ≤ 0 ∧
    -(θ ^ 4 * phiD 4 dls4 m θ) ≤ ∑ r ∈ Finset.Icc 1 m, 6 * sfun (r * ((m * θ / 2) / m)) ^ 4 := by
  have hm : (m : ℝ) ≠ 0 := by
    intro h
    have := hθ.2
    rw [h, div_zero] at this
    linarith [hθ.1]
  have hu : ∀ r ∈ Finset.Icc 1 m, (r : ℝ) * ((m * θ / 2) / m) = r * θ / 2 := by
    intro r _; rw [mul_div_assoc, mul_div_cancel_left₀ _ hm]; ring
  have hpos : ∀ r ∈ Finset.Icc 1 m, 0 < (r : ℝ) * θ / 2 ∧ Real.sin ((r : ℝ) * θ / 2) ≠ 0 := by
    intro r hr
    have hb := arg_bounds hr hθ
    exact ⟨hb.1, (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2).ne'⟩
  unfold phiD
  simp only [Finset.mul_sum]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨h0, hs⟩ := hpos r hr
    rw [hu r hr]
    simp only [w1f, if_neg h0.ne', dls1]
    field_simp <;> ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨h0, hs⟩ := hpos r hr
    rw [hu r hr]
    simp only [sfun, if_neg h0.ne', dls2]
    field_simp <;> ring
  · refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨h0, hs⟩ := hpos r hr
    rw [hu r hr]
    simp only [w3f, if_neg h0.ne', dls3]
    field_simp <;> ring
  · apply Finset.sum_nonpos
    intro r hr
    obtain ⟨h0, hs⟩ := hpos r hr
    simp only [dls4]
    have : 0 < Real.sin ((r : ℝ) * θ / 2) ^ 4 := by positivity
    have : -2 * (1 + 2 * Real.cos ((r : ℝ) * θ / 2) ^ 2) / Real.sin ((r : ℝ) * θ / 2) ^ 4 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (Real.cos ((r : ℝ) * θ / 2))])
        this.le
    have h4 : 0 ≤ θ ^ 4 * ((r : ℝ) / 2) ^ 4 := by positivity
    have := mul_nonpos_of_nonneg_of_nonpos h4 this
    linarith
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨h0, hs⟩ := hpos r hr
    rw [hu r hr]
    simp only [sfun, if_neg h0.ne', dls4]
    have hc := Real.cos_sq_le_one ((r : ℝ) * θ / 2)
    have hs4 : 0 < Real.sin ((r : ℝ) * θ / 2) ^ 4 := by positivity
    have e : -(θ ^ 4 * (((r : ℝ) / 2) ^ 4 *
        (-2 * (1 + 2 * Real.cos ((r : ℝ) * θ / 2) ^ 2) / Real.sin ((r : ℝ) * θ / 2) ^ 4))) =
        2 * ((r : ℝ) * θ / 2) ^ 4 * (1 + 2 * Real.cos ((r : ℝ) * θ / 2) ^ 2) /
          Real.sin ((r : ℝ) * θ / 2) ^ 4 := by
      field_simp <;> ring
    have e2 : 6 * ((r : ℝ) * θ / 2 / Real.sin ((r : ℝ) * θ / 2)) ^ 4 =
        6 * ((r : ℝ) * θ / 2) ^ 4 / Real.sin ((r : ℝ) * θ / 2) ^ 4 := by
      rw [div_pow]; ring
    rw [e, e2, div_le_div_iff_of_pos_right hs4]
    have : 0 ≤ ((r : ℝ) * θ / 2) ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc this]

theorem sfun_sq_monotoneOn {U : ℝ} (hU : U < π) :
    MonotoneOn (fun u => sfun u ^ 2) (Set.Icc 0 U) := fun x hx y hy hxy =>
  pow_le_pow_left (le_trans zero_le_one (one_le_sfun hU hx)) (sfun_monotoneOn hU hx hy hxy) 2

theorem sfun_pow4_monotoneOn {U : ℝ} (hU : U < π) :
    MonotoneOn (fun u => 6 * sfun u ^ 4) (Set.Icc 0 U) := fun x hx y hy hxy => by
  have := pow_le_pow_left (le_trans zero_le_one (one_le_sfun hU hx))
    (sfun_monotoneOn hU hx hy hxy) 4
  simp only []
  linarith

/-! ### Certified bounds for the weights and their integrals

Rational point bounds for `sin`, `cos`, `s`, `w₁`, `w₃` on the grid `r/8192`, from the
Taylor bounds `sinT`/`cosT` (orders 10/11) with outward rounding (`Cert.down`/`Cert.up`).
The integrals `J_j(n/8192)` are bracketed by `antitone_bracket`/`monotone_bracket`. -/

namespace Cert32

open Cert

def qcosT (n : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range n, (-1) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℚ)

def stp : ℚ := 1 / 8192
def gp (n : ℕ) : ℚ := n * stp

def sinL (u : ℚ) : ℚ := down (qsinT 10 u)
def sinU (u : ℚ) : ℚ := up (qsinT 11 u)
def cosL (u : ℚ) : ℚ := down (qcosT 10 u)
def cosU (u : ℚ) : ℚ := up (qcosT 11 u)
def sL (u : ℚ) : ℚ := down (u / sinU u)
def sU (u : ℚ) : ℚ := up (u / sinL u)
def dnL (u : ℚ) : ℚ := if 0 ≤ cosL u then sinU u else sinL u
def dnU (u : ℚ) : ℚ := if 0 ≤ cosU u then sinL u else sinU u
def w1L (u : ℚ) : ℚ := down (u * cosL u / dnL u)
def w1U (u : ℚ) : ℚ := up (u * cosU u / dnU u)
def w3L (u : ℚ) : ℚ := down (2 * u ^ 3 * cosL u / dnL u ^ 3)
def w3U (u : ℚ) : ℚ := up (2 * u ^ 3 * cosU u / dnU u ^ 3)

def J1L (n : ℕ) : ℚ := stp * ∑ r ∈ Finset.Icc 1 n, w1L (gp r)
def J1U (n : ℕ) : ℚ := stp * (∑ r ∈ Finset.Icc 1 n, w1U (gp r) + (1 - w1L (gp n)))
def J3L (n : ℕ) : ℚ := stp * ∑ r ∈ Finset.Icc 1 n, w3L (gp r)
def J3U (n : ℕ) : ℚ := stp * (∑ r ∈ Finset.Icc 1 n, w3U (gp r) + (5 - w3L (gp n)))
def J2L (n : ℕ) : ℚ := stp * ∑ r ∈ Finset.Icc 1 n, sL (gp r) ^ 2 - stp * (sU (gp n) ^ 2 - 1)
def J2U (n : ℕ) : ℚ := stp * ∑ r ∈ Finset.Icc 1 n, sU (gp r) ^ 2
def J4U (n : ℕ) : ℚ := stp * ∑ r ∈ Finset.Icc 1 n, 6 * sU (gp r) ^ 4

def okSin (n : ℕ) : Bool := (List.range n).all fun i => decide (0 < sinL (gp (i + 1)))

/-! #### Soundness of the point bounds -/

theorem cast_qcosT (n : ℕ) (x : ℚ) : ((qcosT n x : ℚ) : ℝ) = cosT n (x : ℝ) := by
  simp [qcosT, cosT]

theorem trig_point (u : ℚ) (hu : 0 ≤ u) :
    (sinL u : ℝ) ≤ Real.sin u ∧ Real.sin u ≤ (sinU u : ℝ) ∧
    (cosL u : ℝ) ≤ Real.cos u ∧ Real.cos u ≤ (cosU u : ℝ) := by
  have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨c9, s9⟩ := trig_bounds 9 u hu'
  obtain ⟨c10, s10⟩ := trig_bounds 10 u hu'
  norm_num at c9 s9 c10 s10
  have d1 : ((sinL u : ℚ) : ℝ) ≤ ((qsinT 10 u : ℚ) : ℝ) := by exact_mod_cast down_le _
  have d2 : ((qsinT 11 u : ℚ) : ℝ) ≤ ((sinU u : ℚ) : ℝ) := by exact_mod_cast le_up _
  have d3 : ((cosL u : ℚ) : ℝ) ≤ ((qcosT 10 u : ℚ) : ℝ) := by exact_mod_cast down_le _
  have d4 : ((qcosT 11 u : ℚ) : ℝ) ≤ ((cosU u : ℚ) : ℝ) := by exact_mod_cast le_up _
  rw [cast_qsinT] at d1 d2
  rw [cast_qcosT] at d3 d4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem sfun_point (u : ℚ) (hu : 0 < u) (hs : 0 < sinL u) :
    (sL u : ℝ) ≤ sfun u ∧ sfun u ≤ (sU u : ℝ) ∧ 0 ≤ (sL u : ℝ) := by
  obtain ⟨h1, h2, -, -⟩ := trig_point u hu.le
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hsl : (0 : ℝ) < (sinL u : ℝ) := by exact_mod_cast hs
  have hsin : 0 < Real.sin u := lt_of_lt_of_le hsl h1
  have hsu : (0 : ℝ) < (sinU u : ℝ) := lt_of_lt_of_le hsin h2
  have hsuq : (0 : ℚ) < sinU u := by exact_mod_cast hsu
  have hsf : sfun u = (u : ℝ) / Real.sin u := by simp [sfun, hu'.ne']
  have e1 : ((sL u : ℚ) : ℝ) ≤ ((u / sinU u : ℚ) : ℝ) := by exact_mod_cast down_le _
  have e2 : ((u / sinL u : ℚ) : ℝ) ≤ ((sU u : ℚ) : ℝ) := by exact_mod_cast le_up _
  push_cast at e1 e2
  refine ⟨?_, ?_, ?_⟩
  · rw [hsf]; exact e1.trans (div_le_div_of_nonneg_left hu'.le hsin h2)
  · rw [hsf]; exact (div_le_div_of_nonneg_left hu'.le hsl h1).trans e2
  · have : (0 : ℚ) ≤ sL u := by
      unfold sL down
      refine div_nonneg ?_ Den_pos.le
      exact Int.cast_nonneg.mpr (Int.floor_nonneg.mpr
        (mul_nonneg (div_nonneg hu.le hsuq.le) Den_pos.le))
    exact_mod_cast this

/-- Interval quotient `x/y` for `x ∈ [xl, xu]`, `y ∈ [yl, yu]`, `0 < yl`. -/
theorem quot_bounds {x y xl xu yl yu : ℝ} (hyl : 0 < yl) (hy1 : yl ≤ y) (hy2 : y ≤ yu)
    (hx1 : xl ≤ x) (hx2 : x ≤ xu) :
    xl / (if 0 ≤ xl then yu else yl) ≤ x / y ∧ x / y ≤ xu / (if 0 ≤ xu then yl else yu) := by
  have hy : 0 < y := lt_of_lt_of_le hyl hy1
  have hyu : 0 < yu := lt_of_lt_of_le hy hy2
  constructor
  · split_ifs with hc
    · calc xl / yu ≤ xl / y := div_le_div_of_nonneg_left hc hy hy2
        _ ≤ x / y := div_le_div_of_nonneg_right hx1 hy.le
    · push_neg at hc
      calc xl / yl ≤ xl / y := by
            rw [div_le_div_iff₀ hyl hy]; nlinarith
        _ ≤ x / y := div_le_div_of_nonneg_right hx1 hy.le
  · split_ifs with hc
    · calc x / y ≤ xu / y := div_le_div_of_nonneg_right hx2 hy.le
        _ ≤ xu / yl := div_le_div_of_nonneg_left hc hyl hy1
    · push_neg at hc
      calc x / y ≤ xu / y := div_le_div_of_nonneg_right hx2 hy.le
        _ ≤ xu / yu := by
            rw [div_le_div_iff₀ hy hyu]; nlinarith

theorem w1f_point (u : ℚ) (hu : 0 < u) (hs : 0 < sinL u) :
    (w1L u : ℝ) ≤ w1f u ∧ w1f u ≤ (w1U u : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := trig_point u hu.le
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hsl : (0 : ℝ) < (sinL u : ℝ) := by exact_mod_cast hs
  have hw : w1f u = ((u : ℝ) * Real.cos u) / Real.sin u := by simp [w1f, hu'.ne']
  have hq := quot_bounds hsl h1 h2 (mul_le_mul_of_nonneg_left h3 hu'.le)
    (mul_le_mul_of_nonneg_left h4 hu'.le)
  have e1 : ((w1L u : ℚ) : ℝ) ≤ ((u * cosL u / dnL u : ℚ) : ℝ) := by exact_mod_cast down_le _
  have e2 : ((u * cosU u / dnU u : ℚ) : ℝ) ≤ ((w1U u : ℚ) : ℝ) := by exact_mod_cast le_up _
  have hdl : ((dnL u : ℚ) : ℝ) = if 0 ≤ (u : ℝ) * (cosL u : ℝ) then (sinU u : ℝ) else (sinL u : ℝ) := by
    unfold dnL
    have : (0 ≤ cosL u) ↔ (0 ≤ (u : ℝ) * (cosL u : ℝ)) := by
      rw [mul_nonneg_iff_of_pos_left hu']; exact Rat.cast_nonneg.symm
    by_cases hc : 0 ≤ cosL u
    · rw [if_pos hc, if_pos (this.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (this.mpr h))]
  have hdu : ((dnU u : ℚ) : ℝ) = if 0 ≤ (u : ℝ) * (cosU u : ℝ) then (sinL u : ℝ) else (sinU u : ℝ) := by
    unfold dnU
    have : (0 ≤ cosU u) ↔ (0 ≤ (u : ℝ) * (cosU u : ℝ)) := by
      rw [mul_nonneg_iff_of_pos_left hu']; exact Rat.cast_nonneg.symm
    by_cases hc : 0 ≤ cosU u
    · rw [if_pos hc, if_pos (this.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (this.mpr h))]
  push_cast at e1 e2
  rw [hdl] at e1
  rw [hdu] at e2
  rw [hw]
  exact ⟨e1.trans hq.1, hq.2.trans e2⟩

theorem w3f_point (u : ℚ) (hu : 0 < u) (hs : 0 < sinL u) :
    (w3L u : ℝ) ≤ w3f u ∧ w3f u ≤ (w3U u : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := trig_point u hu.le
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hsl : (0 : ℝ) < (sinL u : ℝ) := by exact_mod_cast hs
  have hsin : 0 < Real.sin u := lt_of_lt_of_le hsl h1
  have hw : w3f u = (2 * (u : ℝ) ^ 3 * Real.cos u) / Real.sin u ^ 3 := by simp [w3f, hu'.ne']
  have hc3 : (0 : ℝ) < 2 * (u : ℝ) ^ 3 := by positivity
  have hq := quot_bounds (pow_pos hsl 3) (pow_le_pow_left hsl.le h1 3) (pow_le_pow_left hsin.le h2 3)
    (mul_le_mul_of_nonneg_left h3 hc3.le) (mul_le_mul_of_nonneg_left h4 hc3.le)
  have e1 : ((w3L u : ℚ) : ℝ) ≤ ((2 * u ^ 3 * cosL u / dnL u ^ 3 : ℚ) : ℝ) := by
    exact_mod_cast down_le _
  have e2 : ((2 * u ^ 3 * cosU u / dnU u ^ 3 : ℚ) : ℝ) ≤ ((w3U u : ℚ) : ℝ) := by
    exact_mod_cast le_up _
  have hdl : ((dnL u : ℚ) : ℝ) ^ 3 = if 0 ≤ 2 * (u : ℝ) ^ 3 * (cosL u : ℝ) then
      (sinU u : ℝ) ^ 3 else (sinL u : ℝ) ^ 3 := by
    unfold dnL
    have : (0 ≤ cosL u) ↔ (0 ≤ 2 * (u : ℝ) ^ 3 * (cosL u : ℝ)) := by
      rw [mul_nonneg_iff_of_pos_left hc3]; exact Rat.cast_nonneg.symm
    by_cases hc : 0 ≤ cosL u
    · rw [if_pos hc, if_pos (this.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (this.mpr h))]
  have hdu : ((dnU u : ℚ) : ℝ) ^ 3 = if 0 ≤ 2 * (u : ℝ) ^ 3 * (cosU u : ℝ) then
      (sinL u : ℝ) ^ 3 else (sinU u : ℝ) ^ 3 := by
    unfold dnU
    have : (0 ≤ cosU u) ↔ (0 ≤ 2 * (u : ℝ) ^ 3 * (cosU u : ℝ)) := by
      rw [mul_nonneg_iff_of_pos_left hc3]; exact Rat.cast_nonneg.symm
    by_cases hc : 0 ≤ cosU u
    · rw [if_pos hc, if_pos (this.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (this.mpr h))]
  push_cast at e1 e2
  rw [hdl] at e1
  rw [hdu] at e2
  rw [hw]
  exact ⟨e1.trans hq.1, hq.2.trans e2⟩

/-! #### Integrals on the grid -/

theorem gp_cast (n : ℕ) : ((gp n : ℚ) : ℝ) = n * (1 / 8192 : ℝ) := by
  simp [gp, stp]

theorem stp_cast : ((stp : ℚ) : ℝ) = 1 / 8192 := by simp [stp]

theorem gp_pos (r : ℕ) (hr : 1 ≤ r) : (0 : ℚ) < gp r := by
  unfold gp stp
  have : (1 : ℚ) ≤ r := by exact_mod_cast hr
  positivity

theorem gp_lt_pi (n : ℕ) (hn : n ≤ 21500) : ((gp n : ℚ) : ℝ) < π := by
  have := Real.pi_gt_d6
  rw [gp_cast]
  have : (n : ℝ) ≤ 21500 := by exact_mod_cast hn
  nlinarith

theorem okSin_spec {n : ℕ} (hok : okSin n = true) : ∀ r, 1 ≤ r → r ≤ n → 0 < sinL (gp r) := by
  intro r h1 h2
  unfold okSin at hok
  rw [List.all_eq_true] at hok
  have := hok (r - 1) (List.mem_range.mpr (by omega))
  rw [show r - 1 + 1 = r by omega] at this
  simpa using this

theorem grid_eq (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    (r : ℝ) * (((gp n : ℚ) : ℝ) / n) = ((gp r : ℚ) : ℝ) := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [gp_cast, gp_cast]
  field_simp
  ring

theorem step_eq (n : ℕ) (hn : 1 ≤ n) : ((gp n : ℚ) : ℝ) / n = ((stp : ℚ) : ℝ) := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [gp_cast, stp_cast]
  field_simp
  ring

/-- Bracket for an antitone weight from rational point bounds. -/
theorem bracket_anti {w : ℝ → ℝ} {wL wU : ℚ → ℚ} (w0 : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hmono : AntitoneOn w (Set.Icc 0 ((gp n : ℚ) : ℝ))) (hw0 : w 0 = w0)
    (hpt : ∀ r, 1 ≤ r → r ≤ n → (wL (gp r) : ℝ) ≤ w (gp r) ∧ w (gp r) ≤ (wU (gp r) : ℝ)) :
    ((stp * ∑ r ∈ Finset.Icc 1 n, wL (gp r) : ℚ) : ℝ) ≤ ∫ u in (0 : ℝ)..((gp n : ℚ) : ℝ), w u ∧
    ∫ u in (0 : ℝ)..((gp n : ℚ) : ℝ), w u ≤
      ((stp * (∑ r ∈ Finset.Icc 1 n, wU (gp r)) : ℚ) : ℝ) + (stp : ℝ) * (w0 - (wL (gp n) : ℝ)) := by
  have hU : (0 : ℝ) < ((gp n : ℚ) : ℝ) := by exact_mod_cast gp_pos n hn
  have hb := antitone_bracket hU n hn hmono
  simp only [grid_eq n hn] at hb
  rw [step_eq n hn] at hb
  have hstp : (0 : ℝ) ≤ ((stp : ℚ) : ℝ) := by rw [stp_cast]; norm_num
  have hlo : ∑ r ∈ Finset.Icc 1 n, ((wL (gp r) : ℚ) : ℝ) ≤ ∑ r ∈ Finset.Icc 1 n, w (gp r) :=
    Finset.sum_le_sum fun r hr => (hpt r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2).1
  have hhi : ∑ r ∈ Finset.Icc 1 n, w (gp r) ≤ ∑ r ∈ Finset.Icc 1 n, ((wU (gp r) : ℚ) : ℝ) :=
    Finset.sum_le_sum fun r hr => (hpt r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2).2
  have hend := (hpt n hn le_rfl).1
  push_cast
  rw [hw0] at hb
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo hstp, hb.1]
  · nlinarith [mul_le_mul_of_nonneg_left hhi hstp, mul_le_mul_of_nonneg_left hend hstp, hb.2]

/-- Bracket for a monotone weight from rational point bounds. -/
theorem bracket_mono {f : ℝ → ℝ} {fL fU : ℚ → ℚ} (f0 : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hmono : MonotoneOn f (Set.Icc 0 ((gp n : ℚ) : ℝ))) (hf0 : f 0 = f0)
    (hpt : ∀ r, 1 ≤ r → r ≤ n → (fL (gp r) : ℝ) ≤ f (gp r) ∧ f (gp r) ≤ (fU (gp r) : ℝ)) :
    ((stp * ∑ r ∈ Finset.Icc 1 n, fL (gp r) : ℚ) : ℝ) - (stp : ℝ) * ((fU (gp n) : ℝ) - f0) ≤
      ∫ u in (0 : ℝ)..((gp n : ℚ) : ℝ), f u ∧
    ∫ u in (0 : ℝ)..((gp n : ℚ) : ℝ), f u ≤ ((stp * ∑ r ∈ Finset.Icc 1 n, fU (gp r) : ℚ) : ℝ) := by
  have hU : (0 : ℝ) < ((gp n : ℚ) : ℝ) := by exact_mod_cast gp_pos n hn
  have hb := monotone_bracket hU n hn hmono
  simp only [grid_eq n hn] at hb
  rw [step_eq n hn] at hb
  have hstp : (0 : ℝ) ≤ ((stp : ℚ) : ℝ) := by rw [stp_cast]; norm_num
  have hlo : ∑ r ∈ Finset.Icc 1 n, ((fL (gp r) : ℚ) : ℝ) ≤ ∑ r ∈ Finset.Icc 1 n, f (gp r) :=
    Finset.sum_le_sum fun r hr => (hpt r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2).1
  have hhi : ∑ r ∈ Finset.Icc 1 n, f (gp r) ≤ ∑ r ∈ Finset.Icc 1 n, ((fU (gp r) : ℚ) : ℝ) :=
    Finset.sum_le_sum fun r hr => (hpt r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2).2
  have hend := (hpt n hn le_rfl).2
  push_cast
  rw [hf0] at hb
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo hstp, mul_le_mul_of_nonneg_left hend hstp, hb.2]
  · nlinarith [mul_le_mul_of_nonneg_left hhi hstp, hb.1]

/-- The four integral brackets at a grid point `n/8192`, `1 ≤ n ≤ 21500`. -/
theorem J_bounds (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 21500)
    (hs : ∀ r, 1 ≤ r → r ≤ n → 0 < sinL (gp r)) :
    ((J1L n : ℚ) : ℝ) ≤ ∫ u in (0 : ℝ)..((gp n : ℚ) : ℝ), w1f u ∧
    ∫ u in (0 : ℝ)..((gp n : ℚ) : ℝ), w1f u ≤ ((J1U n : ℚ) : ℝ) ∧
    ((J3L n : ℚ) : ℝ) ≤ ∫ u in (0 : ℝ)..((gp n : ℚ) : ℝ), w3f u ∧
    ∫ u in (0 : ℝ)..((gp n : ℚ) : ℝ), w3f u ≤ ((J3U n : ℚ) : ℝ) ∧
    ((J2L n : ℚ) : ℝ) ≤ ∫ u in (0 : ℝ)..((gp n : ℚ) : ℝ), sfun u ^ 2 ∧
    ∫ u in (0 : ℝ)..((gp n : ℚ) : ℝ), sfun u ^ 2 ≤ ((J2U n : ℚ) : ℝ) ∧
    ∫ u in (0 : ℝ)..((gp n : ℚ) : ℝ), 6 * sfun u ^ 4 ≤ ((J4U n : ℚ) : ℝ) := by
  have hπ := gp_lt_pi n hn'
  have hpos : ∀ r, 1 ≤ r → 0 < gp r := fun r hr => gp_pos r hr
  have hsf0 : sfun 0 = 1 := by simp [sfun]
  have h1 := bracket_anti (w := w1f) (wL := w1L) (wU := w1U) 1 n hn (w1f_antitoneOn hπ)
    (by simp [w1f]) (fun r h1 h2 => w1f_point _ (hpos r h1) (hs r h1 h2))
  have h3 := bracket_anti (w := w3f) (wL := w3L) (wU := w3U) 5 n hn (w3f_antitoneOn hπ)
    (by simp [w3f]) (fun r h1 h2 => w3f_point _ (hpos r h1) (hs r h1 h2))
  have hsq : ∀ r, 1 ≤ r → r ≤ n → ((sL (gp r) ^ 2 : ℚ) : ℝ) ≤ sfun (gp r) ^ 2 ∧
      sfun (gp r) ^ 2 ≤ ((sU (gp r) ^ 2 : ℚ) : ℝ) := by
    intro r h1 h2
    obtain ⟨a, b, c⟩ := sfun_point _ (hpos r h1) (hs r h1 h2)
    push_cast
    exact ⟨pow_le_pow_left c a 2, pow_le_pow_left (c.trans a) b 2⟩
  have h2 := bracket_mono (f := fun u => sfun u ^ 2) (fL := fun q => sL q ^ 2)
    (fU := fun q => sU q ^ 2) 1 n hn (sfun_sq_monotoneOn hπ) (by simp [hsf0]) hsq
  have h4pt : ∀ r, 1 ≤ r → r ≤ n → ((6 * sL (gp r) ^ 4 : ℚ) : ℝ) ≤ 6 * sfun (gp r) ^ 4 ∧
      6 * sfun (gp r) ^ 4 ≤ ((6 * sU (gp r) ^ 4 : ℚ) : ℝ) := by
    intro r h1 h2
    obtain ⟨a, b, c⟩ := sfun_point _ (hpos r h1) (hs r h1 h2)
    push_cast
    have := pow_le_pow_left c a 4
    have := pow_le_pow_left (c.trans a) b 4
    constructor <;> linarith
  have h4 := bracket_mono (f := fun u => 6 * sfun u ^ 4) (fL := fun q => 6 * sL q ^ 4)
    (fU := fun q => 6 * sU q ^ 4) 6 n hn (sfun_pow4_monotoneOn hπ) (by simp [hsf0]) h4pt
  unfold J1L J1U J3L J3U J2L J2U J4U
  push_cast at h1 h3 h2 h4 ⊢
  refine ⟨h1.1, by linarith [h1.2], h3.1, by linarith [h3.2], by linarith [h2.1], h2.2, h4.2⟩

/-! #### Monotonicity of `J_j` in the upper limit -/

theorem J_mono_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hi1 : IntervalIntegrable f MeasureTheory.volume 0 a)
    (hi2 : IntervalIntegrable f MeasureTheory.volume a b)
    (hf : ∀ u ∈ Set.Icc a b, 0 ≤ f u) :
    ∫ u in (0 : ℝ)..a, f u ≤ ∫ u in (0 : ℝ)..b, f u := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hab hf)

theorem J_mono_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hi1 : IntervalIntegrable f MeasureTheory.volume 0 a)
    (hi2 : IntervalIntegrable f MeasureTheory.volume a b)
    (hf : ∀ u ∈ Set.Icc a b, f u ≤ 0) :
    ∫ u in (0 : ℝ)..b, f u ≤ ∫ u in (0 : ℝ)..a, f u := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hab
    (fun u hu => neg_nonneg.mpr (hf u hu))
  rw [intervalIntegral.integral_neg] at this
  exact add_le_of_nonpos_right (neg_nonneg.mp this)

/-- Interval integrability on `[c, d] ⊂ [0, 2.7]` of the four weights (monotone there). -/
theorem weights_integrable (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hc' : c ≤ 2.7) (hd' : d ≤ 2.7) :
    IntervalIntegrable w1f MeasureTheory.volume c d ∧
    IntervalIntegrable w3f MeasureTheory.volume c d ∧
    IntervalIntegrable (fun u => sfun u ^ 2) MeasureTheory.volume c d ∧
    IntervalIntegrable (fun u => 6 * sfun u ^ 4) MeasureTheory.volume c d := by
  have hπ : (2.7 : ℝ) < π := by have := Real.pi_gt_d6; linarith
  have hsub : Set.uIcc c d ⊆ Set.Icc 0 2.7 := by
    rcases le_total c d with h | h
    · rw [Set.uIcc_of_le h]; exact Set.Icc_subset_Icc hc hd'
    · rw [Set.uIcc_of_ge h]; exact Set.Icc_subset_Icc hd hc'
  exact ⟨((w1f_antitoneOn hπ).mono hsub).intervalIntegrable,
    ((w3f_antitoneOn hπ).mono hsub).intervalIntegrable,
    ((sfun_sq_monotoneOn hπ).mono hsub).intervalIntegrable,
    ((sfun_pow4_monotoneOn hπ).mono hsub).intervalIntegrable⟩

theorem w1f_nonpos {u : ℝ} (h1 : π / 2 ≤ u) (h2 : u < π) : w1f u ≤ 0 := by
  have hu : 0 < u := by linarith [Real.pi_pos]
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu h2
  have hc := Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])
  simp only [w1f, if_neg hu.ne']
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hu.le hc) hs.le

theorem w3f_nonpos {u : ℝ} (h1 : π / 2 ≤ u) (h2 : u < π) : w3f u ≤ 0 := by
  have hu : 0 < u := by linarith [Real.pi_pos]
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu h2
  have hc := Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])
  simp only [w3f, if_neg hu.ne']
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc) (by positivity)

/-- Every `U ∈ [gp n₀, gp (n₀ + wK)]` lies in some cell `[gp (n₀ + wk), gp (n₀ + wk + w)]`. -/
theorem cover (n0 w K : ℕ) (hw : 1 ≤ w) (hK : 1 ≤ K) (U : ℝ)
    (h1 : ((gp n0 : ℚ) : ℝ) ≤ U) (h2 : U ≤ ((gp (n0 + w * K) : ℚ) : ℝ)) :
    ∃ k, k < K ∧ ((gp (n0 + w * k) : ℚ) : ℝ) ≤ U ∧ U ≤ ((gp (n0 + w * k + w) : ℚ) : ℝ) := by
  rw [gp_cast] at h1 h2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (U * 8192 - n0) / w := ⟨_, rfl⟩
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have ht0 : 0 ≤ t := by rw [ht]; apply div_nonneg _ hw'.le; linarith
  have htK : t ≤ K := by
    rw [ht, div_le_iff₀ hw']; push_cast at h2; linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = min ⌊t⌋₊ (K - 1) := ⟨_, rfl⟩
  have hkK : k < K := by rw [hk]; omega
  refine ⟨k, hkK, ?_, ?_⟩
  · rw [gp_cast]
    have hk1 : (k : ℝ) ≤ t := by
      have : k ≤ ⌊t⌋₊ := by rw [hk]; exact min_le_left _ _
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le ht0)
    rw [ht, le_div_iff₀ hw'] at hk1
    push_cast
    nlinarith
  · rw [gp_cast]
    have hk2 : t ≤ (k : ℝ) + 1 := by
      rcases Nat.lt_or_ge ⌊t⌋₊ (K - 1) with h | h
      · have : k = ⌊t⌋₊ := by rw [hk]; exact min_eq_left h.le
        rw [this]; exact (Nat.lt_floor_add_one t).le
      · have : k = K - 1 := by rw [hk]; exact min_eq_right h
        rw [this]
        have : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub hK]; simp
        rw [this]; linarith
    rw [ht, div_le_iff₀ hw'] at hk2
    push_cast
    nlinarith

/-! #### The checkers -/

def chk_i : Bool :=
  decide (0 < J1L 20348) && decide (1 - w1L (gp 20348) < 2000 / gp 20348 * J1L 20348) &&
  decide (J1U 20378 < 0)

def cell_ii_iii (a : ℕ) : Bool :=
  decide ((129501 / 1000000 : ℚ) ≤ J2L a / (4 * gp (a + 4) ^ 3)) &&
  decide (J2U (a + 4) / (4 * gp a ^ 3) + (sU (gp (a + 4)) ^ 2 - 1) / (4 * gp a ^ 2 * 2000) ≤
    131906 / 1000000) &&
  decide (max |J3L (a + 4)| |J3U a| / (8 * gp a ^ 4) + (5 - w3L (gp (a + 4))) / (8 * gp a ^ 3 * 2000) ≤
    57737 / 1000000) &&
  decide (0 ≤ J2L a) && decide (0 ≤ sU (gp (a + 4)) ^ 2 - 1) && decide (0 ≤ 5 - w3L (gp (a + 4)))

def chk_ii_iii : Bool := (List.range 8).all fun k => cell_ii_iii (20347 + 4 * k)

def cell_iv (a : ℕ) : Bool :=
  decide (J4U (a + 300) / (16 * gp a ^ 5) + (6 * sU (gp (a + 300)) ^ 4 - 6) / (16 * gp a ^ 4 * 2000) ≤
    852654 / 1000000) && decide (0 ≤ J4U (a + 300)) && decide (0 ≤ 6 * sU (gp (a + 300)) ^ 4 - 6)

def chk_iv : Bool := (List.range 7).all fun k => cell_iv (19329 + 300 * k)

theorem dmono {x X y Y : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hy : 0 < y) (hyY : y ≤ Y) :
    x / Y ≤ X / y :=
  (div_le_div_of_nonneg_left hx hy hyY).trans (div_le_div_of_nonneg_right hxX hy.le)

end Cert32

namespace Cert32

/-! #### Fast evaluation of the checkers

`native_decide` runs the checkers in Lean's interpreter. A `Finset.sum` over about 20,000
terms nests that many additions and overflows the stack, and recomputing every long sum in
each cell is slow. `ssum` is a tail-recursive loop; the long prefix sums are top-level
constants (computed once and cached), and each cell only adds its last few terms. The
theorems `chk_*_eq` show that the fast checkers agree with the specifications `chk_*` used
in the proofs. -/

/-- `ssum g i k acc = acc + g i + g (i + 1) + ⋯ + g (i + k - 1)`, as a loop. -/
def ssum (g : ℕ → ℚ) : ℕ → ℕ → ℚ → ℚ
  | _, 0, acc => acc
  | i, k + 1, acc => ssum g (i + 1) k (acc + g i)

theorem ssum_zero (g : ℕ → ℚ) (i : ℕ) (acc : ℚ) : ssum g i 0 acc = acc := rfl

theorem ssum_succ (g : ℕ → ℚ) (i k : ℕ) (acc : ℚ) :
    ssum g i (k + 1) acc = ssum g (i + 1) k (acc + g i) := rfl

theorem ssum_eq (g : ℕ → ℚ) : ∀ (k i : ℕ) (acc : ℚ),
    ssum g i k acc = acc + ∑ r ∈ Finset.Ico i (i + k), g r
  | 0, i, acc => by simp [ssum_zero]
  | k + 1, i, acc => by
    rw [ssum_succ, ssum_eq g k (i + 1),
      Finset.sum_eq_sum_Ico_succ_bot (show i < i + (k + 1) by omega),
      show i + 1 + k = i + (k + 1) by omega]
    ring

theorem ssum_Icc (g : ℕ → ℚ) (n : ℕ) : ssum g 1 n 0 = ∑ r ∈ Finset.Icc 1 n, g r := by
  rw [ssum_eq, zero_add, add_comm 1 n, Nat.Ico_succ_right]

theorem ssum_append (g : ℕ → ℚ) : ∀ (k1 k2 i : ℕ) (acc : ℚ),
    ssum g i (k1 + k2) acc = ssum g (i + k1) k2 (ssum g i k1 acc)
  | 0, k2, i, acc => by simp [ssum_zero]
  | k1 + 1, k2, i, acc => by
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega, ssum_succ, ssum_succ,
      ssum_append g k1 k2 (i + 1), show i + 1 + k1 = i + (k1 + 1) by omega]

/-- Extending a precomputed prefix sum `ssum g 1 b 0` to the full sum up to `a ≥ b`. -/
theorem ssum_ext (g : ℕ → ℚ) (b a : ℕ) (hab : b ≤ a) :
    ssum g (1 + b) (a - b) (ssum g 1 b 0) = ∑ r ∈ Finset.Icc 1 a, g r := by
  rw [← ssum_append, Nat.add_sub_cancel' hab, ssum_Icc]

def g1L (r : ℕ) : ℚ := w1L (gp r)
def g1U (r : ℕ) : ℚ := w1U (gp r)
def g2L (r : ℕ) : ℚ := sL (gp r) ^ 2
def g2U (r : ℕ) : ℚ := sU (gp r) ^ 2
def g3L (r : ℕ) : ℚ := w3L (gp r)
def g3U (r : ℕ) : ℚ := w3U (gp r)
def g4U (r : ℕ) : ℚ := 6 * sU (gp r) ^ 4

/-- Long prefix sums, computed once. -/
def B2L : ℚ := ssum g2L 1 20347 0
def B2U : ℚ := ssum g2U 1 20347 0
def B3L : ℚ := ssum g3L 1 20347 0
def B3U : ℚ := ssum g3U 1 20347 0
def B4U : ℚ := ssum g4U 1 19629 0

def J1Lf (n : ℕ) : ℚ := stp * ssum g1L 1 n 0
def J1Uf (n : ℕ) : ℚ := stp * (ssum g1U 1 n 0 + (1 - w1L (gp n)))
def J2Lf (n : ℕ) : ℚ := stp * ssum g2L (1 + 20347) (n - 20347) B2L - stp * (sU (gp n) ^ 2 - 1)
def J2Uf (n : ℕ) : ℚ := stp * ssum g2U (1 + 20347) (n - 20347) B2U
def J3Lf (n : ℕ) : ℚ := stp * ssum g3L (1 + 20347) (n - 20347) B3L
def J3Uf (n : ℕ) : ℚ := stp * (ssum g3U (1 + 20347) (n - 20347) B3U + (5 - w3L (gp n)))
def J4Uf (n : ℕ) : ℚ := stp * ssum g4U (1 + 19629) (n - 19629) B4U

theorem J1Lf_eq (n : ℕ) : J1Lf n = J1L n := by
  unfold J1Lf J1L; rw [ssum_Icc]; rfl
theorem J1Uf_eq (n : ℕ) : J1Uf n = J1U n := by
  unfold J1Uf J1U; rw [ssum_Icc]; rfl
theorem J2Lf_eq (n : ℕ) (h : 20347 ≤ n) : J2Lf n = J2L n := by
  unfold J2Lf J2L B2L; rw [ssum_ext g2L 20347 n h]; rfl
theorem J2Uf_eq (n : ℕ) (h : 20347 ≤ n) : J2Uf n = J2U n := by
  unfold J2Uf J2U B2U; rw [ssum_ext g2U 20347 n h]; rfl
theorem J3Lf_eq (n : ℕ) (h : 20347 ≤ n) : J3Lf n = J3L n := by
  unfold J3Lf J3L B3L; rw [ssum_ext g3L 20347 n h]; rfl
theorem J3Uf_eq (n : ℕ) (h : 20347 ≤ n) : J3Uf n = J3U n := by
  unfold J3Uf J3U B3U; rw [ssum_ext g3U 20347 n h]; rfl
theorem J4Uf_eq (n : ℕ) (h : 19629 ≤ n) : J4Uf n = J4U n := by
  unfold J4Uf J4U B4U; rw [ssum_ext g4U 19629 n h]; rfl

def chk_i_fast : Bool :=
  decide (0 < J1Lf 20348) && decide (1 - w1L (gp 20348) < 2000 / gp 20348 * J1Lf 20348) &&
  decide (J1Uf 20378 < 0)

theorem chk_i_eq : chk_i = chk_i_fast := by
  unfold chk_i_fast; rw [J1Lf_eq, J1Uf_eq]; rfl

def cell_ii_iii_fast (a : ℕ) : Bool :=
  decide ((129501 / 1000000 : ℚ) ≤ J2Lf a / (4 * gp (a + 4) ^ 3)) &&
  decide (J2Uf (a + 4) / (4 * gp a ^ 3) + (sU (gp (a + 4)) ^ 2 - 1) / (4 * gp a ^ 2 * 2000) ≤
    131906 / 1000000) &&
  decide (max |J3Lf (a + 4)| |J3Uf a| / (8 * gp a ^ 4) + (5 - w3L (gp (a + 4))) / (8 * gp a ^ 3 * 2000) ≤
    57737 / 1000000) &&
  decide (0 ≤ J2Lf a) && decide (0 ≤ sU (gp (a + 4)) ^ 2 - 1) && decide (0 ≤ 5 - w3L (gp (a + 4)))

theorem cell_ii_iii_eq (a : ℕ) (ha : 20347 ≤ a) : cell_ii_iii a = cell_ii_iii_fast a := by
  unfold cell_ii_iii_fast
  rw [J2Lf_eq a ha, J2Uf_eq (a + 4) (by omega), J3Lf_eq (a + 4) (by omega), J3Uf_eq a ha]
  rfl

def chk_ii_iii_fast : Bool := (List.range 8).all fun k => cell_ii_iii_fast (20347 + 4 * k)

theorem chk_ii_iii_eq : chk_ii_iii = chk_ii_iii_fast := by
  have h : (fun k => cell_ii_iii (20347 + 4 * k)) = (fun k => cell_ii_iii_fast (20347 + 4 * k)) :=
    funext fun k => cell_ii_iii_eq _ (by omega)
  unfold chk_ii_iii chk_ii_iii_fast
  rw [h]

def cell_iv_fast (a : ℕ) : Bool :=
  decide (J4Uf (a + 300) / (16 * gp a ^ 5) + (6 * sU (gp (a + 300)) ^ 4 - 6) / (16 * gp a ^ 4 * 2000) ≤
    852654 / 1000000) && decide (0 ≤ J4Uf (a + 300)) && decide (0 ≤ 6 * sU (gp (a + 300)) ^ 4 - 6)

theorem cell_iv_eq (a : ℕ) (ha : 19329 ≤ a) : cell_iv a = cell_iv_fast a := by
  unfold cell_iv_fast
  rw [J4Uf_eq (a + 300) (by omega)]
  rfl

def chk_iv_fast : Bool := (List.range 7).all fun k => cell_iv_fast (19329 + 300 * k)

theorem chk_iv_eq : chk_iv = chk_iv_fast := by
  have h : (fun k => cell_iv (19329 + 300 * k)) = (fun k => cell_iv_fast (19329 + 300 * k)) :=
    funext fun k => cell_iv_eq _ (by omega)
  unfold chk_iv chk_iv_fast
  rw [h]

end Cert32

theorem cert32_okSin : Cert32.okSin 21429 = true := by native_decide
theorem cert32_i : Cert32.chk_i = true := by
  rw [Cert32.chk_i_eq]; native_decide
theorem cert32_ii_iii : Cert32.chk_ii_iii = true := by
  rw [Cert32.chk_ii_iii_eq]; native_decide
theorem cert32_iv : Cert32.chk_iv = true := by
  rw [Cert32.chk_iv_eq]; native_decide

/-! ### Numerical facts for Proposition 3.2

With `J_j(U) = ∫_0^U w_j`, the five facts below are the only numerical input. -/

open Cert32 in
/-- Common facts for the numerical lemmas of Proposition 3.2. -/
theorem num32_setup : (∀ r, 1 ≤ r → r ≤ 21429 → 0 < sinL (gp r)) ∧
    ∀ n, 1 ≤ n → n ≤ 21429 → 0 < ((gp n : ℚ) : ℝ) ∧ ((gp n : ℚ) : ℝ) < π ∧
      ((gp n : ℚ) : ℝ) ≤ 2.7 := by
  refine ⟨okSin_spec cert32_okSin, fun n h1 h2 => ⟨by exact_mod_cast gp_pos n h1,
    gp_lt_pi n (by omega), ?_⟩⟩
  rw [gp_cast]
  have : (n : ℝ) ≤ 21429 := by exact_mod_cast h2
  linarith

open Cert32 in
theorem num32_i_lo : 0 < ∫ u in (0 : ℝ)..(π * 0.790624), w1f u ∧
    1 - w1f (π * 0.790624) < 2000 / (π * 0.790624) * ∫ u in (0 : ℝ)..(π * 0.790624), w1f u := by
  have hπ := Real.pi_gt_d6
  have hπ' := Real.pi_lt_d6
  obtain ⟨hsin, hgp⟩ := num32_setup
  have hc := cert32_i
  simp only [chk_i, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨c1, c2⟩, -⟩ := hc
  obtain ⟨hb0, hbπ, hb27⟩ := hgp 20348 (by norm_num) (by norm_num)
  have hbval : ((gp 20348 : ℚ) : ℝ) = 20348 / 8192 := by rw [gp_cast]; norm_num
  have hUb : π * 0.790624 ≤ ((gp 20348 : ℚ) : ℝ) := by rw [hbval]; nlinarith
  have hU0 : 0 < π * 0.790624 := by positivity
  have hUh : π / 2 ≤ π * 0.790624 := by nlinarith
  obtain ⟨hJ1, -⟩ := J_bounds 20348 (by norm_num) (by norm_num) (fun r h1 h2 => hsin r h1 (by omega))
  have hint := weights_integrable
  have hmono := J_mono_neg (f := w1f) hUb (hint 0 _ le_rfl hU0.le (by norm_num) (by linarith)).1
    (hint _ _ hU0.le hb0.le (by linarith) hb27).1
    (fun u hu => w1f_nonpos (by linarith [hu.1]) (by linarith [hu.2]))
  have c1' : (0 : ℝ) < ((J1L 20348 : ℚ) : ℝ) := by exact_mod_cast c1
  have c2' : ((1 - w1L (gp 20348) : ℚ) : ℝ) < ((2000 / gp 20348 * J1L 20348 : ℚ) : ℝ) := by
    exact_mod_cast c2
  push_cast at c2'
  have hJpos : 0 < ∫ u in (0 : ℝ)..(π * 0.790624), w1f u := by linarith
  refine ⟨hJpos, ?_⟩
  have hw := w1f_antitoneOn hbπ ⟨hU0.le, hUb⟩ ⟨hb0.le, le_rfl⟩ hUb
  have hwL := (w1f_point (gp 20348) (gp_pos 20348 (by norm_num)) (hsin 20348 (by norm_num) (by norm_num))).1
  have hcmp : 2000 / ((gp 20348 : ℚ) : ℝ) * ((J1L 20348 : ℚ) : ℝ) ≤
      2000 / (π * 0.790624) * ∫ u in (0 : ℝ)..(π * 0.790624), w1f u :=
    mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hU0 hUb) (hJ1.trans hmono) c1'.le
      (by positivity)
  linarith

open Cert32 in
theorem num32_i_hi : ∫ u in (0 : ℝ)..(π * 0.791829), w1f u < 0 := by
  have hπ := Real.pi_gt_d6
  have hπ' := Real.pi_lt_d6
  obtain ⟨hsin, hgp⟩ := num32_setup
  have hc := cert32_i
  simp only [chk_i, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨-, c3⟩ := hc
  obtain ⟨ha0, haπ, ha27⟩ := hgp 20378 (by norm_num) (by norm_num)
  have haval : ((gp 20378 : ℚ) : ℝ) = 20378 / 8192 := by rw [gp_cast]; norm_num
  have haU : ((gp 20378 : ℚ) : ℝ) ≤ π * 0.791829 := by rw [haval]; nlinarith
  have hUπ : π * 0.791829 < π := by nlinarith
  have hUh : π / 2 ≤ ((gp 20378 : ℚ) : ℝ) := by rw [haval]; nlinarith
  obtain ⟨-, hJ1, -⟩ := J_bounds 20378 (by norm_num) (by norm_num) (fun r h1 h2 => hsin r h1 (by omega))
  have hint := weights_integrable
  have hmono := J_mono_neg (f := w1f) haU (hint 0 _ le_rfl ha0.le (by norm_num) ha27).1
    (hint _ _ ha0.le (by linarith) ha27 (by nlinarith)).1
    (fun u hu => w1f_nonpos (by linarith [hu.1]) (by linarith [hu.2]))
  have c3' : ((J1U 20378 : ℚ) : ℝ) < 0 := by exact_mod_cast c3
  linarith

open Cert32 in
theorem num32_ii (U : ℝ) (hU : U ∈ Set.Icc (π * 0.790624) (π * 0.791829)) :
    0.129501 ≤ (∫ u in (0 : ℝ)..U, sfun u ^ 2) / (4 * U ^ 3) ∧
    (∫ u in (0 : ℝ)..U, sfun u ^ 2) / (4 * U ^ 3) + (sfun U ^ 2 - 1) / (4 * U ^ 2 * 2000) ≤
      0.131906 := by
  have hπ := Real.pi_gt_d6
  have hπ' := Real.pi_lt_d6
  obtain ⟨hsin, hgp⟩ := num32_setup
  have hlo : ((gp 20347 : ℚ) : ℝ) ≤ U := by
    rw [gp_cast]; push_cast; nlinarith [hU.1]
  have hhi : U ≤ ((gp (20347 + 4 * 8) : ℚ) : ℝ) := by
    rw [gp_cast]; push_cast; nlinarith [hU.2]
  obtain ⟨k, hk, hka, hkb⟩ := cover 20347 4 8 (by norm_num) (by norm_num) U hlo hhi
  have hcell := cert32_ii_iii
  unfold chk_ii_iii at hcell
  rw [List.all_eq_true] at hcell
  have hc := hcell k (List.mem_range.mpr hk)
  simp only [cell_ii_iii, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, -⟩, c4⟩, c5⟩, -⟩ := hc
  obtain ⟨ha0, haπ, ha27⟩ := hgp (20347 + 4 * k) (by omega) (by omega)
  obtain ⟨hb0, hbπ, hb27⟩ := hgp (20347 + 4 * k + 4) (by omega) (by omega)
  have hJa := (J_bounds (20347 + 4 * k) (by omega) (by omega)
    (fun r h1 h2 => hsin r h1 (by omega))).2.2.2.2.1
  have hJb := (J_bounds (20347 + 4 * k + 4) (by omega) (by omega)
    (fun r h1 h2 => hsin r h1 (by omega))).2.2.2.2.2.1
  have hint := weights_integrable
  have hU0 : 0 < U := lt_of_lt_of_le ha0 hka
  have hm1 := J_mono_pos (f := fun u => sfun u ^ 2) hka
    (hint 0 _ le_rfl ha0.le (by norm_num) ha27).2.2.1
    (hint _ _ ha0.le hU0.le ha27 (by linarith)).2.2.1 (fun u _ => sq_nonneg _)
  have hm2 := J_mono_pos (f := fun u => sfun u ^ 2) hkb
    (hint 0 _ le_rfl hU0.le (by norm_num) (by linarith)).2.2.1
    (hint _ _ hU0.le hb0.le (by linarith) hb27).2.2.1 (fun u _ => sq_nonneg _)
  have hJ0 : 0 ≤ ∫ u in (0 : ℝ)..U, sfun u ^ 2 :=
    intervalIntegral.integral_nonneg hU0.le (fun u _ => sq_nonneg _)
  have c1' := (Rat.cast_le (K := ℝ)).mpr c1
  have c2' := (Rat.cast_le (K := ℝ)).mpr c2
  have c4' : (0 : ℝ) ≤ ((J2L (20347 + 4 * k) : ℚ) : ℝ) := by exact_mod_cast c4
  push_cast at c1' c2'
  have hU3 : ((gp (20347 + 4 * k) : ℚ) : ℝ) ^ 3 ≤ U ^ 3 := pow_le_pow_left ha0.le hka 3
  have hU3' : U ^ 3 ≤ ((gp (20347 + 4 * k + 4) : ℚ) : ℝ) ^ 3 := pow_le_pow_left hU0.le hkb 3
  have hU2 : ((gp (20347 + 4 * k) : ℚ) : ℝ) ^ 2 ≤ U ^ 2 := pow_le_pow_left ha0.le hka 2
  constructor
  · calc (0.129501 : ℝ) ≤ ((J2L (20347 + 4 * k) : ℚ) : ℝ) /
          (4 * ((gp (20347 + 4 * k + 4) : ℚ) : ℝ) ^ 3) := by linarith
      _ ≤ (∫ u in (0 : ℝ)..U, sfun u ^ 2) / (4 * U ^ 3) :=
          dmono c4' (hJa.trans hm1) (by positivity) (by linarith)
  · have hsU := one_le_sfun hbπ ⟨hU0.le, hkb⟩
    have hsb := sfun_monotoneOn hbπ ⟨hU0.le, hkb⟩ ⟨hb0.le, le_rfl⟩ hkb
    have hsbU := (sfun_point (gp (20347 + 4 * k + 4)) (gp_pos _ (by omega)) (hsin _ (by omega) (by omega))).2.1
    have hsq : sfun U ^ 2 ≤ ((sU (gp (20347 + 4 * k + 4)) : ℚ) : ℝ) ^ 2 :=
      pow_le_pow_left (by linarith) (hsb.trans hsbU) 2
    have t1 := dmono hJ0 (hm2.trans hJb) (by positivity : (0 : ℝ) < 4 * ((gp (20347 + 4 * k) : ℚ) : ℝ) ^ 3)
      (by linarith : 4 * ((gp (20347 + 4 * k) : ℚ) : ℝ) ^ 3 ≤ 4 * U ^ 3)
    have t2 := dmono (sub_nonneg.mpr (one_le_pow₀ hsU) : (0 : ℝ) ≤ sfun U ^ 2 - 1) (by linarith : sfun U ^ 2 - 1 ≤
      ((sU (gp (20347 + 4 * k + 4)) : ℚ) : ℝ) ^ 2 - 1)
      (by positivity : (0 : ℝ) < 4 * ((gp (20347 + 4 * k) : ℚ) : ℝ) ^ 2 * 2000)
      (by linarith [hU2] : 4 * ((gp (20347 + 4 * k) : ℚ) : ℝ) ^ 2 * 2000 ≤ 4 * U ^ 2 * 2000)
    linarith

open Cert32 in
theorem num32_iii (U : ℝ) (hU : U ∈ Set.Icc (π * 0.790624) (π * 0.791829)) :
    |∫ u in (0 : ℝ)..U, w3f u| / (8 * U ^ 4) + (5 - w3f U) / (8 * U ^ 3 * 2000) ≤ 0.057737 := by
  have hπ := Real.pi_gt_d6
  have hπ' := Real.pi_lt_d6
  obtain ⟨hsin, hgp⟩ := num32_setup
  have hlo : ((gp 20347 : ℚ) : ℝ) ≤ U := by
    rw [gp_cast]; push_cast; nlinarith [hU.1]
  have hhi : U ≤ ((gp (20347 + 4 * 8) : ℚ) : ℝ) := by
    rw [gp_cast]; push_cast; nlinarith [hU.2]
  obtain ⟨k, hk, hka, hkb⟩ := cover 20347 4 8 (by norm_num) (by norm_num) U hlo hhi
  have hcell := cert32_ii_iii
  unfold chk_ii_iii at hcell
  rw [List.all_eq_true] at hcell
  have hc := hcell k (List.mem_range.mpr hk)
  simp only [cell_ii_iii, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨-, -⟩, c3⟩, -⟩, -⟩, c6⟩ := hc
  obtain ⟨ha0, haπ, ha27⟩ := hgp (20347 + 4 * k) (by omega) (by omega)
  obtain ⟨hb0, hbπ, hb27⟩ := hgp (20347 + 4 * k + 4) (by omega) (by omega)
  have hJa := (J_bounds (20347 + 4 * k) (by omega) (by omega)
    (fun r h1 h2 => hsin r h1 (by omega))).2.2.2.1
  have hJb := (J_bounds (20347 + 4 * k + 4) (by omega) (by omega)
    (fun r h1 h2 => hsin r h1 (by omega))).2.2.1
  have hint := weights_integrable
  have hU0 : 0 < U := lt_of_lt_of_le ha0 hka
  have haH : π / 2 ≤ ((gp (20347 + 4 * k) : ℚ) : ℝ) := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [gp_cast]; push_cast; linarith
  have hm1 := J_mono_neg (f := w3f) hka (hint 0 _ le_rfl ha0.le (by norm_num) ha27).2.1
    (hint _ _ ha0.le hU0.le ha27 (by linarith)).2.1
    (fun u hu => w3f_nonpos (by linarith [hu.1]) (by linarith [hu.2, hbπ]))
  have hm2 := J_mono_neg (f := w3f) hkb (hint 0 _ le_rfl hU0.le (by norm_num) (by linarith)).2.1
    (hint _ _ hU0.le hb0.le (by linarith) hb27).2.1
    (fun u hu => w3f_nonpos (by linarith [hu.1]) (by linarith [hu.2, hbπ]))
  have habs : |∫ u in (0 : ℝ)..U, w3f u| ≤
      max |((J3L (20347 + 4 * k + 4) : ℚ) : ℝ)| |((J3U (20347 + 4 * k) : ℚ) : ℝ)| :=
    abs_le_max_abs_abs (hJb.trans hm2) (hm1.trans hJa)
  have c3' := (Rat.cast_le (K := ℝ)).mpr c3
  push_cast at c3'
  have hw3 := w3f_antitoneOn hbπ ⟨hU0.le, hkb⟩ ⟨hb0.le, le_rfl⟩ hkb
  have hw3L := (w3f_point (gp (20347 + 4 * k + 4)) (gp_pos _ (by omega)) (hsin _ (by omega) (by omega))).1
  have hw3U : w3f U ≤ 0 := w3f_nonpos (by linarith) (by linarith)
  have hU4 : ((gp (20347 + 4 * k) : ℚ) : ℝ) ^ 4 ≤ U ^ 4 := pow_le_pow_left ha0.le hka 4
  have hU3 : ((gp (20347 + 4 * k) : ℚ) : ℝ) ^ 3 ≤ U ^ 3 := pow_le_pow_left ha0.le hka 3
  have t1 := dmono (abs_nonneg _) habs
    (by positivity : (0 : ℝ) < 8 * ((gp (20347 + 4 * k) : ℚ) : ℝ) ^ 4)
    (by linarith : 8 * ((gp (20347 + 4 * k) : ℚ) : ℝ) ^ 4 ≤ 8 * U ^ 4)
  have t2 := dmono (by linarith : (0 : ℝ) ≤ 5 - w3f U)
    (by linarith : 5 - w3f U ≤ 5 - ((w3L (gp (20347 + 4 * k + 4)) : ℚ) : ℝ))
    (by positivity : (0 : ℝ) < 8 * ((gp (20347 + 4 * k) : ℚ) : ℝ) ^ 3 * 2000)
    (by linarith [hU3] : 8 * ((gp (20347 + 4 * k) : ℚ) : ℝ) ^ 3 * 2000 ≤ 8 * U ^ 3 * 2000)
  linarith

open Cert32 in
theorem num32_iv (U : ℝ) (hU : U ∈ Set.Icc (π * 0.790624 - 0.124274) (π * 0.791829 + 0.124274)) :
    (∫ u in (0 : ℝ)..U, 6 * sfun u ^ 4) / (16 * U ^ 5) +
      (6 * sfun U ^ 4 - 6) / (16 * U ^ 4 * 2000) ≤ 0.852654 := by
  have hπ := Real.pi_gt_d6
  have hπ' := Real.pi_lt_d6
  obtain ⟨hsin, hgp⟩ := num32_setup
  have hlo : ((gp 19329 : ℚ) : ℝ) ≤ U := by
    rw [gp_cast]; push_cast; nlinarith [hU.1]
  have hhi : U ≤ ((gp (19329 + 300 * 7) : ℚ) : ℝ) := by
    rw [gp_cast]; push_cast; nlinarith [hU.2]
  obtain ⟨k, hk, hka, hkb⟩ := cover 19329 300 7 (by norm_num) (by norm_num) U hlo hhi
  have hcell := cert32_iv
  unfold chk_iv at hcell
  rw [List.all_eq_true] at hcell
  have hc := hcell k (List.mem_range.mpr hk)
  simp only [cell_iv, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨c1, -⟩, -⟩ := hc
  obtain ⟨ha0, haπ, ha27⟩ := hgp (19329 + 300 * k) (by omega) (by omega)
  obtain ⟨hb0, hbπ, hb27⟩ := hgp (19329 + 300 * k + 300) (by omega) (by omega)
  have hJb := (J_bounds (19329 + 300 * k + 300) (by omega) (by omega)
    (fun r h1 h2 => hsin r h1 (by omega))).2.2.2.2.2.2
  have hint := weights_integrable
  have hU0 : 0 < U := lt_of_lt_of_le ha0 hka
  have hm := J_mono_pos (f := fun u => 6 * sfun u ^ 4) hkb
    (hint 0 _ le_rfl hU0.le (by norm_num) (by linarith)).2.2.2
    (hint _ _ hU0.le hb0.le (by linarith) hb27).2.2.2
    (fun u _ => by show (0 : ℝ) ≤ 6 * sfun u ^ 4; positivity)
  have hJ0 : 0 ≤ ∫ u in (0 : ℝ)..U, 6 * sfun u ^ 4 :=
    intervalIntegral.integral_nonneg hU0.le (fun u _ => by positivity)
  have c1' := (Rat.cast_le (K := ℝ)).mpr c1
  push_cast at c1'
  have hsU := one_le_sfun hbπ ⟨hU0.le, hkb⟩
  have hsb := sfun_monotoneOn hbπ ⟨hU0.le, hkb⟩ ⟨hb0.le, le_rfl⟩ hkb
  have hsbU := (sfun_point (gp (19329 + 300 * k + 300)) (gp_pos _ (by omega)) (hsin _ (by omega) (by omega))).2.1
  have hs4 : sfun U ^ 4 ≤ ((sU (gp (19329 + 300 * k + 300)) : ℚ) : ℝ) ^ 4 :=
    pow_le_pow_left (by linarith) (hsb.trans hsbU) 4
  have hs4' : 1 ≤ sfun U ^ 4 := one_le_pow₀ hsU
  have hU5 : ((gp (19329 + 300 * k) : ℚ) : ℝ) ^ 5 ≤ U ^ 5 := pow_le_pow_left ha0.le hka 5
  have hU4 : ((gp (19329 + 300 * k) : ℚ) : ℝ) ^ 4 ≤ U ^ 4 := pow_le_pow_left ha0.le hka 4
  have t1 := dmono hJ0 (hm.trans hJb)
    (by positivity : (0 : ℝ) < 16 * ((gp (19329 + 300 * k) : ℚ) : ℝ) ^ 5)
    (by linarith : 16 * ((gp (19329 + 300 * k) : ℚ) : ℝ) ^ 5 ≤ 16 * U ^ 5)
  have t2 := dmono (by linarith : (0 : ℝ) ≤ 6 * sfun U ^ 4 - 6)
    (by linarith : 6 * sfun U ^ 4 - 6 ≤ 6 * ((sU (gp (19329 + 300 * k + 300)) : ℚ) : ℝ) ^ 4 - 6)
    (by positivity : (0 : ℝ) < 16 * ((gp (19329 + 300 * k) : ℚ) : ℝ) ^ 4 * 2000)
    (by linarith [hU4] : 16 * ((gp (19329 + 300 * k) : ℚ) : ℝ) ^ 4 * 2000 ≤ 16 * U ^ 4 * 2000)
  linarith





/-! ### Proof of Proposition 3.2 -/

/-- Rescaling: with `θ = 2U/m`, `S/θ^k = m^{k+1} ((U/m) S)/(2^k U^{k+1})`. -/
theorem sum_scale {S θ U m : ℝ} (hm : 0 < m) (hU : 0 < U) (hθ : θ = 2 * U / m) (k : ℕ) :
    S / θ ^ k = m ^ (k + 1) * ((U / m) * S) / (2 ^ k * U ^ (k + 1)) := by
  subst hθ
  have hm' := hm.ne'
  have hU' := hU.ne'
  field_simp <;> ring

set_option maxHeartbeats 4000000 in
/-- Proposition 3.2. -/
theorem prop_3_2 (m : ℕ) (hm : 2000 ≤ m) :
    (0.790624 ≤ m * thetaStar m / (2 * π) ∧ m * thetaStar m / (2 * π) ≤ 0.791829) ∧
    (0.129501 * (m : ℝ) ^ 3 ≤ A m ∧ A m ≤ 0.131906 * (m : ℝ) ^ 3) ∧
    |iteratedDeriv 3 (phi m) (thetaStar m)| ≤ 0.057737 * (m : ℝ) ^ 4 ∧
    ∀ θ, |θ - thetaStar m| ≤ 4 / Real.sqrt (A m) →
      |iteratedDeriv 4 (phi m) θ| ≤ 0.852654 * (m : ℝ) ^ 5 := by
  have hπ := Real.pi_pos
  have hπ6 := Real.pi_gt_d6
  have hπ6' := Real.pi_lt_d6
  have hm1 : 1 ≤ m := by omega
  have hM : (2000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hmne : (m : ℝ) ≠ 0 := hm0.ne'
  obtain ⟨hθU, hmax⟩ := thetaStar_spec m hm1
  have hzero : deriv (phi m) (thetaStar m) = 0 :=
    (hmax.isLocalMax (isOpen_Ioo.mem_nhds hθU)).deriv_eq_zero
  -- `θ = 2U/m` lies in `(0, 2π/m)` for `U ∈ (0, π)`, and `mθ/2 = U`
  have hθof : ∀ U : ℝ, 0 < U → U < π → 2 * U / m ∈ Set.Ioo 0 (2 * π / m) := by
    intro U h0 h1
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff_of_pos_right hm0]; linarith
  have hUof : ∀ U : ℝ, (m : ℝ) * (2 * U / m) / 2 = U := by
    intro U; field_simp <;> ring
  have hderiv1 : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * π / m), deriv (phi m) θ = phiD 1 dls1 m θ := by
    intro θ hθ
    rw [(hasDerivAt_phi m θ hθ).deriv]
    unfold phiD dls1
    simp only [pow_one]
  -- (i) the location of `θ*`
  have hloc : ∀ U : ℝ, 0 < U → U < π → (0 < ∫ u in (0 : ℝ)..U, w1f u ∧
      1 - w1f U < 2000 / U * ∫ u in (0 : ℝ)..U, w1f u) → 0 < deriv (phi m) (2 * U / m) := by
    intro U h0 h1 ⟨hJ, hJV⟩
    have hθ := hθof U h0 h1
    have hs := (phiD_sums m hθ).1
    rw [hUof] at hs
    have hb := (antitone_bracket h0 m hm1 (w1f_antitoneOn h1)).2
    have hw0 : w1f 0 = 1 := by simp [w1f]
    rw [hw0] at hb
    -- `Σ ≥ (m/U) J - (1 - w₁(U)) > 0`
    have hsum : 0 < ∑ r ∈ Finset.Icc 1 m, w1f (r * (U / m)) := by
      have hUm : 0 < U / m := by positivity
      have h2 : (m : ℝ) / U * ∫ u in (0 : ℝ)..U, w1f u ≥ 2000 / U * ∫ u in (0 : ℝ)..U, w1f u :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM h0.le) hJ.le
      have hmU : (m : ℝ) / U * (U / m) = 1 := by field_simp <;> ring
      have h3 : (m : ℝ) / U * ∫ u in (0 : ℝ)..U, w1f u ≤
          ∑ r ∈ Finset.Icc 1 m, w1f (r * (U / m)) + (1 - w1f U) := by
        calc (m : ℝ) / U * ∫ u in (0 : ℝ)..U, w1f u
            ≤ (m : ℝ) / U * (U / m * (∑ r ∈ Finset.Icc 1 m, w1f (r * (U / m)) + (1 - w1f U))) :=
              mul_le_mul_of_nonneg_left hb (by positivity)
          _ = _ := by rw [← mul_assoc, hmU, one_mul]
      linarith
    rw [hderiv1 _ hθ]
    have hθ0 : 0 < 2 * U / m := hθ.1
    have : 0 < 2 * U / m * phiD 1 dls1 m (2 * U / m) := by rw [hs]; exact hsum
    exact pos_of_mul_pos_right this hθ0.le
  have hloc' : ∀ U : ℝ, 0 < U → U < π → ∫ u in (0 : ℝ)..U, w1f u < 0 →
      deriv (phi m) (2 * U / m) < 0 := by
    intro U h0 h1 hJ
    have hθ := hθof U h0 h1
    have hs := (phiD_sums m hθ).1
    rw [hUof] at hs
    have hb := (antitone_bracket h0 m hm1 (w1f_antitoneOn h1)).1
    have hUm : 0 < U / m := by positivity
    have hsum : ∑ r ∈ Finset.Icc 1 m, w1f (r * (U / m)) < 0 := by
      by_contra hc
      push_neg at hc
      have := mul_nonneg hUm.le hc
      linarith
    rw [hderiv1 _ hθ]
    have hθ0 : 0 < 2 * U / m := hθ.1
    have : 2 * U / m * phiD 1 dls1 m (2 * U / m) < 0 := by rw [hs]; exact hsum
    by_contra hc
    push_neg at hc
    have := mul_nonneg hθ0.le hc
    linarith
  have hUa0 : 0 < π * 0.790624 := by positivity
  have hUaπ : π * 0.790624 < π := by linarith
  have hUb0 : 0 < π * 0.791829 := by positivity
  have hUbπ : π * 0.791829 < π := by linarith
  have hda := hloc _ hUa0 hUaπ num32_i_lo
  have hdb := hloc' _ hUb0 hUbπ num32_i_hi
  have hθa := hθof _ hUa0 hUaπ
  have hθb := hθof _ hUb0 hUbπ
  have hanti := deriv_phi_strictAnti m hm1
  have hlt_a : 2 * (π * 0.790624) / m < thetaStar m := by
    by_contra hc
    push_neg at hc
    rcases hc.lt_or_eq with h | h
    · have := hanti hθU hθa h
      linarith
    · rw [h] at hzero; linarith
  have hlt_b : thetaStar m < 2 * (π * 0.791829) / m := by
    by_contra hc
    push_neg at hc
    rcases hc.lt_or_eq with h | h
    · have := hanti hθb hθU h
      linarith
    · rw [← h] at hzero; linarith
  -- `U* = mθ*/2 ∈ [U_a, U_b]`
  obtain ⟨Us, hUs⟩ : ∃ Us : ℝ, Us = m * thetaStar m / 2 := ⟨_, rfl⟩
  have hθs : thetaStar m = 2 * Us / m := by rw [hUs]; field_simp <;> ring
  have hUsa : π * 0.790624 ≤ Us := by
    rw [hUs]
    have := mul_lt_mul_of_pos_left hlt_a hm0
    rw [show (m : ℝ) * (2 * (π * 0.790624) / m) = 2 * (π * 0.790624) by field_simp] at this
    linarith
  have hUsb : Us ≤ π * 0.791829 := by
    rw [hUs]
    have := mul_lt_mul_of_pos_left hlt_b hm0
    rw [show (m : ℝ) * (2 * (π * 0.791829) / m) = 2 * (π * 0.791829) by field_simp] at this
    linarith
  have hUs0 : 0 < Us := by linarith
  have hUsπ : Us < π := by linarith
  have hUsm : (m : ℝ) * thetaStar m / 2 / m = Us / m := by rw [hUs]
  have hc_lo : 0.790624 ≤ m * thetaStar m / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    have : (m : ℝ) * thetaStar m = 2 * Us := by rw [hUs]; ring
    rw [this]; linarith
  have hc_hi : m * thetaStar m / (2 * π) ≤ 0.791829 := by
    rw [div_le_iff₀ (by positivity)]
    have : (m : ℝ) * thetaStar m = 2 * Us := by rw [hUs]; ring
    rw [this]; linarith
  obtain ⟨hd2, hd3, hd4⟩ := iteratedDeriv_phi m hθU
  obtain ⟨-, hs2, hs3, -, -⟩ := phiD_sums m hθU
  rw [hUsm] at hs2 hs3
  have hθs0 : 0 < thetaStar m := hθU.1
  -- (ii) `A`
  obtain ⟨S2, hS2⟩ : ∃ S, S = ∑ r ∈ Finset.Icc 1 m, sfun (r * (Us / m)) ^ 2 := ⟨_, rfl⟩
  have hA : A m = S2 / thetaStar m ^ 2 := by
    unfold A
    rw [hd2, eq_div_iff (by positivity), hS2]
    linarith [hs2]
  have hAscale := sum_scale (S := S2) hm0 hUs0 hθs 2
  have hb2 := monotone_bracket hUs0 m hm1 (sfun_sq_monotoneOn hUsπ)
  rw [← hS2] at hb2
  have hsf0 : sfun 0 = 1 := by simp [sfun]
  simp only [hsf0, one_pow] at hb2
  obtain ⟨hn2lo, hn2hi⟩ := num32_ii Us ⟨hUsa, hUsb⟩
  have hsU : 1 ≤ sfun Us := one_le_sfun hUsπ ⟨hUs0.le, le_rfl⟩
  have hsU2 : 1 ≤ sfun Us ^ 2 := one_le_pow₀ hsU
  have hA_lo : 0.129501 * (m : ℝ) ^ 3 ≤ A m := by
    rw [hA, hAscale]
    rw [le_div_iff₀ (by positivity)]
    have h1 : 0.129501 * (4 * Us ^ 3) ≤ ∫ u in (0 : ℝ)..Us, sfun u ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at hn2lo; linarith
    have h2 := hb2.1
    have hm3 : 0 ≤ (m : ℝ) ^ (2 + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hm3]
  have hA_hi : A m ≤ 0.131906 * (m : ℝ) ^ 3 := by
    rw [hA, hAscale]
    rw [div_le_iff₀ (by positivity)]
    have hV : (Us / m) * (sfun Us ^ 2 - 1) ≤ 4 * Us ^ 3 * ((sfun Us ^ 2 - 1) / (4 * Us ^ 2 * 2000)) := by
      rw [show 4 * Us ^ 3 * ((sfun Us ^ 2 - 1) / (4 * Us ^ 2 * 2000)) = Us / 2000 * (sfun Us ^ 2 - 1) by
        field_simp <;> ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hUs0.le (by norm_num) hM)
        (by linarith)
    have hJ : (∫ u in (0 : ℝ)..Us, sfun u ^ 2) = 4 * Us ^ 3 * ((∫ u in (0 : ℝ)..Us, sfun u ^ 2) / (4 * Us ^ 3)) := by
      field_simp
    have hsum : (Us / m) * S2 ≤ 4 * Us ^ 3 * 0.131906 := by
      have := hb2.2
      have h4 : 0 < 4 * Us ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hn2hi h4.le]
    have hm3 : 0 ≤ (m : ℝ) ^ (2 + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsum hm3]
  refine ⟨⟨hc_lo, hc_hi⟩, ⟨hA_lo, hA_hi⟩, ?_, ?_⟩
  · -- (iii) `φ'''(θ*)`
    obtain ⟨S3, hS3⟩ : ∃ S, S = ∑ r ∈ Finset.Icc 1 m, w3f (r * (Us / m)) := ⟨_, rfl⟩
    have hphi3 : iteratedDeriv 3 (phi m) (thetaStar m) = S3 / thetaStar m ^ 3 := by
      rw [hd3, eq_div_iff (by positivity), hS3]
      linarith [hs3]
    have hsc := sum_scale (S := S3) hm0 hUs0 hθs 3
    have hb3 := antitone_bracket hUs0 m hm1 (w3f_antitoneOn hUsπ)
    rw [← hS3] at hb3
    have hw30 : w3f 0 = 5 := by simp [w3f]
    rw [hw30] at hb3
    have hn3 := num32_iii Us ⟨hUsa, hUsb⟩
    have hV0 : 0 ≤ 5 - w3f Us := by
      have := w3f_antitoneOn hUsπ ⟨le_refl 0, hUs0.le⟩ ⟨hUs0.le, le_rfl⟩ hUs0.le
      rw [hw30] at this; linarith
    -- `|(U/m) S| ≤ |J₃| + (U/m)(5 - w₃(U))`
    have hP : |(Us / m) * S3| ≤ |∫ u in (0 : ℝ)..Us, w3f u| + (Us / m) * (5 - w3f Us) := by
      have hUm : 0 ≤ Us / m := by positivity
      rw [abs_le]
      constructor
      · have h1 := neg_abs_le (∫ u in (0 : ℝ)..Us, w3f u)
        have h2 := hb3.2
        have e : (Us / m) * (S3 + (5 - w3f Us)) = (Us / m) * S3 + (Us / m) * (5 - w3f Us) := by ring
        rw [e] at h2
        linarith only [h1, h2]
      · have h1 := le_abs_self (∫ u in (0 : ℝ)..Us, w3f u)
        linarith only [h1, hb3.1, mul_nonneg hUm hV0]
    rw [hphi3, hsc, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (3 + 1)),
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 3 * Us ^ (3 + 1)), div_le_iff₀ (by positivity)]
    have hVm : (Us / m) * (5 - w3f Us) ≤ 8 * Us ^ 4 * ((5 - w3f Us) / (8 * Us ^ 3 * 2000)) := by
      rw [show 8 * Us ^ 4 * ((5 - w3f Us) / (8 * Us ^ 3 * 2000)) = Us / 2000 * (5 - w3f Us) by
        field_simp <;> ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hUs0.le (by norm_num) hM) hV0
    have hJ3 : |∫ u in (0 : ℝ)..Us, w3f u| =
        8 * Us ^ 4 * (|∫ u in (0 : ℝ)..Us, w3f u| / (8 * Us ^ 4)) := by field_simp <;> ring
    have hsum : |(Us / m) * S3| ≤ 8 * Us ^ 4 * 0.057737 := by
      have h8 : 0 < 8 * Us ^ 4 := by positivity
      linarith only [hP, hVm, hJ3, mul_le_mul_of_nonneg_left hn3 h8.le]
    have hm4 : 0 ≤ (m : ℝ) ^ (3 + 1) := by positivity
    linarith only [mul_le_mul_of_nonneg_left hsum hm4]
  · -- (iv) `φ''''` on the window
    intro θ hθ
    have hAm : 0 < A m := lt_of_lt_of_le (by positivity) hA_lo
    obtain ⟨U, hU⟩ : ∃ U : ℝ, U = m * θ / 2 := ⟨_, rfl⟩
    have hθU' : θ = 2 * U / m := by rw [hU]; field_simp <;> ring
    -- `|U - U*| ≤ 2m/√A ≤ 0.124274`
    have hwin : |U - Us| ≤ 0.124274 := by
      have h1 : |U - Us| = m / 2 * |θ - thetaStar m| := by
        rw [hU, hUs, show (m : ℝ) * θ / 2 - m * thetaStar m / 2 = m / 2 * (θ - thetaStar m) by ring,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < m / 2)]
      have hsq : Real.sqrt (A m) ^ 2 = A m := Real.sq_sqrt hAm.le
      have hsqpos : 0 < Real.sqrt (A m) := Real.sqrt_pos.mpr hAm
      have h2 : m / 2 * |θ - thetaStar m| ≤ 2 * m / Real.sqrt (A m) := by
        have := mul_le_mul_of_nonneg_left hθ (by positivity : (0 : ℝ) ≤ m / 2)
        calc m / 2 * |θ - thetaStar m| ≤ m / 2 * (4 / Real.sqrt (A m)) := this
          _ = 2 * m / Real.sqrt (A m) := by field_simp <;> ring
      have h3 : 2 * m / Real.sqrt (A m) ≤ 0.124274 := by
        rw [div_le_iff₀ hsqpos]
        -- `(2m)² ≤ 0.124274² A`, since `A ≥ 0.129501 m³` and `m ≥ 2000`
        have hkey : (2 * (m : ℝ)) ^ 2 ≤ (0.124274 * Real.sqrt (A m)) ^ 2 := by
          rw [mul_pow, mul_pow, hsq]
          have h4 : (4 : ℝ) ≤ 0.124274 ^ 2 * 0.129501 * m := by linarith only [hM]
          have h5 := mul_le_mul_of_nonneg_left hA_lo (by norm_num : (0 : ℝ) ≤ 0.124274 ^ 2)
          have h6 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
          linarith only [h5, mul_le_mul_of_nonneg_left h4 h6]
        exact le_of_pow_le_pow_left two_ne_zero (by positivity) hkey
      rw [h1]
      linarith [h2, h3]
    have hU0 : 0 < U := by
      have := (abs_le.mp hwin).1
      linarith
    have hUπ : U < π := by
      have := (abs_le.mp hwin).2
      linarith only [this, hUsb, Real.pi_gt_three]
    have hθin : θ ∈ Set.Ioo 0 (2 * π / m) := by rw [hθU']; exact hθof U hU0 hUπ
    obtain ⟨-, -, -, hneg4, hle4⟩ := phiD_sums m hθin
    have hUm' : (m : ℝ) * θ / 2 / m = U / m := by rw [hU]
    rw [hUm'] at hle4
    have hd4' := (iteratedDeriv_phi m hθin).2.2
    obtain ⟨S4, hS4⟩ : ∃ S, S = ∑ r ∈ Finset.Icc 1 m, 6 * sfun (r * (U / m)) ^ 4 := ⟨_, rfl⟩
    rw [← hS4] at hle4
    have hθ0 : 0 < θ := hθin.1
    have hsc := sum_scale (S := S4) hm0 hU0 hθU' 4
    have hb4 := monotone_bracket hU0 m hm1 (sfun_pow4_monotoneOn hUπ)
    rw [← hS4] at hb4
    simp only [hsf0, one_pow, mul_one] at hb4
    have hn4 := num32_iv U ⟨by linarith [(abs_le.mp hwin).1], by linarith [(abs_le.mp hwin).2]⟩
    have hsU4 : 1 ≤ sfun U := one_le_sfun hUπ ⟨hU0.le, le_rfl⟩
    have hV4 : 0 ≤ 6 * sfun U ^ 4 - 6 := by
      have := one_le_pow₀ (n := 4) hsU4
      linarith only [this]
    -- `|φ''''(θ)| = -φ''''(θ) ≤ S/θ⁴`
    have habs : |iteratedDeriv 4 (phi m) θ| ≤ S4 / θ ^ 4 := by
      rw [hd4', abs_of_nonpos (by nlinarith only [hneg4, pow_pos hθ0 4] : phiD 4 dls4 m θ ≤ 0),
        le_div_iff₀ (by positivity)]
      linarith only [hle4]
    refine habs.trans ?_
    rw [hsc, div_le_iff₀ (by positivity)]
    have hVm : (U / m) * (6 * sfun U ^ 4 - 6) ≤
        16 * U ^ 5 * ((6 * sfun U ^ 4 - 6) / (16 * U ^ 4 * 2000)) := by
      rw [show 16 * U ^ 5 * ((6 * sfun U ^ 4 - 6) / (16 * U ^ 4 * 2000)) = U / 2000 * (6 * sfun U ^ 4 - 6) by
        field_simp <;> ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hU0.le (by norm_num) hM) hV4
    have hsum : (U / m) * S4 ≤ 16 * U ^ 5 * 0.852654 := by
      have h16 : 0 < 16 * U ^ 5 := by positivity
      have hJ4 : (∫ u in (0 : ℝ)..U, 6 * sfun u ^ 4) =
          16 * U ^ 5 * ((∫ u in (0 : ℝ)..U, 6 * sfun u ^ 4) / (16 * U ^ 5)) := by field_simp <;> ring
      linarith only [hb4.2, hVm, hJ4, mul_le_mul_of_nonneg_left hn4 h16.le]
    have hm5 : 0 ≤ (m : ℝ) ^ (4 + 1) := by positivity
    linarith only [mul_le_mul_of_nonneg_left hsum hm5]


end MaxCoeff.Analytic
