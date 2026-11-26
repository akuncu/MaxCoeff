import MaxCoeff.Analytic.Defs
/-!
# §2 Preliminaries

**Status:** this file compiles with Lean v4.15.0 and Mathlib v4.15.0 and is checked by Lean (no `sorry`).
It proves every statement of §2: (2.1), (2.2), Lemmas 2.1–2.5. The numerical inputs of Lemma 2.1 are certified:
`num_L_lo`/`num_L_hi` by alternating Taylor bounds and `norm_num`, and
`num_Lambda_five_sixths`, `num_Hsud_lo`, `num_Hsud_hi` by the rational quadrature in
namespace `Cert` (trapezoid/midpoint rules for the concave `L` on a graded grid of 1000
cells), evaluated with `native_decide` (executed during the build), so the trust base includes
`Lean.ofReduceBool`.
Upper bounds on sums of `L` are stated for products (see the note in `Defs.lean`).
-/

open Real

namespace MaxCoeff.Analytic

/-! ### 2.1 Notation -/

/-- `|cos(nπ)| = 1` for integer `n`. -/
theorem abs_cos_int_mul_pi (n : ℤ) : |Real.cos (n * π)| = 1 := by
  have h := Real.sin_sq_add_cos_sq ((n : ℝ) * π)
  rw [Real.sin_int_mul_pi] at h
  have h2 : |Real.cos (n * π)| ^ 2 = 1 := by rw [sq_abs]; linarith
  have h3 := abs_nonneg (Real.cos (n * π))
  nlinarith

/-- `|sin πt| = sin(π‖t‖)`. -/
theorem abs_sin_pi (t : ℝ) : |Real.sin (π * t)| = Real.sin (π * dnear t) := by
  have hπ := Real.pi_pos
  have hd1 : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have hsplit : π * t = π * (t - round t) + (round t : ℤ) * π := by ring
  rw [hsplit, Real.sin_add, Real.sin_int_mul_pi, mul_zero, add_zero, abs_mul,
    abs_cos_int_mul_pi, mul_one]
  unfold dnear
  rcases le_total 0 (t - round t) with h | h
  · rw [abs_of_nonneg h]
    have hle : (0 : ℝ) ≤ 1 / 2 - (t - round t) := by linarith [(abs_le.mp hd1).2]
    have hm := mul_nonneg hπ.le hle
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le h) (by nlinarith))
  · rw [abs_of_nonpos h, show π * (t - round t) = -(π * -(t - round t)) by ring,
      Real.sin_neg, abs_neg]
    have hle : (0 : ℝ) ≤ 1 / 2 + (t - round t) := by linarith [(abs_le.mp hd1).1]
    have hm := mul_nonneg hπ.le hle
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg hπ.le (by linarith)) (by nlinarith))

/-- `|cos πt| = cos(π‖t‖)`. -/
theorem abs_cos_pi (t : ℝ) : |Real.cos (π * t)| = Real.cos (π * dnear t) := by
  have hπ := Real.pi_pos
  have hd1 : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have hsplit : π * t = π * (t - round t) + (round t : ℤ) * π := by ring
  rw [hsplit, Real.cos_add, Real.sin_int_mul_pi, mul_zero, sub_zero, abs_mul,
    abs_cos_int_mul_pi, mul_one]
  unfold dnear
  rw [show π * |t - round t| = |π * (t - round t)| by rw [abs_mul, abs_of_pos hπ],
    Real.cos_abs]
  apply abs_of_nonneg
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · nlinarith [mul_nonneg hπ.le
      (show (0 : ℝ) ≤ 1 / 2 + (t - round t) by linarith [(abs_le.mp hd1).1])]
  · nlinarith [mul_nonneg hπ.le
      (show (0 : ℝ) ≤ 1 / 2 - (t - round t) by linarith [(abs_le.mp hd1).2])]

/-- (2.1) `4‖t‖ ≤ |2 sin πt| ≤ 2π‖t‖` (Jordan's inequality and `sin x ≤ x`). -/
theorem two_sin_bounds (t : ℝ) :
    4 * dnear t ≤ |2 * Real.sin (π * t)| ∧ |2 * Real.sin (π * t)| ≤ 2 * π * dnear t := by
  have hd0 : 0 ≤ dnear t := abs_nonneg _
  have hd1 : dnear t ≤ 1 / 2 := abs_sub_round t
  have hπ := Real.pi_pos
  have hπne : π ≠ 0 := hπ.ne'
  have hx0 : 0 ≤ π * dnear t := mul_nonneg hπ.le hd0
  rw [abs_mul, abs_two, abs_sin_pi]
  constructor
  · have h := Real.mul_le_sin hx0 (by nlinarith [mul_le_mul_of_nonneg_left hd1 hπ.le])
    have e : 2 / π * (π * dnear t) = 2 * dnear t := by field_simp <;> ring
    rw [e] at h
    linarith
  · have h := Real.sin_le hx0
    linarith

/-- `x cos x ≤ sin x` on `(0, π/2]`. -/
theorem x_mul_cos_le_sin {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 2) :
    x * Real.cos x ≤ Real.sin x := by
  rcases h1.lt_or_eq with h | h
  · have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
    have ht := Real.lt_tan h0 h
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
    linarith
  · rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num

theorem L_eq (t : ℝ) : L t = Real.log (2 * Real.sin (π * t)) := by
  unfold L
  rw [Real.log_abs]

/-- (2.1) `L'(t) = π cot πt` and `π |cot πt| ≤ 1/‖t‖` for `t ∉ ℤ`. -/
theorem L_deriv_bound (t : ℝ) (ht : dnear t ≠ 0) :
    HasDerivAt L (π * Real.cot (π * t)) t ∧ π * |Real.cot (π * t)| ≤ 1 / dnear t := by
  have hd0 : 0 < dnear t := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ht)
  have hπ := Real.pi_pos
  have hsin : 0 < |Real.sin (π * t)| := by
    have := (two_sin_bounds t).1
    rw [abs_mul, abs_two] at this
    linarith
  have hsin' : Real.sin (π * t) ≠ 0 := abs_pos.mp hsin
  constructor
  · have hL : L = fun s => Real.log (2 * Real.sin (π * s)) := funext L_eq
    rw [hL]
    have h1 : HasDerivAt (fun s : ℝ => π * s) (π * 1) t := (hasDerivAt_id' t).const_mul π
    have h2 := ((h1.sin).const_mul 2).log (mul_ne_zero two_ne_zero hsin')
    convert h2 using 1
    rw [Real.cot_eq_cos_div_sin]
    field_simp
    ring
  · rw [Real.cot_eq_cos_div_sin, abs_div, abs_cos_pi, abs_sin_pi]
    have hd1 : dnear t ≤ 1 / 2 := abs_sub_round t
    have hx0 : 0 < π * dnear t := mul_pos hπ hd0
    have hx1 : π * dnear t ≤ π / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hd1 hπ.le]
    have hs : 0 < Real.sin (π * dnear t) :=
      Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
    have key := x_mul_cos_le_sin hx0 hx1
    rw [mul_div_assoc', div_le_div_iff₀ hs hd0]
    linarith

/-- `1 - e^{iz} = 2 sin(z/2) e^{i(z/2 - π/2)}`. -/
theorem one_sub_exp_I (z : ℂ) :
    1 - Complex.exp (Complex.I * z) =
      2 * Complex.sin (z / 2) * Complex.exp (Complex.I * (z / 2 - π / 2)) := by
  have e1 : Complex.I * z = (2 * (z / 2)) * Complex.I := by ring
  have e2 : Complex.I * (z / 2 - π / 2) = (z / 2 - π / 2) * Complex.I := by ring
  rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_two_mul, Complex.sin_two_mul,
    Complex.cos_sub_pi_div_two, Complex.sin_sub_pi_div_two]
  linear_combination (-2 : ℂ) * Complex.sin_sq_add_cos_sq (z / 2)

/-- `|1 - e^{2πiy}| = |2 sin πy|`. -/
theorem norm_one_sub_exp (y : ℝ) :
    ‖1 - Complex.exp (Complex.I * ((2 * π * y : ℝ) : ℂ))‖ = |2 * Real.sin (π * y)| := by
  rw [one_sub_exp_I]
  have hw : Complex.I * (((2 * π * y : ℝ) : ℂ) / 2 - π / 2) =
      ((π * y - π / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hz : ((2 * π * y : ℝ) : ℂ) / 2 = ((π * y : ℝ) : ℂ) := by push_cast; ring
  rw [hw, hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sin,
    show (2 : ℂ) * ((Real.sin (π * y) : ℝ) : ℂ) = ((2 * Real.sin (π * y) : ℝ) : ℂ) by
      norm_cast,
    Complex.norm_real, Real.norm_eq_abs]

open Polynomial in
/-- For a primitive `q`-th root of unity `ζ`: `∏_{j<q} (1 - wζ^j) = 1 - w^q`. -/
theorem prod_one_sub_mul_pow {q : ℕ} (hq : 0 < q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q)
    (w : ℂ) (hw : w ≠ 0) :
    ∏ j ∈ Finset.range q, (1 - w * ζ ^ j) = 1 - w ^ q := by
  have hinj : ∀ i ∈ Finset.range q, ∀ j ∈ Finset.range q, ζ ^ i = ζ ^ j → i = j :=
    fun i hi j hj hij => hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  -- the powers `ζ^j, j < q`, are exactly the `q`-th roots of unity
  have himg : (Finset.range q).image (fun j => ζ ^ j) = nthRootsFinset q ℂ := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
      rw [mem_nthRootsFinset hq, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · apply le_of_eq
      rw [hζ.card_nthRootsFinset, Finset.card_image_of_injOn
        (fun i hi j hj hij => hinj i hi j hj hij), Finset.card_range]
  -- `X^q - 1 = ∏ (X - ζ^j)`, evaluated at `w⁻¹`
  have hpoly := X_pow_sub_one_eq_prod hq hζ
  rw [← himg, Finset.prod_image hinj] at hpoly
  have heval := congrArg (Polynomial.eval w⁻¹) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at heval
  -- multiply through by `w^q`
  have h1 : ∏ j ∈ Finset.range q, (1 - w * ζ ^ j) =
      w ^ q * ∏ j ∈ Finset.range q, (w⁻¹ - ζ ^ j) := by
    rw [show w ^ q = ∏ _j ∈ Finset.range q, w by rw [Finset.prod_const, Finset.card_range],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_sub, mul_inv_cancel₀ hw]
  rw [h1, ← heval, mul_sub, inv_pow, mul_inv_cancel₀ (pow_ne_zero q hw), mul_one]

/-- (2.2) `∏_{j<q} |2 sin π(x + j/q)| = |2 sin πqx|` (product form of
`Σ_j L(x + j/q) = L(qx)`). -/
theorem prod_two_sin (q : ℕ) (hq : 1 ≤ q) (x : ℝ) :
    ∏ j ∈ Finset.range q, |2 * Real.sin (π * (x + j / q))| = |2 * Real.sin (π * (q * x))| := by
  have hq0 : 0 < q := hq
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℂ, ζ = Complex.exp (2 * π * Complex.I / q) := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : ℂ, w = Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hζ : IsPrimitiveRoot ζ q := by
    rw [hζdef]
    exact Complex.isPrimitiveRoot_exp q (by omega)
  have hw : w ≠ 0 := by rw [hwdef]; exact Complex.exp_ne_zero _
  have key := prod_one_sub_mul_pow hq0 hζ w hw
  have hfac : ∀ j : ℕ, w * ζ ^ j = Complex.exp (Complex.I * ((2 * π * (x + j / q) : ℝ) : ℂ)) := by
    intro j
    rw [hwdef, hζdef, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hwq : w ^ q = Complex.exp (Complex.I * ((2 * π * (q * x) : ℝ) : ℂ)) := by
    rw [hwdef, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc ∏ j ∈ Finset.range q, |2 * Real.sin (π * (x + j / q))|
      = ∏ j ∈ Finset.range q, ‖1 - w * ζ ^ j‖ := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hfac, norm_one_sub_exp]
    _ = ‖∏ j ∈ Finset.range q, (1 - w * ζ ^ j)‖ := (norm_prod _ _).symm
    _ = |2 * Real.sin (π * (q * x))| := by rw [key, hwq, norm_one_sub_exp]

/-! ### Integrability of `L` and `∫₀¹ L = 0`

Mathlib `v4.15.0` has no results on `∫ log sin`, so these are proved here.
Near its singularities `|L(t)| ≤ log 2 + 2t^{-1/2}`, which is integrable
(`intervalIntegrable_rpow'`); periodicity extends integrability to every
interval. Then `∫₀¹ L = 0` follows from the doubling identity
`L(2t) = L(t) + L(t + 1/2)` (the case `q = 2` of (2.2)): the three integrals
over `[0,1]` are all equal to `I = ∫₀¹ L`, so `I = 2I`. -/

theorem L_periodic' : Function.Periodic L 1 := by
  intro t
  unfold L
  rw [show π * (t + 1) = π * t + π by ring, Real.sin_add_pi, mul_neg, abs_neg]

theorem L_one_sub (t : ℝ) : L (1 - t) = L t := by
  unfold L
  rw [show π * (1 - t) = π - π * t by ring, Real.sin_pi_sub]

theorem L_le_log_two (t : ℝ) : L t ≤ Real.log 2 := by
  unfold L
  rcases eq_or_ne (Real.sin (π * t)) 0 with h | h
  · rw [h, mul_zero, abs_zero, Real.log_zero]
    exact Real.log_nonneg one_le_two
  · apply Real.log_le_log (abs_pos.mpr (mul_ne_zero two_ne_zero h))
    rw [abs_mul, abs_two]
    linarith [Real.abs_sin_le_one (π * t)]

theorem measurable_L : Measurable L :=
  Real.measurable_log.comp
    (by fun_prop : Continuous fun t : ℝ => |2 * Real.sin (π * t)|).measurable

/-- `-L(t) ≤ 2 t^{-1/2}` on `(0, 1/2]`, from Jordan's inequality and `log y ≤ y - 1`. -/
theorem neg_L_le (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1 / 2) : -L t ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
  have hπ := Real.pi_pos
  have hπne : π ≠ 0 := hπ.ne'
  have hsin : 2 * t ≤ Real.sin (π * t) := by
    have h := Real.mul_le_sin (mul_nonneg hπ.le h0.le)
      (by nlinarith [mul_le_mul_of_nonneg_left h1 hπ.le])
    have e : 2 / π * (π * t) = 2 * t := by field_simp <;> ring
    rw [e] at h
    exact h
  have hL : Real.log (4 * t) ≤ L t := by
    unfold L
    apply Real.log_le_log (by linarith)
    rw [abs_mul, abs_two, abs_of_pos (by linarith : (0 : ℝ) < Real.sin (π * t))]
    linarith
  have hlog : Real.log t ≤ Real.log (4 * t) := Real.log_le_log h0 (by linarith)
  have hr : Real.log (t ^ (-(1 / 2 : ℝ))) ≤ t ^ (-(1 / 2 : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h0 _)
  rw [Real.log_rpow h0] at hr
  linarith

theorem L_intervalIntegrable_half : IntervalIntegrable L MeasureTheory.volume 0 (1 / 2) := by
  have hg : IntervalIntegrable (fun t : ℝ => Real.log 2 + 2 * t ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 (1 / 2) :=
    intervalIntegrable_const.add
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2)
  refine hg.mono_fun measurable_L.aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun t ht => ?_
  rw [Set.uIoc_of_le (by norm_num)] at ht
  have h1 := L_le_log_two t
  have h2 := neg_L_le t ht.1 ht.2
  have h3 : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.1.le _
  have h4 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log 2 + 2 * t ^ (-(1 / 2 : ℝ)))]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem L_intervalIntegrable_unit : IntervalIntegrable L MeasureTheory.volume 0 1 := by
  have h2 : IntervalIntegrable L MeasureTheory.volume (1 / 2) 1 := by
    have h := L_intervalIntegrable_half.comp_sub_left 1
    simp only [L_one_sub] at h
    have e1 : (1 : ℝ) - 0 = 1 := by norm_num
    have e2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [e1, e2] at h
    exact h.symm
  exact L_intervalIntegrable_half.trans h2

/-- `L` is integrable on every interval. -/
theorem L_intervalIntegrable (a b : ℝ) : IntervalIntegrable L MeasureTheory.volume a b := by
  have hunit : ∀ n : ℤ, IntervalIntegrable L MeasureTheory.volume n (n + 1) := by
    intro n
    have h := L_intervalIntegrable_unit.comp_add_right (-(n : ℝ))
    have hper : ∀ x, L (x + -(n : ℝ)) = L x := fun x => by
      have := (L_periodic'.int_mul (-n)) x
      push_cast at this
      simpa using this
    simp only [hper] at h
    rw [show (0 : ℝ) - -(n : ℝ) = n by ring, show (1 : ℝ) - -(n : ℝ) = n + 1 by ring] at h
    exact h
  obtain ⟨N, hN⟩ := exists_nat_ge (max |a| |b|)
  have hcover : IntervalIntegrable L MeasureTheory.volume (-(N : ℝ)) N := by
    have h := IntervalIntegrable.trans_iterate (μ := MeasureTheory.volume) (f := L)
      (a := fun k : ℕ => -(N : ℝ) + k) (n := 2 * N) (fun k _ => by
        have := hunit (-(N : ℤ) + k)
        push_cast at this
        convert this using 1 <;> push_cast <;> ring)
    convert h using 1 <;> push_cast <;> ring
  have hNa : |a| ≤ N := le_trans (le_max_left _ _) hN
  have hNb : |b| ≤ N := le_trans (le_max_right _ _) hN
  have hNN : -(N : ℝ) ≤ N := by linarith [abs_nonneg a]
  refine hcover.mono_set (Set.uIcc_subset_uIcc ?_ ?_)
  · rw [Set.uIcc_of_le hNN]; exact abs_le.mp hNa
  · rw [Set.uIcc_of_le hNN]; exact abs_le.mp hNb

/-- The doubling identity `L(2t) = L(t) + L(t + 1/2)` for `t ∈ (0,1)`, `t ≠ 1/2`. -/
theorem L_double (t : ℝ) (ht : t ≠ 1 / 2) (h01 : t ∈ Set.Ioo (0 : ℝ) 1) :
    L (2 * t) = L t + L (t + 1 / 2) := by
  have hπ := Real.pi_pos
  have hs1 : Real.sin (π * t) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [h01.1]) (by nlinarith [h01.2])).ne'
  have hs2 : Real.sin (π * (t + 1 / 2)) ≠ 0 := by
    have h3 : Real.sin (π * (t - 1 / 2)) ≠ 0 := fun h => ht (by
      have h4 := (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [h01.1])
        (by nlinarith [h01.2])).mp h
      have h5 := (mul_eq_zero.mp h4).resolve_left Real.pi_ne_zero
      linarith)
    rw [show π * (t + 1 / 2) = π * (t - 1 / 2) + π by ring, Real.sin_add_pi]
    exact neg_ne_zero.mpr h3
  have hprod := prod_two_sin 2 (by norm_num) t
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, zero_div, add_zero] at hprod
  unfold L
  rw [← hprod, Real.log_mul (abs_ne_zero.mpr (mul_ne_zero two_ne_zero hs1))
    (abs_ne_zero.mpr (mul_ne_zero two_ne_zero hs2))]

/-- `∫₀¹ L = 0`. -/
theorem integral_L_unit : ∫ t in (0 : ℝ)..1, L t = 0 := by
  set I := ∫ t in (0 : ℝ)..1, L t with hI
  have hae : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      t ∈ Set.uIoc (0 : ℝ) 1 → L (2 * t) = L t + L (t + 1 / 2) := by
    have h1 : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ≠ 1 / 2 := by
      rw [MeasureTheory.ae_iff]; simp [Real.volume_singleton]
    have h2 : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ≠ 1 := by
      rw [MeasureTheory.ae_iff]; simp [Real.volume_singleton]
    filter_upwards [h1, h2] with t ht1 ht2 hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    exact L_double t ht1 ⟨hmem.1, lt_of_le_of_ne hmem.2 ht2⟩
  -- `∫₀¹ L(2t) dt = I`
  have hA : ∫ t in (0 : ℝ)..1, L (2 * t) = I := by
    rw [intervalIntegral.integral_comp_mul_left L two_ne_zero, mul_zero, mul_one,
      ← intervalIntegral.integral_add_adjacent_intervals (L_intervalIntegrable 0 1)
        (L_intervalIntegrable 1 2)]
    have h12 : ∫ t in (1 : ℝ)..2, L t = I := by
      have := L_periodic'.intervalIntegral_add_eq 1 0
      norm_num at this
      rw [this]
    rw [h12, smul_eq_mul]
    ring
  -- `∫₀¹ L(t + 1/2) dt = I`
  have hB : ∫ t in (0 : ℝ)..1, L (t + 1 / 2) = I := by
    rw [intervalIntegral.integral_comp_add_right L (1 / 2), zero_add, add_comm (1 : ℝ) (1 / 2),
      L_periodic'.intervalIntegral_add_eq (1 / 2) 0, zero_add]
  have hBint : IntervalIntegrable (fun t => L (t + 1 / 2)) MeasureTheory.volume 0 1 := by
    simpa using (L_intervalIntegrable (0 + 1 / 2) (1 + 1 / 2)).comp_add_right (1 / 2)
  have hC : ∫ t in (0 : ℝ)..1, L (2 * t) = ∫ t in (0 : ℝ)..1, (L t + L (t + 1 / 2)) :=
    intervalIntegral.integral_congr_ae hae
  rw [intervalIntegral.integral_add (L_intervalIntegrable 0 1) hBint, hA, hB] at hC
  linarith

theorem Λ_periodic : Function.Periodic Λ 1 := by
  intro x
  unfold Λ
  rw [← intervalIntegral.integral_add_adjacent_intervals (L_intervalIntegrable 0 x)
      (L_intervalIntegrable x (x + 1)),
    L_periodic'.intervalIntegral_add_eq x 0, zero_add, integral_L_unit, add_zero]


/-! ### Sign of `L` and the maximum of `Λ` -/

theorem L_nonpos_small {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 6) : L t ≤ 0 := by
  have hπ := Real.pi_pos
  have hb := mul_le_mul_of_nonneg_left h1 hπ.le
  have ht0 : 0 ≤ π * t := mul_nonneg hπ.le h0
  unfold L
  apply Real.log_nonpos (abs_nonneg _)
  have hs0 : 0 ≤ Real.sin (π * t) := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
  have hs1 : Real.sin (π * t) ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem L_nonneg_mid_left {t : ℝ} (h0 : 1 / 6 ≤ t) (h1 : t ≤ 1 / 2) : 0 ≤ L t := by
  have hπ := Real.pi_pos
  have hb0 := mul_le_mul_of_nonneg_left h0 hπ.le
  have hb1 := mul_le_mul_of_nonneg_left h1 hπ.le
  unfold L
  apply Real.log_nonneg
  have hs : 1 / 2 ≤ Real.sin (π * t) := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem L_nonneg_mid {t : ℝ} (h0 : 1 / 6 ≤ t) (h1 : t ≤ 5 / 6) : 0 ≤ L t := by
  rcases le_total t (1 / 2) with h | h
  · exact L_nonneg_mid_left h0 h
  · rw [← L_one_sub]
    exact L_nonneg_mid_left (by linarith) (by linarith)

theorem L_nonpos_large {t : ℝ} (h0 : 5 / 6 ≤ t) (h1 : t ≤ 1) : L t ≤ 0 := by
  rw [← L_one_sub]
  exact L_nonpos_small (by linarith) (by linarith)

/-- `G* = max Λ = Λ(5/6)`. -/
theorem Gstar_eq : Gstar = Λ (5 / 6) ∧ IsGreatest (Set.range Λ) (Λ (5 / 6)) := by
  have hnonpos : ∀ a b : ℝ, a ≤ b → (∀ u ∈ Set.Icc a b, L u ≤ 0) →
      ∫ u in a..b, L u ≤ 0 := by
    intro a b hab h
    have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hab
      (fun u hu => neg_nonneg.mpr (h u hu))
    rw [intervalIntegral.integral_neg] at this
    linarith
  have hsplit : ∀ a b : ℝ, Λ b = Λ a + ∫ u in a..b, L u := fun a b => by
    unfold Λ
    rw [intervalIntegral.integral_add_adjacent_intervals (L_intervalIntegrable 0 a)
      (L_intervalIntegrable a b)]
  have hΛ0 : Λ 0 = 0 := intervalIntegral.integral_same
  have hΛ1 : Λ 1 = 0 := integral_L_unit
  have h56 : 0 ≤ Λ (5 / 6) := by
    have h := hsplit (5 / 6) 1
    have := hnonpos (5 / 6) 1 (by norm_num) fun u hu => L_nonpos_large hu.1 hu.2
    linarith
  have hunit : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → Λ y ≤ Λ (5 / 6) := by
    intro y hy0 hy1
    rcases le_total y (1 / 6) with hy | hy
    · have h := hsplit 0 y
      have := hnonpos 0 y hy0 fun u hu => L_nonpos_small hu.1 (hu.2.trans hy)
      linarith
    · rcases le_total y (5 / 6) with hy' | hy'
      · have h := hsplit y (5 / 6)
        have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hy'
          fun u hu => L_nonneg_mid (hy.trans hu.1) hu.2
        linarith
      · have h := hsplit (5 / 6) y
        have := hnonpos (5 / 6) y hy' fun u hu => L_nonpos_large hu.1 (hu.2.trans hy1)
        linarith
  have hmax : ∀ x, Λ x ≤ Λ (5 / 6) := by
    intro x
    have hx : Λ (x - (⌊x⌋ : ℤ) * 1) = Λ x := Λ_periodic.sub_int_mul_eq ⌊x⌋
    rw [← hx]
    apply hunit
    · have := Int.floor_le x
      linarith
    · have := Int.lt_floor_add_one x
      linarith
  have hg : IsGreatest (Set.range Λ) (Λ (5 / 6)) :=
    ⟨⟨5 / 6, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hmax x⟩
  exact ⟨hg.csSup_eq, hg⟩

/-! ### 2.3 Riemann sums -/

/-- Reindexing `Σ_{r=1}^m f(r) = Σ_{k<m} f(k+1)`. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, f r = ∑ k ∈ Finset.range m, f (k + 1) := by
  induction m with
  | zero => rw [Finset.Icc_eq_empty (by norm_num)]; simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, Finset.sum_range_succ]

/-- Lemma 2.2: a Riemann sum of a function of bounded variation differs from
the integral by at most the total variation. -/
theorem lemma_2_2 {g : ℝ → ℝ} {U : ℝ} (hU : 0 < U) (m : ℕ) (hm : 1 ≤ m)
    (hg : BoundedVariationOn g (Set.Icc 0 U)) :
    |∑ r ∈ Finset.Icc 1 m, g (r * (U / m)) - (m / U) * ∫ u in (0 : ℝ)..U, g u|
      ≤ (eVariationOn g (Set.Icc 0 U)).toReal := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmne : (m : ℝ) ≠ 0 := hm'.ne'
  have hUne : U ≠ 0 := hU.ne'
  have hΔ : 0 < U / m := div_pos hU hm'
  have hc : 0 < (m : ℝ) / U := div_pos hm' hU
  have hcΔ : (m : ℝ) / U * (U / m) = 1 := by field_simp
  -- grid points `a k = kΔ`
  set a : ℕ → ℝ := fun k => (k : ℝ) * (U / m) with ha_def
  have ha0 : a 0 = 0 := by show ((0 : ℕ) : ℝ) * (U / m) = 0; simp
  have ham : a m = U := by show (m : ℝ) * (U / m) = U; field_simp
  have hstep : ∀ k, a (k + 1) - a k = U / m := fun k => by
    show ((k + 1 : ℕ) : ℝ) * (U / m) - (k : ℝ) * (U / m) = U / m
    push_cast; ring
  have ha_mem : ∀ k, k ≤ m → a k ∈ Set.Icc 0 U := fun k hk => by
    constructor
    · exact mul_nonneg (Nat.cast_nonneg k) hΔ.le
    · calc a k = (k : ℝ) * (U / m) := rfl
        _ ≤ (m : ℝ) * (U / m) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hΔ.le
        _ = U := ham
  -- integrability: `g` is a difference of monotone functions on `[0, U]`
  have hint : ∀ x y, x ∈ Set.Icc 0 U → y ∈ Set.Icc 0 U →
      IntervalIntegrable g MeasureTheory.volume x y := by
    obtain ⟨p, q, hp, hq, hpq⟩ := hg.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
    intro x y hx hy
    have hsub := Set.uIcc_subset_Icc hx hy
    rw [hpq]
    exact ((hp.mono hsub).intervalIntegrable).sub ((hq.mono hsub).intervalIntegrable)
  -- finiteness of the variation on each cell
  have hfin : ∀ k, k < m → eVariationOn g (Set.Icc (a k) (a (k + 1))) ≠ ⊤ := fun k hk =>
    ne_top_of_le_ne_top hg (eVariationOn.mono g
      (Set.Icc_subset_Icc (ha_mem k hk.le).1 (ha_mem (k + 1) hk).2))
  -- the cell variations add up to the total variation
  have hsum : ∀ n, ∑ k ∈ Finset.range n, eVariationOn g (Set.Icc (a k) (a (k + 1))) =
      eVariationOn g (Set.Icc 0 (a n)) := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, ha0, Set.Icc_self]
      exact (eVariationOn.subsingleton g Set.subsingleton_singleton).symm
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h0 : 0 ≤ a n := mul_nonneg (Nat.cast_nonneg n) hΔ.le
      have h1 : a n ≤ a (n + 1) := by linarith [hstep n]
      have := eVariationOn.Icc_add_Icc g (s := Set.univ) h0 h1 (Set.mem_univ _)
      simpa only [Set.univ_inter] using this
  -- one cell
  have cell : ∀ k, k < m →
      |g (a (k + 1)) - (m : ℝ) / U * ∫ x in a k..a (k + 1), g x|
        ≤ (eVariationOn g (Set.Icc (a k) (a (k + 1)))).toReal := by
    intro k hk
    set Vk := (eVariationOn g (Set.Icc (a k) (a (k + 1)))).toReal with hVk
    have hle : a k ≤ a (k + 1) := by linarith [hstep k]
    have hintk := hint _ _ (ha_mem k hk.le) (ha_mem (k + 1) hk)
    have hI : ∫ u in a k..a (k + 1), (g (a (k + 1)) - g u) =
        U / m * g (a (k + 1)) - ∫ u in a k..a (k + 1), g u := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hintk,
        intervalIntegral.integral_const, smul_eq_mul, hstep]
    have hbound : |∫ u in a k..a (k + 1), (g (a (k + 1)) - g u)| ≤ Vk * (U / m) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a k) (b := a (k + 1)) (C := Vk) (f := fun u => g (a (k + 1)) - g u)
        (fun x hx => by
          rw [Set.uIoc_of_le hle] at hx
          have hxI : x ∈ Set.Icc (a k) (a (k + 1)) := ⟨hx.1.le, hx.2⟩
          rw [Real.norm_eq_abs, ← Real.dist_eq, dist_edist]
          exact ENNReal.toReal_mono (hfin k hk)
            (eVariationOn.edist_le g (Set.right_mem_Icc.mpr hle) hxI))
      rwa [Real.norm_eq_abs, hstep, abs_of_pos hΔ] at h
    calc |g (a (k + 1)) - (m : ℝ) / U * ∫ x in a k..a (k + 1), g x|
        = |(m : ℝ) / U * (U / m * g (a (k + 1)) - ∫ x in a k..a (k + 1), g x)| := by
          rw [mul_sub, ← mul_assoc, hcΔ, one_mul]
      _ = (m : ℝ) / U * |U / m * g (a (k + 1)) - ∫ x in a k..a (k + 1), g x| := by
          rw [abs_mul, abs_of_pos hc]
      _ = (m : ℝ) / U * |∫ u in a k..a (k + 1), (g (a (k + 1)) - g u)| := by rw [hI]
      _ ≤ (m : ℝ) / U * (Vk * (U / m)) := mul_le_mul_of_nonneg_left hbound hc.le
      _ = Vk := by rw [mul_comm Vk, ← mul_assoc, hcΔ, one_mul]
  -- assemble
  have hS : ∑ r ∈ Finset.Icc 1 m, g (r * (U / m)) = ∑ k ∈ Finset.range m, g (a (k + 1)) :=
    sum_Icc_one_eq_sum_range (fun r : ℕ => g (r * (U / m))) m
  have hsplit : ∫ u in (0 : ℝ)..U, g u = ∑ k ∈ Finset.range m, ∫ x in a k..a (k + 1), g x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := g) (a := a) (n := m)
      (fun k hk => hint _ _ (ha_mem k hk.le) (ha_mem (k + 1) hk))
    rw [h, ha0, ham]
  rw [hS, hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k hk => cell k (Finset.mem_range.mp hk)).trans (le_of_eq ?_)
  rw [← ENNReal.toReal_sum (fun k hk => hfin k (Finset.mem_range.mp hk)), hsum m, ham]

/-- `cot` is strictly decreasing on `(0, π)`, via `sin(y - x) > 0`. -/
theorem cot_strictAnti {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < π) :
    Real.cos y / Real.sin y < Real.cos x / Real.sin x := by
  have sx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have sy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) hy
  have hs : 0 < Real.sin (y - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at hs
  rw [div_lt_div_iff sy sx]
  linarith

/-! ### Lemma 2.3(a) via concavity of `L` (trapezoid rule)

Instead of the paper's rising/falling bookkeeping, we use that `L` is concave
on each `(k, k+1)`. On a cell `[a, b]` without an integer, the trapezoid rule for
concave functions gives `(b-a)(L a + L b)/2 ≤ ∫_a^b L`. On a cell around an
integer, the trapezoid exceeds the integral by at most `(b-a)(1 + log(π/2))`.
Summing over the cells between the sample points gives a bound slightly
stronger than the paper's. -/

theorem L_neg (v : ℝ) : L (-v) = L v := by
  unfold L
  rw [mul_neg, Real.sin_neg, mul_neg, abs_neg]

theorem L_add_nat (k : ℕ) (u : ℝ) : L (u + k) = L u := by
  have := (L_periodic'.nat_mul k) u
  rwa [mul_one] at this

theorem L_sub_nat (k : ℕ) (u : ℝ) : L (u - k) = L u := by
  have := L_periodic'.sub_nat_mul_eq (x := u) k
  rwa [mul_one] at this

theorem L_nat_sub (k : ℕ) (v : ℝ) : L (k - v) = L v := by
  rw [show (k : ℝ) - v = -v + k by ring, L_add_nat, L_neg]

theorem hasDerivAt_L (x : ℝ) (h : Real.sin (π * x) ≠ 0) :
    HasDerivAt L (π * (Real.cos (π * x) / Real.sin (π * x))) x := by
  have hL : L = fun s => Real.log (2 * Real.sin (π * s)) := funext L_eq
  rw [hL]
  have h1 : HasDerivAt (fun s : ℝ => π * s) (π * 1) x := (hasDerivAt_id' x).const_mul π
  have h2 := ((h1.sin).const_mul 2).log (mul_ne_zero two_ne_zero h)
  convert h2 using 1
  field_simp
  ring

/-- `L` is strictly concave on `(0, 1)`. -/
theorem L_strictConcaveOn : StrictConcaveOn ℝ (Set.Ioo 0 1) L := by
  have hπ := Real.pi_pos
  have hsin : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < Real.sin (π * x) := fun x hx =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ hx.1) (by nlinarith [hx.2])
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1)
  · intro x hx
    exact (hasDerivAt_L x (hsin x hx).ne').continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro x hx y hy hxy
    rw [(hasDerivAt_L x (hsin x hx).ne').deriv, (hasDerivAt_L y (hsin y hy).ne').deriv]
    exact mul_lt_mul_of_pos_left (cot_strictAnti (mul_pos hπ hx.1)
      (mul_lt_mul_of_pos_left hxy hπ) (by nlinarith [hy.2])) hπ

/-- `L` is concave on any `[a, b] ⊂ (k, k+1)`. -/
theorem L_concaveOn_Icc (k : ℕ) {a b : ℝ} (ha : (k : ℝ) < a) (hb : b < k + 1) :
    ConcaveOn ℝ (Set.Icc a b) L := by
  refine ⟨convex_Icc a b, fun x hx y hy θ η hθ hη hθη => ?_⟩
  have hx' : x - k ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y - k ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h := L_strictConcaveOn.concaveOn.2 hx' hy' hθ hη hθη
  simp only [smul_eq_mul] at h ⊢
  rw [L_sub_nat, L_sub_nat,
    show θ * (x - k) + η * (y - k) = θ * x + η * y - k by
      linear_combination (-(k : ℝ)) * hθη,
    L_sub_nat] at h
  exact h

/-- Trapezoid rule for a concave function: `(b-a)(g a + g b)/2 ≤ ∫_a^b g`.
Proved via `g u + g (a+b-u) ≥ g a + g b`, which avoids integrating the chord. -/
theorem trapezoid_le {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg : ConcaveOn ℝ (Set.Icc a b) g)
    (hint : IntervalIntegrable g MeasureTheory.volume a b) :
    (b - a) * ((g a + g b) / 2) ≤ ∫ u in a..b, g u := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpt : ∀ u ∈ Set.Icc a b, g a + g b ≤ g u + g (a + b - u) := by
    intro u hu
    obtain ⟨s, hs⟩ : ∃ s, s = (u - a) / (b - a) := ⟨_, rfl⟩
    have hsb : s * (b - a) = u - a := by rw [hs]; exact div_mul_cancel₀ _ hba.ne'
    have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith [hu.1]) hba.le
    have hs1 : s ≤ 1 := by rw [hs, div_le_one hba]; linarith [hu.2]
    have hA := Set.left_mem_Icc.mpr hab.le
    have hB := Set.right_mem_Icc.mpr hab.le
    have h1 := hg.2 hA hB (by linarith : (0 : ℝ) ≤ 1 - s) hs0 (by ring)
    have h2 := hg.2 hA hB hs0 (by linarith : (0 : ℝ) ≤ 1 - s) (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [show (1 - s) * a + s * b = u by linear_combination hsb] at h1
    rw [show s * a + (1 - s) * b = a + b - u by linear_combination -hsb] at h2
    linarith
  have hint' : IntervalIntegrable (fun u => g (a + b - u)) MeasureTheory.volume a b := by
    have := (hint.comp_sub_left (a + b)).symm
    rwa [show a + b - b = a by ring, show a + b - a = b by ring] at this
  have hrefl : ∫ u in a..b, g (a + b - u) = ∫ u in a..b, g u := by
    rw [intervalIntegral.integral_comp_sub_left g (a + b),
      show a + b - b = a by ring, show a + b - a = b by ring]
  have hmono := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
    (hint.add hint') hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hint hint', hrefl] at hmono
  linarith

/-- A cell `[a, b] ⊂ (k, k+1)` without an integer. -/
theorem cell_concave (k : ℕ) {a b : ℝ} (ha : (k : ℝ) < a) (hab : a < b) (hb : b < k + 1) :
    (b - a) * ((L a + L b) / 2) ≤ ∫ u in a..b, L u :=
  trapezoid_le hab (L_concaveOn_Icc k ha hb) (L_intervalIntegrable a b)

theorem log_four_le_L {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2) : Real.log (4 * t) ≤ L t := by
  have hπ := Real.pi_pos
  have hπne : π ≠ 0 := hπ.ne'
  have hsin : 2 * t ≤ Real.sin (π * t) := by
    have h := Real.mul_le_sin (mul_nonneg hπ.le h0.le)
      (by nlinarith [mul_le_mul_of_nonneg_left h1 hπ.le])
    have e : 2 / π * (π * t) = 2 * t := by field_simp <;> ring
    rw [e] at h
    exact h
  unfold L
  apply Real.log_le_log (by linarith)
  rw [abs_mul, abs_two, abs_of_pos (by linarith : (0 : ℝ) < Real.sin (π * t))]
  linarith

theorem L_le_log {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2) : L t ≤ Real.log (2 * π * t) := by
  have hπ := Real.pi_pos
  have hb := mul_le_mul_of_nonneg_left h1 hπ.le
  have hs : 0 < Real.sin (π * t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ h0) (by linarith)
  have hle := Real.abs_sin_le_abs (x := π * t)
  rw [abs_of_pos hs, abs_of_pos (mul_pos hπ h0)] at hle
  unfold L
  rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.sin (π * t))]
  exact Real.log_le_log (by linarith) (by linarith)

theorem intervalIntegrable_log_four (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    IntervalIntegrable (fun v => Real.log (4 * v)) MeasureTheory.volume 0 x := by
  have hg : IntervalIntegrable (fun v : ℝ => Real.log 2 + 2 * v ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 x :=
    intervalIntegrable_const.add
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2)
  refine hg.mono_fun
    (Real.measurable_log.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun v hv => ?_
  rw [Set.uIoc_of_le hx0.le] at hv
  have hv0 := hv.1
  have hup : Real.log (4 * v) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (by linarith [hv.2])
  have hr : Real.log (v ^ (-(1 / 2 : ℝ))) ≤ v ^ (-(1 / 2 : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv0 _)
  rw [Real.log_rpow hv0] at hr
  have hlo : Real.log v ≤ Real.log (4 * v) := Real.log_le_log hv0 (by linarith)
  have h3 : 0 ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hv0.le _
  have h4 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log 2 + 2 * v ^ (-(1 / 2 : ℝ)))]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `∫_0^x log(4v) dv = x log(4x) - x`. -/
theorem integral_log_four (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    ∫ v in (0 : ℝ)..x, Real.log (4 * v) = x * Real.log (4 * x) - x := by
  have hderiv : ∀ v ∈ Set.Ioo (0 : ℝ) x,
      HasDerivAt (fun v => v * Real.log v + (Real.log 4 - 1) * v) (Real.log (4 * v)) v := by
    intro v hv
    have h := (Real.hasDerivAt_mul_log hv.1.ne').add
      ((hasDerivAt_id' v).const_mul (Real.log 4 - 1))
    convert h using 1
    rw [Real.log_mul (by norm_num) hv.1.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0.le
    ((Real.continuous_mul_log.add (continuous_const.mul continuous_id')).continuousOn)
    hderiv (intervalIntegrable_log_four x hx0 hx1)]
  rw [Real.log_mul (by norm_num) hx0.ne']
  simp only [zero_mul, mul_zero, add_zero, sub_zero]
  ring

/-- `∫_0^x L ≥ x log(4x) - x` for `0 < x ≤ 1/2`. -/
theorem integral_L_ge (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    x * Real.log (4 * x) - x ≤ ∫ v in (0 : ℝ)..x, L v := by
  rw [← integral_log_four x hx0 hx1]
  apply intervalIntegral.integral_mono_on hx0.le (intervalIntegrable_log_four x hx0 hx1)
    (L_intervalIntegrable 0 x)
  intro v hv
  rcases eq_or_lt_of_le hv.1 with h | h
  · rw [← h]; simp [L]
  · exact log_four_le_L h (hv.2.trans hx1)

/-- A cell `[a, b]` around an integer `k`: the trapezoid exceeds the integral
by at most `(b-a)(1 + log(π/2))`. -/
theorem cell_integer (k : ℕ) {a b : ℝ} (ha : a < k) (hb : (k : ℝ) < b) (hab : b - a ≤ 1 / 2) :
    (b - a) * ((L a + L b) / 2) ≤ (∫ u in a..b, L u) + (b - a) * (1 + Real.log (π / 2)) := by
  have hπ := Real.pi_pos
  obtain ⟨s, hs⟩ : ∃ s, s = (k : ℝ) - a := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = b - k := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; linarith
  have ht0 : 0 < t := by rw [ht]; linarith
  have hs1 : s ≤ 1 / 2 := by rw [hs]; linarith
  have ht1 : t ≤ 1 / 2 := by rw [ht]; linarith
  have hsum : b - a = s + t := by rw [hs, ht]; ring
  have hLa : L a = L s := by rw [show a = (k : ℝ) - s by rw [hs]; ring, L_nat_sub]
  have hLb : L b = L t := by rw [show b = t + k by rw [ht]; ring, L_add_nat]
  have hI : ∫ u in a..b, L u = (∫ v in (0 : ℝ)..s, L v) + ∫ v in (0 : ℝ)..t, L v := by
    have h1 : ∫ u in a..(k : ℝ), L u = ∫ v in (0 : ℝ)..s, L v := by
      have h := intervalIntegral.integral_comp_sub_left L (k : ℝ) (a := 0) (b := s)
      simp only [L_nat_sub] at h
      rw [sub_zero, show (k : ℝ) - s = a by rw [hs]; ring] at h
      exact h.symm
    have h2 : ∫ u in (k : ℝ)..b, L u = ∫ v in (0 : ℝ)..t, L v := by
      have h := intervalIntegral.integral_comp_add_right L (k : ℝ) (a := 0) (b := t)
      simp only [L_add_nat] at h
      rw [zero_add, show t + (k : ℝ) = b by rw [ht]; ring] at h
      exact h.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals (L_intervalIntegrable a k)
      (L_intervalIntegrable k b), h1, h2]
  -- bounds
  have hls := integral_L_ge s hs0 hs1
  have hlt := integral_L_ge t ht0 ht1
  have hus := L_le_log hs0 hs1
  have hut := L_le_log ht0 ht1
  -- logarithm bookkeeping
  have hl2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have e1 : Real.log (2 * π * s) = Real.log 2 + Real.log π + Real.log s := by
    rw [Real.log_mul (by positivity) hs0.ne', Real.log_mul (by norm_num) hπ.ne']
  have e2 : Real.log (2 * π * t) = Real.log 2 + Real.log π + Real.log t := by
    rw [Real.log_mul (by positivity) ht0.ne', Real.log_mul (by norm_num) hπ.ne']
  have e3 : Real.log (4 * s) = 2 * Real.log 2 + Real.log s := by
    rw [Real.log_mul (by norm_num) hs0.ne', hl2]
  have e4 : Real.log (4 * t) = 2 * Real.log 2 + Real.log t := by
    rw [Real.log_mul (by norm_num) ht0.ne', hl2]
  have e5 : Real.log (π / 2) = Real.log π - Real.log 2 := Real.log_div hπ.ne' (by norm_num)
  rw [e1] at hus
  rw [e2] at hut
  rw [e3] at hls
  rw [e4] at hlt
  -- AM-GM: `log s + log t ≤ 2 log(s+t) - 2 log 2`
  have hamgm : Real.log s + Real.log t ≤ 2 * Real.log (s + t) - 2 * Real.log 2 := by
    have hst : s * t ≤ (s + t) ^ 2 / 4 := by nlinarith [sq_nonneg (s - t)]
    have h := Real.log_le_log (mul_pos hs0 ht0) hst
    rw [Real.log_mul hs0.ne' ht0.ne', Real.log_div (pow_pos (add_pos hs0 ht0) 2).ne' (by norm_num),
      Real.log_pow, hl2] at h
    push_cast at h
    linarith
  -- Jensen for `x log x`
  have hJ := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hs0.le) (Set.mem_Ici.mpr ht0.le)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hJ
  rw [show (1 : ℝ) / 2 * s + 1 / 2 * t = (s + t) / 2 by ring,
    Real.log_div (add_pos hs0 ht0).ne' (by norm_num)] at hJ
  -- combine
  have hU : (s + t) * ((L s + L t) / 2) ≤
      (s + t) * ((2 * Real.log 2 + 2 * Real.log π + Real.log s + Real.log t) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hA : (s + t) * ((Real.log s + Real.log t) / 2) ≤
      (s + t) * (Real.log (s + t) - Real.log 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [hLa, hLb, hI, hsum, e5]
  nlinarith [hU, hA, hJ, hls, hlt]

/-- `Σ_{j≤m} x_j = Σ_{j<m} (x_j + x_{j+1})/2 + (x_0 + x_m)/2`. -/
theorem sum_range_eq_trap (x : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), x j =
      ∑ j ∈ Finset.range m, (x j + x (j + 1)) / 2 + (x 0 + x m) / 2 := by
  induction m with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_range_zero, zero_add, zero_add,
      add_self_div_two]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- At most `⌊(m+1)Δ⌋` of the cells `[(j+1)Δ, (j+2)Δ]`, `j < m`, contain an integer. -/
theorem card_integer_cells (Δ : ℝ) (hΔ : 0 < Δ) (m : ℕ) :
    (((Finset.range m).filter (fun j : ℕ =>
        (⌊((j : ℝ) + 1) * Δ⌋₊ : ℝ) + 1 < ((j : ℝ) + 2) * Δ)).card : ℝ) ≤ ((m : ℝ) + 1) * Δ := by
  set S := (Finset.range m).filter (fun j : ℕ =>
    (⌊((j : ℝ) + 1) * Δ⌋₊ : ℝ) + 1 < ((j : ℝ) + 2) * Δ) with hSdef
  set N := ⌊((m : ℝ) + 1) * Δ⌋₊ with hN
  have hmem : ∀ j ∈ S, j < m ∧ (⌊((j : ℝ) + 1) * Δ⌋₊ : ℝ) + 1 < ((j : ℝ) + 2) * Δ :=
    fun j hj => by
      rw [hSdef, Finset.mem_filter, Finset.mem_range] at hj
      exact hj
  have hmaps : ∀ j ∈ S, ⌊((j : ℝ) + 2) * Δ⌋₊ ∈ Finset.Icc 1 N := by
    intro j hj
    obtain ⟨hjm, hI⟩ := hmem j hj
    rw [Finset.mem_Icc]
    constructor
    · apply Nat.le_floor
      have : (0 : ℝ) ≤ ⌊((j : ℝ) + 1) * Δ⌋₊ := Nat.cast_nonneg _
      push_cast
      linarith
    · apply Nat.floor_le_floor
      have : (j : ℝ) + 2 ≤ (m : ℝ) + 1 := by
        have : j + 2 ≤ m + 1 := by omega
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right this hΔ.le
  have hlt : ∀ j ∈ S, ∀ j' ∈ S, j < j' → ⌊((j : ℝ) + 2) * Δ⌋₊ < ⌊((j' : ℝ) + 2) * Δ⌋₊ := by
    intro j hj j' hj' hjj'
    have h1 : ⌊((j : ℝ) + 2) * Δ⌋₊ ≤ ⌊((j' : ℝ) + 1) * Δ⌋₊ := by
      apply Nat.floor_le_floor
      have : (j : ℝ) + 2 ≤ (j' : ℝ) + 1 := by
        have : j + 2 ≤ j' + 1 := by omega
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right this hΔ.le
    have h2 : ⌊((j' : ℝ) + 1) * Δ⌋₊ + 1 ≤ ⌊((j' : ℝ) + 2) * Δ⌋₊ := by
      apply Nat.le_floor
      push_cast
      exact (hmem j' hj').2.le
    omega
  have hinj : Set.InjOn (fun j : ℕ => ⌊((j : ℝ) + 2) * Δ⌋₊) S := by
    intro j hj j' hj' heq
    simp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hlt j hj j' hj' h; omega
    · have := hlt j' hj' j hj h; omega
  have hcard := Finset.card_le_card_of_injOn (fun j : ℕ => ⌊((j : ℝ) + 2) * Δ⌋₊) hmaps hinj
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hfl := Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) hΔ.le)
  calc (S.card : ℝ) ≤ N := by exact_mod_cast hcard
    _ ≤ ((m : ℝ) + 1) * Δ := hfl

set_option maxHeartbeats 1000000 in
/-- Lemma 2.3(a), product form. -/
theorem lemma_2_3a (Δ : ℝ) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1 / 50) (n : ℕ) (hn : 1 ≤ n) :
    ∏ r ∈ Finset.Icc 1 n, |2 * Real.sin (π * (r * Δ))| ≤
      Real.exp (Λ (n * Δ) / Δ + (n * Δ + 2) * (Real.log (1 / (2 * Δ)) + 1)
        + (2 * (n * Δ) + 3) * Real.log 2) := by
  have hπ := Real.pi_pos
  -- a vanishing factor makes the product `0`
  by_cases hz : ∃ r ∈ Finset.Icc 1 n, Real.sin (π * (r * Δ)) = 0
  · obtain ⟨r, hr, h0⟩ := hz
    rw [Finset.prod_eq_zero hr (by rw [h0, mul_zero, abs_zero])]
    exact (Real.exp_pos _).le
  push_neg at hz
  have hpos : ∀ r ∈ Finset.Icc 1 n, 0 < |2 * Real.sin (π * (r * Δ))| := fun r hr =>
    abs_pos.mpr (mul_ne_zero two_ne_zero (hz r hr))
  have hprod : ∏ r ∈ Finset.Icc 1 n, |2 * Real.sin (π * (r * Δ))| =
      Real.exp (∑ r ∈ Finset.Icc 1 n, L (r * Δ)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun r hr => ?_
    unfold L
    rw [Real.exp_log (hpos r hr)]
  rw [hprod, Real.exp_le_exp]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- sample points `aj j = (j+1)Δ`, values `x j = L (aj j)`
  obtain ⟨aj, haj⟩ : ∃ aj : ℕ → ℝ, aj = fun j : ℕ => ((j : ℝ) + 1) * Δ := ⟨_, rfl⟩
  have haj_step : ∀ j, aj (j + 1) - aj j = Δ := fun j => by rw [haj]; push_cast; ring
  have haj0 : aj 0 = Δ := by rw [haj]; simp
  have hajm : aj m = ((m + 1 : ℕ) : ℝ) * Δ := by rw [haj]; simp
  -- no sample point is an integer
  have hnotint : ∀ j, j ≤ m → ∀ k : ℕ, aj j ≠ k := by
    intro j hj k hk
    apply hz (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show ((j + 1 : ℕ) : ℝ) * Δ = k by rw [← hk, haj]; simp, mul_comm]
    exact Real.sin_nat_mul_pi k
  have hS0 : ∑ r ∈ Finset.Icc 1 (m + 1), L (r * Δ) =
      ∑ j ∈ Finset.range (m + 1), L (((j + 1 : ℕ) : ℝ) * Δ) :=
    sum_Icc_one_eq_sum_range (fun r : ℕ => L (r * Δ)) (m + 1)
  have hS : ∑ r ∈ Finset.Icc 1 (m + 1), L (r * Δ) = ∑ j ∈ Finset.range (m + 1), L (aj j) := by
    rw [hS0]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [haj]
  rw [hS, sum_range_eq_trap (fun j => L (aj j)) m]
  -- the cells
  set c := 1 + Real.log (π / 2) with hc
  have hcell : ∀ j ∈ Finset.range m, Δ * ((L (aj j) + L (aj (j + 1))) / 2) ≤
      (∫ u in aj j..aj (j + 1), L u) +
        (if (⌊((j : ℝ) + 1) * Δ⌋₊ : ℝ) + 1 < ((j : ℝ) + 2) * Δ then Δ * c else 0) := by
    intro j hj
    have hjm := Finset.mem_range.mp hj
    set k := ⌊((j : ℝ) + 1) * Δ⌋₊ with hk
    have ha_eq : aj j = ((j : ℝ) + 1) * Δ := by rw [haj]
    have hb_eq : aj (j + 1) = ((j : ℝ) + 2) * Δ := by rw [haj]; push_cast; ring
    have hka : (k : ℝ) < aj j := by
      rcases eq_or_lt_of_le (show (k : ℝ) ≤ aj j by
          rw [ha_eq]; exact Nat.floor_le (mul_nonneg (by positivity) hΔ.le))
        with h | h
      · exact absurd h.symm (hnotint j hjm.le k)
      · exact h
    have hak : aj j < k + 1 := by rw [ha_eq]; exact Nat.lt_floor_add_one _
    have hstep := haj_step j
    have hΔle : aj (j + 1) - aj j ≤ 1 / 2 := by linarith
    split_ifs with hI
    · -- the cell contains the integer `k + 1`
      have hkb : ((k + 1 : ℕ) : ℝ) < aj (j + 1) := by rw [hb_eq]; push_cast; exact hI
      have hak' : aj j < ((k + 1 : ℕ) : ℝ) := by push_cast; exact hak
      have h := cell_integer (k + 1) hak' hkb hΔle
      rw [hstep] at h
      exact h
    · -- no integer in the cell
      have hb_le : aj (j + 1) ≤ k + 1 := by rw [hb_eq]; push_neg at hI; exact hI
      have hb_lt : aj (j + 1) < k + 1 := by
        rcases eq_or_lt_of_le hb_le with h | h
        · exact absurd (by push_cast; exact h) (hnotint (j + 1) hjm (k + 1))
        · exact h
      have h := cell_concave k hka (by linarith) hb_lt
      rw [hstep] at h
      linarith
  -- sum over the cells
  have hcells := Finset.sum_le_sum hcell
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ => L_intervalIntegrable (aj j) (aj (j + 1))),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hcells
  have hcount := card_integer_cells Δ hΔ m
  -- the integral from `Δ` to `(m+1)Δ`
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (L_intervalIntegrable 0 (aj 0)) (L_intervalIntegrable (aj 0) (aj m))
  have hfirst := integral_L_ge Δ hΔ (by linarith)
  rw [haj0] at hsplit hcells
  have hΛ : Λ (((m + 1 : ℕ) : ℝ) * Δ) = ∫ t in (0 : ℝ)..aj m, L t := by rw [hajm]; rfl
  -- endpoint values
  have he0 := L_le_log_two (aj 0)
  have hem := L_le_log_two (aj m)
  -- logarithms
  have hl2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog4 : Real.log (4 * Δ) = 2 * Real.log 2 + Real.log Δ := by
    rw [Real.log_mul (by norm_num) hΔ.ne', hl2]
  have hℓ : Real.log (1 / (2 * Δ)) = -Real.log 2 - Real.log Δ := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hΔ.ne']; ring
  have hcdef : c = 1 + Real.log π - Real.log 2 := by
    rw [hc, Real.log_div hπ.ne' (by norm_num)]; ring
  have hπΔ : Real.log π + Real.log Δ ≤ 0 := by
    rw [← Real.log_mul hπ.ne' hΔ.ne']
    exact Real.log_nonpos (mul_pos hπ hΔ).le (by nlinarith [Real.pi_lt_d2])
  have h2Δ : Real.log 2 + Real.log Δ ≤ 0 := by
    rw [← Real.log_mul (by norm_num) hΔ.ne']
    exact Real.log_nonpos (by linarith) (by linarith)
  have hc0 : 0 ≤ Real.log π - Real.log 2 := by
    rw [← Real.log_div hπ.ne' (by norm_num)]
    exact Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith [Real.pi_gt_three])
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  -- the final comparison, multiplied by `Δ`
  set y := ((m + 1 : ℕ) : ℝ) * Δ with hy
  have hy0 : 0 ≤ y := by rw [hy]; exact mul_nonneg (by positivity) hΔ.le
  set Ncard := (((Finset.range m).filter (fun j : ℕ =>
    (⌊((j : ℝ) + 1) * Δ⌋₊ : ℝ) + 1 < ((j : ℝ) + 2) * Δ)).card : ℝ) with hNcard
  have hN : Ncard ≤ y := by rw [hy]; push_cast; exact hcount
  have hN0 : 0 ≤ Ncard := by rw [hNcard]; positivity
  have hcN : Ncard * c ≤ y * (-Real.log 2 - Real.log Δ + 1) := by
    calc Ncard * c ≤ y * c := mul_le_mul_of_nonneg_right hN (by rw [hcdef]; linarith)
      _ ≤ y * (-Real.log 2 - Real.log Δ + 1) :=
          mul_le_mul_of_nonneg_left (by rw [hcdef]; linarith) hy0
  have hinner : -Real.log (4 * Δ) + 1 + Ncard * c + Real.log 2 ≤
      (y + 2) * (Real.log (1 / (2 * Δ)) + 1) + (2 * y + 3) * Real.log 2 := by
    rw [hlog4, hℓ]
    nlinarith [hcN, mul_nonneg hy0 hlog2]
  have hΔdiv : Δ * (Λ y / Δ) = Λ y := mul_div_cancel₀ _ hΔ.ne'
  set T := ∑ j ∈ Finset.range m, (L (aj j) + L (aj (j + 1))) / 2 with hT
  have hmain : Δ * (T + (L (aj 0) + L (aj m)) / 2) ≤
      Δ * (Λ y / Δ + (y + 2) * (Real.log (1 / (2 * Δ)) + 1) + (2 * y + 3) * Real.log 2) := by
    rw [mul_add, mul_add, mul_add, hΔdiv]
    have hrhs := mul_le_mul_of_nonneg_left hinner hΔ.le
    have hp0 := mul_le_mul_of_nonneg_left he0 hΔ.le
    have hpm := mul_le_mul_of_nonneg_left hem hΔ.le
    -- explicit chain (no `linarith`): every step is checked by unification
    set I0 := ∫ x in (0 : ℝ)..Δ, L x with hI0
    set I1 := ∫ x in Δ..aj m, L x with hI1
    set IA := ∫ x in (0 : ℝ)..aj m, L x with hIA
    have hI1eq : I1 = Λ y - I0 := by
      rw [hΛ]; exact eq_sub_of_add_eq' hsplit
    have hI1le : I1 ≤ Λ y - (Δ * Real.log (4 * Δ) - Δ) := by
      rw [hI1eq]; exact sub_le_sub_left hfirst _
    have hends : Δ * ((L (aj 0) + L (aj m)) / 2) ≤ Δ * Real.log 2 := by
      have h := div_le_div_of_nonneg_right (add_le_add hp0 hpm) (show (0 : ℝ) ≤ 2 by norm_num)
      calc Δ * ((L (aj 0) + L (aj m)) / 2) = (Δ * L (aj 0) + Δ * L (aj m)) / 2 := by ring
        _ ≤ (Δ * Real.log 2 + Δ * Real.log 2) / 2 := h
        _ = Δ * Real.log 2 := by ring
    have key : Δ * T + Δ * ((L (aj 0) + L (aj m)) / 2) ≤
        Λ y + Δ * ((y + 2) * (Real.log (1 / (2 * Δ)) + 1) + (2 * y + 3) * Real.log 2) :=
      calc Δ * T + Δ * ((L (aj 0) + L (aj m)) / 2)
          ≤ (I1 + Ncard * (Δ * c)) + Δ * Real.log 2 := add_le_add hcells hends
        _ ≤ (Λ y - (Δ * Real.log (4 * Δ) - Δ) + Ncard * (Δ * c)) + Δ * Real.log 2 :=
            add_le_add_right (add_le_add_right hI1le _) _
        _ = Λ y + Δ * (-Real.log (4 * Δ) + 1 + Ncard * c + Real.log 2) := by ring
        _ ≤ Λ y + Δ * ((y + 2) * (Real.log (1 / (2 * Δ)) + 1) + (2 * y + 3) * Real.log 2) :=
            add_le_add_left hrhs _
    exact key.trans (le_of_eq (by ring))
  exact le_of_mul_le_mul_left hmain hΔ

/-! ### Lemma 2.3(b) -/

/-- `L ≤ 0` within `1/25` of an integer. -/
theorem L_nonpos_near {t : ℝ} (h : dnear t ≤ 1 / 25) : L t ≤ 0 := by
  have hπ := Real.pi_pos
  have hπ6 := Real.pi_lt_d6
  have hb := (two_sin_bounds t).2
  unfold L
  apply Real.log_nonpos (abs_nonneg _)
  have : 2 * π * dnear t ≤ 2 * π * (1 / 25) := mul_le_mul_of_nonneg_left h (by positivity)
  linarith

theorem L_nat_add (k : ℕ) (u : ℝ) : L (k + u) = L u := by rw [add_comm, L_add_nat]

/-- `G(x) = x - x log 4x` is increasing on `[0, 1/4]`. -/
theorem xlog4x_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 4) :
    y * Real.log (4 * y) - x * Real.log (4 * x) ≤ y - x := by
  have hy4 : Real.log (4 * y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left hy4 (show 0 ≤ y - x by linarith)
  rcases hx.lt_or_eq with hx0 | hx0
  · have hy0 : 0 < y := by linarith
    have hdiv : Real.log (4 * y) - Real.log (4 * x) = Real.log (y / x) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp <;> ring
    have hl := Real.log_le_sub_one_of_pos (show 0 < y / x by positivity)
    have h1 : x * (Real.log (4 * y) - Real.log (4 * x)) ≤ x * (y / x - 1) := by
      rw [hdiv]; exact mul_le_mul_of_nonneg_left hl hx0.le
    have h2 : x * (y / x - 1) = y - x := by field_simp
    nlinarith [h1, h2, h3]
  · rw [← hx0]
    simp only [mul_zero, Real.log_zero, zero_mul, sub_zero]
    nlinarith [mul_le_mul_of_nonneg_left hy4 (show 0 ≤ y by linarith)]

/-- `G(u) + G(w) ≤ 2 G(3Δ/2) = 3Δ(log(1/(6Δ)) + 1)` for `u, w ≥ 0`, `u + w ≤ 3Δ`. -/
theorem block_G_bound {Δ u w : ℝ} (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1 / 50) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (huw : u + w ≤ 3 * Δ) :
    (u - u * Real.log (4 * u)) + (w - w * Real.log (4 * w)) ≤
      3 * Δ * (Real.log (1 / (6 * Δ)) + 1) := by
  have hmono : ∀ x : ℝ, 0 ≤ x → x * Real.log (2 * x) ≤ x * Real.log (4 * x) := by
    intro x hx
    rcases hx.lt_or_eq with h | h
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) h.le
    · rw [← h]; simp
  -- (a) `u log 4u + w log 4w ≥ (u + w) log (2(u + w))`
  have ha : (u + w) * Real.log (2 * (u + w)) ≤ u * Real.log (4 * u) + w * Real.log (4 * w) := by
    rcases hu.lt_or_eq with hu0 | hu0
    · rcases hw.lt_or_eq with hw0 | hw0
      · have hs : 0 < u + w := by linarith
        have key : ∀ x : ℝ, 0 < x →
            x - (u + w) / 2 ≤ x * (Real.log (4 * x) - Real.log (2 * (u + w))) := by
          intro x hx
          have e1 : Real.log (4 * x) - Real.log (2 * (u + w)) = Real.log (2 * x / (u + w)) := by
            rw [← Real.log_div (by positivity) (by positivity)]
            congr 1
            field_simp <;> ring
          have l1 := Real.one_sub_inv_le_log_of_pos (show 0 < 2 * x / (u + w) by positivity)
          rw [inv_div] at l1
          have e2 : x * (1 - (u + w) / (2 * x)) = x - (u + w) / 2 := by field_simp <;> ring
          rw [e1]
          have := mul_le_mul_of_nonneg_left l1 hx.le
          linarith
        have k1 := key u hu0
        have k2 := key w hw0
        nlinarith [k1, k2]
      · rw [← hw0]
        simp only [add_zero, zero_mul, mul_zero, Real.log_zero]
        exact hmono u hu0.le
    · rw [← hu0]
      simp only [zero_add, zero_mul, mul_zero, Real.log_zero]
      exact hmono w hw
  -- (b) monotonicity up to `3Δ/2`
  have hs0 : 0 ≤ (u + w) / 2 := by linarith
  have hb := xlog4x_sub_le hs0 (show (u + w) / 2 ≤ 3 * Δ / 2 by linarith)
    (show 3 * Δ / 2 ≤ 1 / 4 by linarith)
  have e3 : (u + w) * Real.log (2 * (u + w)) = 2 * ((u + w) / 2 * Real.log (4 * ((u + w) / 2))) := by
    rw [show 4 * ((u + w) / 2) = 2 * (u + w) by ring]; ring
  have e4 : Real.log (1 / (6 * Δ)) = -Real.log (4 * (3 * Δ / 2)) := by
    rw [one_div, Real.log_inv, show 4 * (3 * Δ / 2) = 6 * Δ by ring]
  rw [e4]
  nlinarith [ha, hb, e3]

/-- A block near the integer `k`: if `[α, β]` has length `≤ 3Δ` and lies within `2Δ` of `k`,
then `-∫_α^β L ≤ 3Δ(log(1/(6Δ)) + 1)`. -/
theorem block_bound (k : ℕ) {Δ α β : ℝ} (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1 / 50) (hαβ : α ≤ β)
    (hα : (k : ℝ) - 2 * Δ ≤ α) (hβ : β ≤ k + 2 * Δ) (hlen : β - α ≤ 3 * Δ) :
    -∫ t in α..β, L t ≤ 3 * Δ * (Real.log (1 / (6 * Δ)) + 1) := by
  -- extend `[α, β]` to `[α', β'] ∋ k`
  obtain ⟨α', hα'⟩ : ∃ a : ℝ, a = min α k := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ b : ℝ, b = max β k := ⟨_, rfl⟩
  have hα'α : α' ≤ α := by rw [hα']; exact min_le_left _ _
  have hββ' : β ≤ β' := by rw [hβ']; exact le_max_left _ _
  have hα'k : α' ≤ k := by rw [hα']; exact min_le_right _ _
  have hkβ' : (k : ℝ) ≤ β' := by rw [hβ']; exact le_max_right _ _
  have hα'lo : (k : ℝ) - 2 * Δ ≤ α' := by rw [hα']; exact le_min hα (by linarith)
  have hβ'hi : β' ≤ k + 2 * Δ := by rw [hβ']; exact max_le hβ (by linarith)
  have hlen' : β' - α' ≤ 3 * Δ := by
    rw [hα', hβ']
    rcases le_total α k with h1 | h1 <;> rcases le_total β k with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2]; linarith
    · rw [min_eq_left h1, max_eq_left h2]; linarith
    · rw [min_eq_right h1, max_eq_right h2]; linarith
    · rw [min_eq_right h1, max_eq_left h2]; linarith
  -- `L ≤ 0` on `[α', β']`
  have hnp : ∀ t ∈ Set.Icc α' β', L t ≤ 0 := by
    intro t ht
    apply L_nonpos_near
    have h1 : dnear t ≤ |t - (((k : ℤ) : ℝ))| := round_le t k
    push_cast at h1
    have : |t - k| ≤ 2 * Δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith
  have hext : ∫ t in α'..β', L t ≤ ∫ t in α..β, L t := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals (L_intervalIntegrable α' α)
      (L_intervalIntegrable α β)
    have s2 := intervalIntegral.integral_add_adjacent_intervals (L_intervalIntegrable α' β)
      (L_intervalIntegrable β β')
    have n1 : ∫ t in α'..α, L t ≤ 0 := by
      have := intervalIntegral.integral_mono_on hα'α (L_intervalIntegrable α' α) (by simp)
        (fun t ht => hnp t ⟨ht.1, by linarith [ht.2]⟩)
      simpa using this
    have n2 : ∫ t in β..β', L t ≤ 0 := by
      have := intervalIntegral.integral_mono_on hββ' (L_intervalIntegrable β β') (by simp)
        (fun t ht => hnp t ⟨by linarith [ht.1], ht.2⟩)
      simpa using this
    linarith
  -- reflect both halves to `[0, ·]`
  have hsplit : ∫ t in α'..β', L t =
      (∫ s in (0 : ℝ)..((k : ℝ) - α'), L s) + ∫ s in (0 : ℝ)..(β' - k), L s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (L_intervalIntegrable α' k)
      (L_intervalIntegrable k β')]
    congr 1
    · have := intervalIntegral.integral_comp_sub_left L (a := 0) (b := (k : ℝ) - α') (k : ℝ)
      simp only [sub_sub_cancel, sub_zero, L_nat_sub] at this
      exact this.symm
    · have := intervalIntegral.integral_comp_add_left L (a := 0) (b := β' - k) (k : ℝ)
      simp only [add_zero, L_nat_add] at this
      rw [show (k : ℝ) + (β' - k) = β' by ring] at this
      exact this.symm
  have hlow : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → x * Real.log (4 * x) - x ≤ ∫ s in (0 : ℝ)..x, L s := by
    intro x hx0 hx1
    rcases hx0.lt_or_eq with h | h
    · exact integral_L_ge x h hx1
    · rw [← h]; simp
  have hu := hlow ((k : ℝ) - α') (by linarith) (by linarith)
  have hw := hlow (β' - k) (by linarith) (by linarith)
  have hG := block_G_bound hΔ hΔ' (show 0 ≤ (k : ℝ) - α' by linarith) (show 0 ≤ β' - k by linarith)
    (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- Lemma 2.3(b), product form: `R` must contain every `r` with `‖rΔ‖ ≥ Δ`.

The extra factors in `R` are `< 1` and are dropped. For the good points, the trapezoid
sum is compared cell by cell with `∫ L`: a cell whose endpoints are both good contains no
integer (`cell_concave`); every other cell lies in the block `{P-1, P, P+1}`,
`P = ⌊k/Δ⌋`, of some integer `k`, where `L ≤ 0`, and the blocks' integrals are bounded
by `block_bound`. -/
theorem lemma_2_3b (Δ : ℝ) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1 / 50) (n : ℕ) (hn : 1 ≤ n)
    (R : Finset ℕ) (hR : R ⊆ Finset.Icc 1 n)
    (hR' : ∀ r ∈ Finset.Icc 1 n, Δ ≤ dnear (r * Δ) → r ∈ R) :
    ∏ r ∈ R, |2 * Real.sin (π * (r * Δ))| ≤
      Real.exp (Λ (n * Δ) / Δ + 3 * (n * Δ + 2) * (Real.log (1 / (6 * Δ)) + 1)
        + (2 * (n * Δ) + 3) * Real.log 2) := by
  classical
  have hπ := Real.pi_pos
  have hπ6 := Real.pi_lt_d6
  -- the good points
  obtain ⟨R0, hR0⟩ : ∃ R0 : Finset ℕ,
      R0 = (Finset.Icc 1 n).filter (fun r : ℕ => Δ ≤ dnear (r * Δ)) := ⟨_, rfl⟩
  have hR0R : R0 ⊆ R := by
    intro r hr; rw [hR0, Finset.mem_filter] at hr; exact hR' r hr.1 hr.2
  have hdrop : ∏ r ∈ R, |2 * Real.sin (π * (r * Δ))| ≤ ∏ r ∈ R0, |2 * Real.sin (π * (r * Δ))| := by
    rw [← Finset.prod_sdiff hR0R]
    have hle1 : ∏ r ∈ R \ R0, |2 * Real.sin (π * (r * Δ))| ≤ 1 := by
      apply Finset.prod_le_one (fun r _ => abs_nonneg _)
      intro r hr
      have hr' := Finset.mem_sdiff.mp hr
      have hnot : dnear (r * Δ) < Δ := by
        by_contra h
        exact hr'.2 (by rw [hR0, Finset.mem_filter]; exact ⟨hR hr'.1, not_lt.mp h⟩)
      have hb := (two_sin_bounds ((r : ℝ) * Δ)).2
      have h1 : 2 * π * dnear ((r : ℝ) * Δ) ≤ 2 * π * Δ :=
        mul_le_mul_of_nonneg_left hnot.le (by positivity)
      have h2 : 2 * π * Δ ≤ 2 * π * (1 / 50) := mul_le_mul_of_nonneg_left hΔ' (by positivity)
      linarith
    have hP0 : 0 ≤ ∏ r ∈ R0, |2 * Real.sin (π * (r * Δ))| :=
      Finset.prod_nonneg fun r _ => abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hle1 hP0]
  have hpos : ∀ r ∈ R0, 0 < |2 * Real.sin (π * (r * Δ))| := by
    intro r hr
    rw [hR0, Finset.mem_filter] at hr
    have := (two_sin_bounds ((r : ℝ) * Δ)).1
    linarith [hr.2]
  have hprod : ∏ r ∈ R0, |2 * Real.sin (π * (r * Δ))| = Real.exp (∑ r ∈ R0, L (r * Δ)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun r hr => ?_
    unfold L; rw [Real.exp_log (hpos r hr)]
  refine hdrop.trans ?_
  rw [hprod, Real.exp_le_exp]
  -- the sum as a trapezoid sum of `f r = 1_{good} L(rΔ)`
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun r : ℕ => (r : ℝ) * Δ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun r : ℕ => if Δ ≤ dnear (a r) then L (a r) else 0 := ⟨_, rfl⟩
  have hf0 : f 0 = 0 := by
    rw [hf, ha]; simp only [Nat.cast_zero, zero_mul]
    rw [if_neg]; unfold dnear; simp [hΔ]
  have hsumf : ∑ r ∈ R0, L (r * Δ) = ∑ r ∈ Finset.range (n + 1), f r := by
    rw [hR0, Finset.sum_filter, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (show 0 < n + 1 by omega), hf0, zero_add,
      show (0 + 1 : ℕ) = 1 from rfl,
      show Finset.Ico 1 (n + 1) = Finset.Icc 1 n by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hf, ha]
  rw [hsumf, sum_range_eq_trap f n, hf0, zero_add]
  have hfn : f n / 2 ≤ Real.log 2 / 2 := by
    have : f n ≤ Real.log 2 := by
      rw [hf]; try simp only []
      split_ifs
      · exact L_le_log_two _
      · exact Real.log_nonneg one_le_two
    linarith
  -- blocks
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ, P = fun k : ℕ => ⌊(k : ℝ) / Δ⌋₊ := ⟨_, rfl⟩
  have hPle : ∀ k : ℕ, (P k : ℝ) * Δ ≤ k := by
    intro k
    have := Nat.floor_le (show 0 ≤ (k : ℝ) / Δ by positivity)
    rw [hP]; try simp only []
    rw [← le_div_iff₀ hΔ]; exact this
  have hPlt : ∀ k : ℕ, (k : ℝ) < ((P k : ℝ) + 1) * Δ := by
    intro k
    have := Nat.lt_floor_add_one ((k : ℝ) / Δ)
    rw [hP]; try simp only []
    rw [← div_lt_iff₀ hΔ]; exact this
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊(n : ℝ) * Δ⌋₊ + 2 := ⟨_, rfl⟩
  obtain ⟨blk, hblk⟩ : ∃ blk : ℕ → Finset ℕ,
      blk = fun k => Finset.Ico (P k - 1) (P k + 2) ∩ Finset.range n := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ, B = (Finset.range M).biUnion blk := ⟨_, rfl⟩
  -- a cell in a block has both endpoints within `2Δ` of `k`
  have hblk_near : ∀ k : ℕ, ∀ r ∈ blk k, ∀ t, a r ≤ t → t ≤ a (r + 1) →
      |t - k| ≤ 2 * Δ := by
    intro k r hr t ht1 ht2
    rw [hblk] at hr
    try simp only [] at hr
    rw [Finset.mem_inter, Finset.mem_Ico] at hr
    have hr1 : P k ≤ r + 1 := by omega
    have hr2 : r ≤ P k + 1 := by omega
    have c1 : (P k : ℝ) ≤ r + 1 := by exact_mod_cast hr1
    have c2 : (r : ℝ) ≤ P k + 1 := by exact_mod_cast hr2
    have e1 : a r = (r : ℝ) * Δ := by rw [ha]
    have e2 : a (r + 1) = ((r : ℝ) + 1) * Δ := by rw [ha]; push_cast; ring
    have hl := hPle k
    have hu := hPlt k
    have m1 := mul_le_mul_of_nonneg_right c1 hΔ.le
    have m2 := mul_le_mul_of_nonneg_right c2 hΔ.le
    rw [abs_le]; constructor <;> linarith [hl, hu, m1, m2, e1, e2, ht1, ht2]
  -- every bad cell lies in a block
  have hbad : ∀ j : ℕ, j ≤ n → dnear (a j) < Δ → ∀ r, (r = j ∨ r + 1 = j) → r < n → r ∈ B := by
    intro j hj hdj r hrj hrn
    obtain ⟨K, hK⟩ : ∃ K : ℤ, K = round (a j) := ⟨_, rfl⟩
    have hdK : |a j - K| < Δ := by rw [hK]; exact hdj
    have haj : a j = (j : ℝ) * Δ := by rw [ha]
    have haj0 : 0 ≤ a j := by rw [haj]; positivity
    have hK0 : 0 ≤ K := by
      have h1 := (abs_lt.mp hdK).2
      have : (-1 : ℝ) < K := by linarith
      have : (-1 : ℤ) < K := by exact_mod_cast this
      omega
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = K := ⟨K.toNat, Int.toNat_of_nonneg hK0⟩
    have hkK : (k : ℝ) = (K : ℝ) := by rw [← hk]; norm_cast
    rw [← hkK] at hdK
    have hdk := abs_lt.mp hdK
    have hkM : k < M := by
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
      have h1 : (k : ℝ) < n * Δ + 1 := by
        have := mul_le_mul_of_nonneg_right hjn hΔ.le
        rw [haj] at hdk
        linarith [hdk.1, hdk.2]
      have h2 := Nat.lt_floor_add_one ((n : ℝ) * Δ)
      have : (k : ℝ) < (⌊(n : ℝ) * Δ⌋₊ : ℝ) + 2 := by linarith
      rw [hM]; exact_mod_cast this
    have hl := hPle k
    have hu := hPlt k
    rw [haj] at hdk
    have hj1 : ((P k : ℝ) - 1) * Δ < (j : ℝ) * Δ := by linarith [hdk.1, hdk.2, hl, hu]
    have hj2 : (j : ℝ) * Δ < ((P k : ℝ) + 2) * Δ := by linarith [hdk.1, hdk.2, hl, hu]
    have hj1' : (P k : ℝ) - 1 < j := lt_of_mul_lt_mul_right hj1 hΔ.le
    have hj2' : (j : ℝ) < (P k : ℝ) + 2 := lt_of_mul_lt_mul_right hj2 hΔ.le
    have hjP1 : P k < j + 1 := by
      have : (P k : ℝ) < j + 1 := by linarith
      exact_mod_cast this
    have hjP2 : j < P k + 2 := by exact_mod_cast hj2'
    rw [hB, Finset.mem_biUnion]
    refine ⟨k, Finset.mem_range.mpr hkM, ?_⟩
    rw [hblk]; try simp only []
    rw [Finset.mem_inter, Finset.mem_Ico, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, hrn⟩
  -- per-cell bound
  have hcell : ∀ r ∈ Finset.range n, Δ * ((f r + f (r + 1)) / 2) ≤
      (∫ t in a r..a (r + 1), L t) + (if r ∈ B then -∫ t in a r..a (r + 1), L t else 0) := by
    intro r hr
    have hrn := Finset.mem_range.mp hr
    have e1 : a r = (r : ℝ) * Δ := by rw [ha]
    have e2 : a (r + 1) = (r : ℝ) * Δ + Δ := by rw [ha]; push_cast; ring
    split_ifs with hrB
    · -- inside a block: both values are `≤ 0`
      rw [hB, Finset.mem_biUnion] at hrB
      obtain ⟨k, _, hrk⟩ := hrB
      have hnp : ∀ s, s = r ∨ s = r + 1 → f s ≤ 0 := by
        intro s hs
        rw [hf]; try simp only []
        split_ifs
        · apply L_nonpos_near
          have h1 : dnear (a s) ≤ |a s - (((k : ℤ) : ℝ))| := round_le _ _
          push_cast at h1
          have h2 : |a s - k| ≤ 2 * Δ := by
            rcases hs with rfl | rfl
            · exact hblk_near k s hrk (a s) le_rfl (by rw [e1, e2]; linarith)
            · exact hblk_near k r hrk (a (r + 1)) (by rw [e1, e2]; linarith) le_rfl
          linarith
        · exact le_rfl
      have := hnp r (Or.inl rfl)
      have := hnp (r + 1) (Or.inr rfl)
      nlinarith
    · -- both endpoints good: the cell contains no integer
      have hgood : ∀ j, (j = r ∨ j = r + 1) → Δ ≤ dnear (a j) := by
        intro j hj
        by_contra hcon
        exact hrB (hbad j (by rcases hj with rfl | rfl <;> omega) (not_le.mp hcon) r
          (by rcases hj with rfl | rfl <;> simp) hrn)
      have g1 := hgood r (Or.inl rfl)
      have g2 := hgood (r + 1) (Or.inr rfl)
      have hfr : f r = L (a r) := by rw [hf]; try simp only []; rw [if_pos g1]
      have hfr1 : f (r + 1) = L (a (r + 1)) := by rw [hf]; try simp only []; rw [if_pos g2]
      obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = ⌊a r⌋₊ := ⟨_, rfl⟩
      have har0 : 0 ≤ a r := by rw [e1]; positivity
      have hk'le : (k' : ℝ) ≤ a r := by rw [hk']; exact Nat.floor_le har0
      have hk'lt : a r < k' + 1 := by rw [hk']; exact Nat.lt_floor_add_one _
      have hlo : (k' : ℝ) < a r := by
        rcases hk'le.lt_or_eq with h | h
        · exact h
        · exfalso
          have : dnear (a r) ≤ |a r - (((k' : ℤ) : ℝ))| := round_le _ _
          push_cast at this
          rw [h, sub_self, abs_zero] at this
          linarith
      have hhi : a (r + 1) < k' + 1 := by
        by_contra hcon
        push_neg at hcon
        have : dnear (a (r + 1)) ≤ |a (r + 1) - ((((k' + 1 : ℕ) : ℤ)) : ℝ)| := round_le _ _
        push_cast at this
        rw [abs_of_nonneg (show (0 : ℝ) ≤ a (r + 1) - ((k' : ℝ) + 1) by linarith)] at this
        linarith [e1, e2]
      have hcc := cell_concave k' hlo (by rw [e1, e2]; linarith) hhi
      rw [show a (r + 1) - a r = Δ by rw [e1, e2]; ring] at hcc
      rw [hfr, hfr1, add_zero]
      exact hcc
  -- sum the cells
  have hBsub : B ⊆ Finset.range n := by
    intro r hr
    rw [hB, Finset.mem_biUnion] at hr
    obtain ⟨k, _, hrk⟩ := hr
    rw [hblk] at hrk; try simp only [] at hrk
    exact (Finset.mem_inter.mp hrk).2
  have hcells : Δ * ∑ r ∈ Finset.range n, (f r + f (r + 1)) / 2 ≤
      Λ (n * Δ) + ∑ r ∈ B, -∫ t in a r..a (r + 1), L t := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBsub,
      intervalIntegral.sum_integral_adjacent_intervals (fun k _ => L_intervalIntegrable _ _)]
    have h0 : a 0 = 0 := by rw [ha]; simp
    have hn' : a n = (n : ℝ) * Δ := by rw [ha]
    rw [h0, hn']
    unfold Λ
    exact le_rfl
  -- the blocks' contributions
  have hlog6 : 0 ≤ Real.log (1 / (6 * Δ)) + 1 := by
    have : 1 ≤ 1 / (6 * Δ) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith [Real.log_nonneg this]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range M)) blk := by
    have hsep : ∀ k k' : ℕ, k < k' → P k + 3 ≤ P k' := by
      intro k k' hkk'
      have h1 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk'
      have h2 : (k : ℝ) / Δ + 50 ≤ (k' : ℝ) / Δ := by
        rw [div_add' _ _ _ hΔ.ne', div_le_div_iff_of_pos_right hΔ]
        nlinarith
      have h3 : ⌊(k : ℝ) / Δ + 50⌋₊ ≤ ⌊(k' : ℝ) / Δ⌋₊ := Nat.floor_le_floor h2
      have h4 : ⌊(k : ℝ) / Δ + ((50 : ℕ) : ℝ)⌋₊ = ⌊(k : ℝ) / Δ⌋₊ + 50 :=
        Nat.floor_add_nat (by positivity) 50
      push_cast at h4
      rw [h4] at h3
      rw [hP]; try simp only []
      omega
    intro k _ k' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r h1 h2
    rw [hblk] at h1 h2; try simp only [] at h1 h2
    rw [Finset.mem_inter, Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hne with h | h
    · have := hsep k k' h; omega
    · have := hsep k' k h; omega
  have hblocks : ∑ r ∈ B, -∫ t in a r..a (r + 1), L t ≤
      (n * Δ + 2) * (3 * Δ * (Real.log (1 / (6 * Δ)) + 1)) := by
    rw [hB, Finset.sum_biUnion hdisj]
    have hper : ∀ k ∈ Finset.range M, ∑ r ∈ blk k, -∫ t in a r..a (r + 1), L t ≤
        3 * Δ * (Real.log (1 / (6 * Δ)) + 1) := by
      intro k _
      have hblk' : blk k = Finset.Ico (P k - 1) (min (P k + 2) n) := by
        rw [hblk]; try simp only []
        rw [Finset.range_eq_Ico, Finset.Ico_inter_Ico, max_eq_left (Nat.zero_le _)]
      rw [hblk']
      by_cases hle : P k - 1 ≤ min (P k + 2) n
      · rw [Finset.sum_neg_distrib, intervalIntegral.sum_integral_adjacent_intervals_Ico hle
          (fun j _ => L_intervalIntegrable _ _)]
        have hlo : (P k : ℝ) ≤ ((P k - 1 : ℕ) : ℝ) + 1 := by
          have : P k ≤ (P k - 1) + 1 := by omega
          exact_mod_cast this
        have hhi : ((min (P k + 2) n : ℕ) : ℝ) ≤ (P k : ℝ) + 2 := by
          have : min (P k + 2) n ≤ P k + 2 := min_le_left _ _
          exact_mod_cast this
        have hlen : ((min (P k + 2) n : ℕ) : ℝ) ≤ ((P k - 1 : ℕ) : ℝ) + 3 := by
          have : min (P k + 2) n ≤ (P k - 1) + 3 := by omega
          exact_mod_cast this
        have hle' : ((P k - 1 : ℕ) : ℝ) ≤ ((min (P k + 2) n : ℕ) : ℝ) := by exact_mod_cast hle
        have hl := hPle k
        have hu := hPlt k
        rw [ha]; try simp only []
        apply block_bound k hΔ hΔ'
        · exact mul_le_mul_of_nonneg_right hle' hΔ.le
        · nlinarith [mul_le_mul_of_nonneg_right hlo hΔ.le]
        · nlinarith [mul_le_mul_of_nonneg_right hhi hΔ.le]
        · nlinarith [mul_le_mul_of_nonneg_right hlen hΔ.le]
      · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
        exact mul_nonneg (by positivity) hlog6
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hMle : (M : ℝ) ≤ n * Δ + 2 := by
      rw [hM]; push_cast
      linarith [Nat.floor_le (show 0 ≤ (n : ℝ) * Δ by positivity)]
    exact mul_le_mul_of_nonneg_right hMle (mul_nonneg (by positivity) hlog6)
  -- assemble
  have htot : ∑ r ∈ Finset.range n, (f r + f (r + 1)) / 2 ≤
      Λ (n * Δ) / Δ + 3 * (n * Δ + 2) * (Real.log (1 / (6 * Δ)) + 1) := by
    have h := hcells.trans (add_le_add_left hblocks _)
    rw [div_add' _ _ _ hΔ.ne', le_div_iff₀ hΔ]
    nlinarith [h]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hnΔ : 0 ≤ (n : ℝ) * Δ := by positivity
  nlinarith [htot, hfn, mul_nonneg hnΔ hlog2]


/-! ### Monotonicity of `L` and cell estimates (for Lemma 2.3(c)) -/

/-- `L` is increasing on `(0, 1/2]`. -/
theorem L_mono_left {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1 / 2) : L u ≤ L v := by
  have hπ := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left (huv.trans hv) hπ.le
  have h2 := mul_le_mul_of_nonneg_left hv hπ.le
  have h3 := mul_le_mul_of_nonneg_left huv hπ.le
  have h4 := mul_pos hπ hu
  have hsu : 0 < Real.sin (π * u) := Real.sin_pos_of_pos_of_lt_pi h4 (by linarith)
  have hle : Real.sin (π * u) ≤ Real.sin (π * v) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h3
  unfold L
  rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.sin (π * u)),
    abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.sin (π * v))]
  exact Real.log_le_log (by linarith) (by linarith)

/-- `L` is decreasing on `[1/2, 1)`. -/
theorem L_anti_right {u v : ℝ} (hu : 1 / 2 ≤ u) (huv : u ≤ v) (hv : v < 1) : L v ≤ L u := by
  rw [← L_one_sub v, ← L_one_sub u]
  exact L_mono_left (by linarith) (by linarith) (by linarith)

/-- A rising cell: `∫_a^{a+Δ} L ≤ Δ L(a+Δ)` for `0 ≤ a`, `a + Δ ≤ 1/2`. -/
theorem integral_L_le_right {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 < Δ) (hb : a + Δ ≤ 1 / 2) :
    ∫ u in a..a + Δ, L u ≤ Δ * L (a + Δ) := by
  have hab : a ≤ a + Δ := by linarith
  have hne : ∀ᵐ u ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), u ≠ a := by
    rw [MeasureTheory.ae_iff]; simp [Real.volume_singleton]
  have hle : ∫ u in a..a + Δ, L u ≤ ∫ u in a..a + Δ, L (a + Δ) := by
    apply intervalIntegral.integral_mono_ae_restrict hab (L_intervalIntegrable _ _)
      intervalIntegrable_const
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne] with u hua hu
    have hpos : 0 < u := by
      rcases eq_or_lt_of_le hu.1 with h' | h'
      · exact absurd h'.symm hua
      · linarith
    exact L_mono_left hpos hu.2 hb
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show a + Δ - a = Δ by ring] at hle
  exact hle

/-- A falling cell: `∫_a^{a+Δ} L ≤ Δ L(a)` for `1/2 ≤ a`, `a + Δ < 1`. -/
theorem integral_L_le_left {a Δ : ℝ} (ha : 1 / 2 ≤ a) (hΔ : 0 < Δ) (hb : a + Δ < 1) :
    ∫ u in a..a + Δ, L u ≤ Δ * L a := by
  have hab : a ≤ a + Δ := by linarith
  have hle : ∫ u in a..a + Δ, L u ≤ ∫ u in a..a + Δ, L a :=
    intervalIntegral.integral_mono_on hab (L_intervalIntegrable _ _) intervalIntegrable_const
      fun u hu => L_anti_right ha hu.1 (by linarith [hu.2])
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show a + Δ - a = Δ by ring] at hle
  exact hle

/-- Any interval: `∫_a^b L ≤ (b - a) log 2`. -/
theorem integral_L_le_log_two {a b : ℝ} (hab : a ≤ b) :
    ∫ u in a..b, L u ≤ (b - a) * Real.log 2 := by
  have hle : ∫ u in a..b, L u ≤ ∫ u in a..b, Real.log 2 :=
    intervalIntegral.integral_mono_on hab (L_intervalIntegrable _ _) intervalIntegrable_const
      fun u _ => L_le_log_two u
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hle

/-- Rising cells, summed: `∫_0^{kΔ} L ≤ Δ Σ_{j<k} L((j+1)Δ)` when `kΔ ≤ 1/2`. -/
theorem rising_sum (Δ : ℝ) (hΔ : 0 < Δ) : ∀ k : ℕ, (k : ℝ) * Δ ≤ 1 / 2 →
    ∫ u in (0 : ℝ)..(k : ℝ) * Δ, L u ≤ Δ * ∑ j ∈ Finset.range k, L ((j + 1) * Δ) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : (k : ℝ) * Δ ≤ 1 / 2 := by push_cast at hk; linarith
    rw [Finset.sum_range_succ, mul_add,
      ← intervalIntegral.integral_add_adjacent_intervals (L_intervalIntegrable 0 ((k : ℝ) * Δ))
        (L_intervalIntegrable ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ))]
    have hcell := integral_L_le_right (a := (k : ℝ) * Δ)
      (mul_nonneg (Nat.cast_nonneg k) hΔ.le) hΔ (by push_cast at hk; linarith)
    have e : (k : ℝ) * Δ + Δ = ((k + 1 : ℕ) : ℝ) * Δ := by push_cast; ring
    rw [e] at hcell
    have e2 : ((k : ℝ) + 1) * Δ = ((k + 1 : ℕ) : ℝ) * Δ := by push_cast; ring
    rw [e2]
    linarith [ih hk']

/-- Falling cells, summed: `∫_{(k+1)Δ}^{(m+1)Δ} L ≤ Δ Σ_{k≤j<m} L((j+1)Δ)`. -/
theorem falling_sum (Δ : ℝ) (hΔ : 0 < Δ) (k n : ℕ) (hk : 1 / 2 ≤ ((k : ℝ) + 1) * Δ)
    (hn : ((n : ℝ) + 1) * Δ < 1) : ∀ m, k ≤ m → m ≤ n →
    ∫ u in ((k : ℝ) + 1) * Δ..((m : ℝ) + 1) * Δ, L u ≤
      Δ * ∑ j ∈ Finset.Ico k m, L ((j + 1) * Δ) := by
  intro m hkm
  induction m, hkm using Nat.le_induction with
  | base => intro _; simp
  | succ m hkm ih =>
    intro hmn
    have hm' : m ≤ n := by omega
    have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have hmn' : ((m : ℝ) + 1) + 1 ≤ (n : ℝ) + 1 := by
      have : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
      push_cast at this; linarith
    rw [Finset.sum_Ico_succ_top hkm, mul_add,
      ← intervalIntegral.integral_add_adjacent_intervals
        (L_intervalIntegrable (((k : ℝ) + 1) * Δ) (((m : ℝ) + 1) * Δ))
        (L_intervalIntegrable (((m : ℝ) + 1) * Δ) ((((m + 1 : ℕ) : ℝ) + 1) * Δ))]
    have hcell := integral_L_le_left (a := ((m : ℝ) + 1) * Δ)
      (by nlinarith [mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ m + 1) hΔ.le])
      hΔ (by nlinarith [mul_le_mul_of_nonneg_right hmn' hΔ.le])
    have e : ((m : ℝ) + 1) * Δ + Δ = (((m + 1 : ℕ) : ℝ) + 1) * Δ := by push_cast; ring
    rw [e] at hcell
    linarith [ih hm']

/-! ### 2.2 Sudler's constant (Lemma 2.1) -/

/-- `H(y) = y L(y) - Λ(y)`. Integration by parts gives `H(y) = F(πy)/π` on `(0, 1)`, so `H`
plays the role of the paper's `F`; we work with `H` directly. `f'(y) = H(y)/y²` and
`H'(y) = πy cot(πy)`. -/
noncomputable def Hsud (y : ℝ) : ℝ := y * L y - Λ y

theorem dnear_ne_zero_of_mem_Ioo {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : dnear y ≠ 0 := by
  have hπ := Real.pi_pos
  have hs : 0 < Real.sin (π * y) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  intro hd
  have := abs_sin_pi y
  rw [hd, mul_zero, Real.sin_zero, abs_of_pos hs] at this
  linarith

theorem hasDerivAt_Lambda {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : HasDerivAt Λ (L y) y := by
  have hc : ContinuousAt L y :=
    ((L_deriv_bound y (dnear_ne_zero_of_mem_Ioo h0 h1)).1).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (L_intervalIntegrable 0 y)
    measurable_L.stronglyMeasurable.stronglyMeasurableAtFilter hc

theorem hasDerivAt_Hsud {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    HasDerivAt Hsud (y * (π * Real.cot (π * y))) y := by
  have hL := (L_deriv_bound y (dnear_ne_zero_of_mem_Ioo h0 h1)).1
  have h := ((hasDerivAt_id y).mul hL).sub (hasDerivAt_Lambda h0 h1)
  exact h.congr_deriv (by simp only [id]; ring)

/-- `H` is strictly decreasing on `[1/2, 1)` (`cot πy < 0` there). -/
theorem Hsud_strictAntiOn : StrictAntiOn Hsud (Set.Ico (1 / 2) 1) := by
  have hπ := Real.pi_pos
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
  · intro y hy
    exact (hasDerivAt_Hsud (by linarith [hy.1]) hy.2).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ico] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [(hasDerivAt_Hsud hy0 hy.2).deriv, Real.cot_eq_cos_div_sin]
    have hs : 0 < Real.sin (π * y) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hy.2])
    have hc : Real.cos (π * y) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [hy.1]) (by nlinarith [hy.2])
    have hq : Real.cos (π * y) / Real.sin (π * y) < 0 := div_neg_of_neg_of_pos hc hs
    have := mul_neg_of_pos_of_neg (mul_pos hy0 hπ) hq
    linarith

/-- `H ≥ 0` on `(0, 1/2]`: `H(y) = ∫_0^y (L(y) - L(t)) dt` and `L` increases there. -/
theorem Hsud_nonneg_left {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 2) : 0 ≤ Hsud y := by
  unfold Hsud Λ
  have hle : ∫ t in (0 : ℝ)..y, L t ≤ ∫ t in (0 : ℝ)..y, L y := by
    rw [intervalIntegral.integral_of_le h0.le, intervalIntegral.integral_of_le h0.le]
    apply MeasureTheory.setIntegral_mono_on
    · exact (L_intervalIntegrable 0 y).1
    · exact MeasureTheory.integrableOn_const.mpr (Or.inr (by simp))
    · exact measurableSet_Ioc
    · intro t ht
      exact L_mono_left ht.1 ht.2 h1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  linarith

/-! #### Certified Taylor bounds for `sin`

`sinT n x = Σ_{j<n} (-1)^j x^{2j+1}/(2j+1)!` and `cosT n x = Σ_{j<n} (-1)^j x^{2j}/(2j)!`.
For `x ≥ 0` and `n ≥ 1`, `(-1)^n (sin x - sinT n x) ≥ 0` and `(-1)^n (cos x - cosT n x) ≥ 0`:
each bound follows from the previous one by integration (`nonneg_of_hasDerivAt`). -/

noncomputable def sinT (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)

noncomputable def cosT (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)

theorem hasDerivAt_sinT (n : ℕ) (x : ℝ) : HasDerivAt (sinT n) (cosT n x) x := by
  unfold sinT cosT
  apply HasDerivAt.sum
  intro j _
  have h := ((hasDerivAt_pow (2 * j + 1) x).const_mul ((-1 : ℝ) ^ j)).div_const
    ((2 * j + 1).factorial : ℝ)
  convert h using 1
  have h1 : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem hasDerivAt_cosT_succ (n : ℕ) (x : ℝ) : HasDerivAt (cosT (n + 1)) (-sinT n x) x := by
  have e : cosT (n + 1) = fun y => ∑ i ∈ Finset.range n,
      (-1) ^ (i + 1) * y ^ (2 * (i + 1)) / ((2 * (i + 1)).factorial : ℝ) + 1 := by
    funext y
    unfold cosT
    rw [Finset.sum_range_succ']
    simp
  rw [e]
  apply HasDerivAt.add_const
  unfold sinT
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.sum
  intro i _
  have h := ((hasDerivAt_pow (2 * (i + 1)) x).const_mul ((-1 : ℝ) ^ (i + 1))).div_const
    ((2 * (i + 1)).factorial : ℝ)
  convert h using 1
  have h1 : ((2 * i + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (2 * (i : ℝ) + 2) ≠ 0 := by positivity
  have e1 : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
  have e2 : (2 * (i + 1)).factorial = (2 * i + 2) * (2 * i + 1).factorial := by
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, Nat.factorial_succ]
  rw [e1, e2]
  push_cast
  field_simp
  ring

theorem sinT_zero (n : ℕ) : sinT n 0 = 0 := by
  unfold sinT
  exact Finset.sum_eq_zero fun j _ => by simp

theorem cosT_succ_zero (n : ℕ) : cosT (n + 1) 0 = 1 := by
  unfold cosT
  rw [Finset.sum_range_succ']
  simp

theorem cosT_one (x : ℝ) : cosT 1 x = 1 := by
  simp [cosT]

/-- A function vanishing at `0` with nonnegative derivative on `[0, ∞)` is nonnegative there. -/
theorem nonneg_of_hasDerivAt {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x) (h0 : g 0 = 0)
    (hpos : ∀ x, 0 ≤ x → 0 ≤ g' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hd y).deriv]
      exact hpos y (le_of_lt hy)
  have := hmono Set.left_mem_Ici hx hx
  rw [h0] at this
  exact this

theorem sin_of_cos (m : ℕ) (hc : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ m * (Real.cos x - cosT m x)) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ m * (Real.sin x - sinT m x) := by
  intro x hx
  refine nonneg_of_hasDerivAt (g := fun y => (-1) ^ m * (Real.sin y - sinT m y))
    (g' := fun y => (-1) ^ m * (Real.cos y - cosT m y)) ?_ ?_ hc hx
  · intro y
    exact ((Real.hasDerivAt_sin y).sub (hasDerivAt_sinT m y)).const_mul _
  · try simp only []
    rw [Real.sin_zero, sinT_zero, sub_zero, mul_zero]

theorem cos_of_sin (m : ℕ) (hs : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ m * (Real.sin x - sinT m x)) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ (m + 1) * (Real.cos x - cosT (m + 1) x) := by
  intro x hx
  refine nonneg_of_hasDerivAt (g := fun y => (-1) ^ (m + 1) * (Real.cos y - cosT (m + 1) y))
    (g' := fun y => (-1) ^ m * (Real.sin y - sinT m y)) ?_ ?_ hs hx
  · intro y
    have h := ((Real.hasDerivAt_cos y).sub (hasDerivAt_cosT_succ m y)).const_mul
      ((-1 : ℝ) ^ (m + 1))
    exact h.congr_deriv (by ring)
  · try simp only []
    rw [Real.cos_zero, cosT_succ_zero, sub_self, mul_zero]

theorem trig_bounds (n : ℕ) : ∀ x : ℝ, 0 ≤ x →
    0 ≤ (-1) ^ (n + 1) * (Real.cos x - cosT (n + 1) x) ∧
    0 ≤ (-1) ^ (n + 1) * (Real.sin x - sinT (n + 1) x) := by
  induction n with
  | zero =>
    have hc : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ 1 * (Real.cos x - cosT 1 x) := by
      intro x _
      rw [cosT_one, show ((-1 : ℝ)) ^ 1 = -1 by norm_num]
      linarith [Real.cos_le_one x]
    exact fun x hx => ⟨hc x hx, sin_of_cos 1 hc x hx⟩
  | succ k ih =>
    have hc := cos_of_sin (k + 1) (fun x hx => (ih x hx).2)
    exact fun x hx => ⟨hc x hx, sin_of_cos (k + 1 + 1) hc x hx⟩

theorem sin_le_sinT5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sinT 5 x := by
  have h := (trig_bounds 4 x hx).2
  rw [show ((-1 : ℝ)) ^ (4 + 1) = -1 by norm_num] at h
  linarith

theorem sinT6_le_sin {x : ℝ} (hx : 0 ≤ x) : sinT 6 x ≤ Real.sin x := by
  have h := (trig_bounds 5 x hx).2
  rw [show ((-1 : ℝ)) ^ (5 + 1) = 1 by norm_num] at h
  linarith

/-! #### Midpoint rule for concave functions -/

/-- For `g` concave on `[a, b]`, `∫_a^b g ≤ (b - a) g((a+b)/2)`. -/
theorem midpoint_ge {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg : ConcaveOn ℝ (Set.Icc a b) g)
    (hint : IntervalIntegrable g MeasureTheory.volume a b) :
    ∫ u in a..b, g u ≤ (b - a) * g ((a + b) / 2) := by
  have hpt : ∀ u ∈ Set.Icc a b, g u + g (a + b - u) ≤ 2 * g ((a + b) / 2) := by
    intro u hu
    have hu' : a + b - u ∈ Set.Icc a b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h := hg.2 hu hu' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show 1 / 2 * u + 1 / 2 * (a + b - u) = (a + b) / 2 by ring] at h
    linarith
  have hint' : IntervalIntegrable (fun u => g (a + b - u)) MeasureTheory.volume a b := by
    have := (hint.comp_sub_left (a + b)).symm
    rwa [show a + b - b = a by ring, show a + b - a = b by ring] at this
  have hrefl : ∫ u in a..b, g (a + b - u) = ∫ u in a..b, g u := by
    rw [intervalIntegral.integral_comp_sub_left g (a + b),
      show a + b - b = a by ring, show a + b - a = b by ring]
  have hmono := intervalIntegral.integral_mono_on hab.le (hint.add hint') intervalIntegrable_const
    hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hint hint', hrefl] at hmono
  linarith

/-- `Λ(1 - y) = -Λ(y)` (from `∫_0^1 L = 0` and `L(1 - t) = L(t)`). -/
theorem Lambda_one_sub (y : ℝ) : Λ (1 - y) = -Λ y := by
  unfold Λ
  have h0 := integral_L_unit
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (L_intervalIntegrable 0 (1 - y)) (L_intervalIntegrable (1 - y) 1)
  have hrefl : ∫ t in (1 - y)..1, L t = ∫ t in (0 : ℝ)..y, L t := by
    have := intervalIntegral.integral_comp_sub_left L (a := 0) (b := y) 1
    simp only [sub_zero, L_one_sub] at this
    exact this.symm
  linarith

/-! #### Certified rational bounds for `L` and its integral

All quantities below are computable rationals. `native_decide` evaluates the final
comparisons; the lemmas in this section show that they bound the real quantities. -/

namespace Cert

def piLo : ℚ := 3141592 / 10 ^ 6
def piHi : ℚ := 3141593 / 10 ^ 6
def l2lo : ℚ := 6931471803 / 10 ^ 10
def l2hi : ℚ := 6931471808 / 10 ^ 10
def Den : ℚ := 2 ^ 64

/-- Outward rounding to the grid `2⁻⁶⁴ ℤ`. -/
def down (x : ℚ) : ℚ := (⌊x * Den⌋ : ℚ) / Den
def up (x : ℚ) : ℚ := (⌈x * Den⌉ : ℚ) / Den

def qsinT (n : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range n, (-1) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℚ)

def logS (n : ℕ) (x : ℚ) : ℚ := ∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℚ) + 1)
def logR (n : ℕ) (x : ℚ) : ℚ := |x| ^ (n + 1) / (1 - |x|)

/-- Doubling until the argument is at least `1/2`; returns the argument and the count. -/
def red : ℕ → ℚ → ℕ → ℚ × ℕ
  | 0, w, j => (w, j)
  | fuel + 1, w, j => if w < 1 / 2 then red fuel (2 * w) (j + 1) else (w, j)

def logUp (w : ℚ) : ℚ :=
  if 1 / 2 ≤ (red 400 w 0).1 ∧ (red 400 w 0).1 ≤ 3 / 2 then
    -logS 40 (1 - (red 400 w 0).1) + logR 40 (1 - (red 400 w 0).1) - (red 400 w 0).2 * l2lo
  else w - 1

def logLo (w : ℚ) : ℚ :=
  if 1 / 2 ≤ (red 400 w 0).1 ∧ (red 400 w 0).1 ≤ 3 / 2 then
    -logS 40 (1 - (red 400 w 0).1) - logR 40 (1 - (red 400 w 0).1) - (red 400 w 0).2 * l2hi
  else 1 - 1 / w

def sUp (t : ℚ) : ℚ := up (2 * qsinT 5 (piHi * t))
def sLo (t : ℚ) : ℚ := down (2 * qsinT 6 (piLo * t))
def Lup (t : ℚ) : ℚ := logUp (sUp t)
def Llo (t : ℚ) : ℚ := logLo (sLo t)

/-- Graded nodes `t_i = y (i/N)⁴`. -/
def node (y : ℚ) (N : ℕ) (i : ℕ) : ℚ := y * ((i : ℚ) / N) ^ 4

/-- Lower bound for `Λ(y)`: `∫_0^{t₁} L ≥ t₁(log 4t₁ - 1)`, then trapezoids. -/
def trapLo (y : ℚ) (N : ℕ) : ℚ :=
  node y N 1 * (logLo (4 * node y N 1) - 1) +
    ∑ i ∈ Finset.Ico 1 N,
      (node y N (i + 1) - node y N i) * ((Llo (node y N i) + Llo (node y N (i + 1))) / 2)

/-- Upper bound for `Λ(y)`: `∫_0^{t₁} L ≤ 0`, then midpoints. -/
def midUp (y : ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.Ico 1 N,
    (node y N (i + 1) - node y N i) * Lup ((node y N i + node y N (i + 1)) / 2)

/-- The positivity side condition for `Llo` at the nodes `1, …, N`. -/
def okLo (y : ℚ) (N : ℕ) : Bool :=
  (List.range N).all fun i => decide (0 < sLo (node y N (i + 1)))

/-! ##### Soundness -/

theorem Den_pos : (0 : ℚ) < Den := by unfold Den; norm_num

theorem down_le (x : ℚ) : down x ≤ x := by
  unfold down
  rw [div_le_iff₀ Den_pos]
  exact Int.floor_le _

theorem le_up (x : ℚ) : x ≤ up x := by
  unfold up
  rw [le_div_iff₀ Den_pos]
  exact Int.le_ceil _

theorem cast_qsinT (n : ℕ) (x : ℚ) : ((qsinT n x : ℚ) : ℝ) = sinT n (x : ℝ) := by
  simp [qsinT, sinT]

theorem cast_logS (n : ℕ) (x : ℚ) :
    ((logS n x : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (x : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
  simp [logS]

theorem cast_logR (n : ℕ) (x : ℚ) :
    ((logR n x : ℚ) : ℝ) = |(x : ℝ)| ^ (n + 1) / (1 - |(x : ℝ)|) := by
  simp [logR]

theorem red_spec : ∀ (fuel : ℕ) (w : ℚ) (j : ℕ), ∃ k : ℕ, red fuel w j = (w * 2 ^ k, j + k) := by
  intro fuel
  induction fuel with
  | zero => intro w j; exact ⟨0, by simp [red]⟩
  | succ f ih =>
    intro w j
    simp only [red]
    split_ifs
    · obtain ⟨k, hk⟩ := ih (2 * w) (j + 1)
      refine ⟨k + 1, ?_⟩
      rw [hk, Prod.mk.injEq]
      exact ⟨by ring, by ring⟩
    · exact ⟨0, by simp⟩

theorem cast_l2 : ((l2lo : ℚ) : ℝ) < Real.log 2 ∧ Real.log 2 < ((l2hi : ℚ) : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  unfold l2lo l2hi
  push_cast
  constructor <;> linarith

/-- The common core of `logUp`/`logLo`: two-sided bounds after scaling by `2^k`. -/
theorem log_scaled_bounds (w : ℚ) (hw : 0 < w) (k : ℕ)
    (h1 : (1 : ℚ) / 2 ≤ w * 2 ^ k) (h2 : w * 2 ^ k ≤ 3 / 2) :
    Real.log (w : ℝ) ≤ ((-logS 40 (1 - w * 2 ^ k) + logR 40 (1 - w * 2 ^ k) - k * l2lo : ℚ) : ℝ) ∧
    ((-logS 40 (1 - w * 2 ^ k) - logR 40 (1 - w * 2 ^ k) - k * l2hi : ℚ) : ℝ) ≤
      Real.log (w : ℝ) := by
  obtain ⟨hl2lo, hl2hi⟩ := cast_l2
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hx1 : (((1 - w * 2 ^ k : ℚ)) : ℝ) = 1 - (w : ℝ) * 2 ^ k := by push_cast; ring
  have hxabs : |(((1 - w * 2 ^ k : ℚ)) : ℝ)| < 1 := by
    have a1 : ((1 / 2 : ℚ) : ℝ) ≤ ((w * 2 ^ k : ℚ) : ℝ) := by exact_mod_cast h1
    have a2 : ((w * 2 ^ k : ℚ) : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast at a1 a2
    rw [hx1, abs_lt]; constructor <;> linarith
  have hb := Real.abs_log_sub_add_sum_range_le hxabs 40
  rw [← cast_logS, ← cast_logR, abs_le] at hb
  have hlogw : Real.log (1 - (((1 - w * 2 ^ k : ℚ)) : ℝ)) =
      Real.log (w : ℝ) + k * Real.log 2 := by
    rw [hx1, show (1 : ℝ) - (1 - (w : ℝ) * 2 ^ k) = (w : ℝ) * 2 ^ k by ring,
      Real.log_mul hw'.ne' (by positivity), Real.log_pow]
  rw [hlogw] at hb
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have m1 := mul_le_mul_of_nonneg_left hl2lo.le hk
  have m2 := mul_le_mul_of_nonneg_left hl2hi.le hk
  have e1 : ((-logS 40 (1 - w * 2 ^ k) + logR 40 (1 - w * 2 ^ k) - k * l2lo : ℚ) : ℝ) =
      -((logS 40 (1 - w * 2 ^ k) : ℚ) : ℝ) + ((logR 40 (1 - w * 2 ^ k) : ℚ) : ℝ) -
        (k : ℝ) * ((l2lo : ℚ) : ℝ) := by
    simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_natCast]
  have e2 : ((-logS 40 (1 - w * 2 ^ k) - logR 40 (1 - w * 2 ^ k) - k * l2hi : ℚ) : ℝ) =
      -((logS 40 (1 - w * 2 ^ k) : ℚ) : ℝ) - ((logR 40 (1 - w * 2 ^ k) : ℚ) : ℝ) -
        (k : ℝ) * ((l2hi : ℚ) : ℝ) := by
    simp only [Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_natCast]
  rw [e1, e2]
  constructor <;> linarith [hb.1, hb.2]

theorem log_le_logUp (w : ℚ) (hw : 0 < w) : Real.log (w : ℝ) ≤ (logUp w : ℝ) := by
  obtain ⟨k, hk⟩ := red_spec 400 w 0
  unfold logUp
  rw [hk]
  simp only [zero_add]
  split_ifs with h
  · exact (log_scaled_bounds w hw k h.1 h.2).1
  · push_cast
    exact Real.log_le_sub_one_of_pos (by exact_mod_cast hw)

theorem logLo_le_log (w : ℚ) (hw : 0 < w) : (logLo w : ℝ) ≤ Real.log (w : ℝ) := by
  obtain ⟨k, hk⟩ := red_spec 400 w 0
  unfold logLo
  rw [hk]
  simp only [zero_add]
  split_ifs with h
  · exact (log_scaled_bounds w hw k h.1 h.2).2
  · have hw' : (0 : ℝ) < w := by exact_mod_cast hw
    have := Real.one_sub_inv_le_log_of_pos hw'
    push_cast
    simpa [one_div] using this

theorem cast_piLo : ((piLo : ℚ) : ℝ) < π := by
  have := Real.pi_gt_d6; unfold piLo; push_cast; linarith

theorem cast_piHi : π < ((piHi : ℚ) : ℝ) := by
  have := Real.pi_lt_d6; unfold piHi; push_cast; linarith

/-- `L(t) ≤ Lup(t)` for rational `0 < t ≤ 49/100`. -/
theorem L_le_Lup (t : ℚ) (ht0 : 0 < t) (ht1 : t ≤ 49 / 100) : L (t : ℝ) ≤ (Lup t : ℝ) := by
  have hπ := Real.pi_pos
  have hπhi := cast_piHi
  have hπ6 := Real.pi_gt_d6
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  have ht1' : (t : ℝ) ≤ 49 / 100 := ((Rat.cast_le (K := ℝ)).mpr ht1).trans_eq (by norm_num)
  have hph : ((piHi : ℚ) : ℝ) = 3.141593 := by unfold piHi; push_cast; norm_num
  have hs : 0 < Real.sin (π * t) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hmono : Real.sin (π * t) ≤ Real.sin ((piHi : ℝ) * t) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by rw [hph]; nlinarith)
      (by nlinarith)
  have hT := sin_le_sinT5 (show (0 : ℝ) ≤ (piHi : ℝ) * t by rw [hph]; positivity)
  have hcast : sinT 5 ((piHi : ℝ) * t) = ((qsinT 5 (piHi * t) : ℚ) : ℝ) := by
    rw [cast_qsinT, Rat.cast_mul]
  have hup : ((2 * qsinT 5 (piHi * t) : ℚ) : ℝ) ≤ ((sUp t : ℚ) : ℝ) := by
    exact_mod_cast le_up _
  push_cast at hup
  have hle : 2 * Real.sin (π * t) ≤ ((sUp t : ℚ) : ℝ) := by linarith
  have hsUp : 0 < sUp t := by
    have : (0 : ℝ) < ((sUp t : ℚ) : ℝ) := by linarith
    exact_mod_cast this
  unfold L
  rw [abs_of_pos (show (0 : ℝ) < 2 * Real.sin (π * t) by linarith)]
  calc Real.log (2 * Real.sin (π * t)) ≤ Real.log ((sUp t : ℚ) : ℝ) :=
        Real.log_le_log (by linarith) hle
    _ ≤ (Lup t : ℝ) := log_le_logUp _ hsUp

/-- `Llo(t) ≤ L(t)` for rational `0 < t ≤ 49/100`, provided `sLo t > 0`. -/
theorem Llo_le_L (t : ℚ) (ht0 : 0 < t) (ht1 : t ≤ 49 / 100) (hpos : 0 < sLo t) :
    (Llo t : ℝ) ≤ L (t : ℝ) := by
  have hπ := Real.pi_pos
  have hπlo := cast_piLo
  have hπ6 := Real.pi_lt_d6
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  have ht1' : (t : ℝ) ≤ 49 / 100 := ((Rat.cast_le (K := ℝ)).mpr ht1).trans_eq (by norm_num)
  have hpl : ((piLo : ℚ) : ℝ) = 3.141592 := by unfold piLo; push_cast; norm_num
  have hs : 0 < Real.sin (π * t) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hmono : Real.sin ((piLo : ℝ) * t) ≤ Real.sin (π * t) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by rw [hpl]; nlinarith) (by nlinarith)
      (by nlinarith)
  have hT := sinT6_le_sin (show (0 : ℝ) ≤ (piLo : ℝ) * t by rw [hpl]; positivity)
  have hcast : sinT 6 ((piLo : ℝ) * t) = ((qsinT 6 (piLo * t) : ℚ) : ℝ) := by
    rw [cast_qsinT, Rat.cast_mul]
  have hdn : ((sLo t : ℚ) : ℝ) ≤ ((2 * qsinT 6 (piLo * t) : ℚ) : ℝ) := by
    exact_mod_cast down_le _
  push_cast at hdn
  have hle : ((sLo t : ℚ) : ℝ) ≤ 2 * Real.sin (π * t) := by linarith
  have hpos' : (0 : ℝ) < ((sLo t : ℚ) : ℝ) := by exact_mod_cast hpos
  unfold L
  rw [abs_of_pos (show (0 : ℝ) < 2 * Real.sin (π * t) by linarith)]
  calc (Llo t : ℝ) ≤ Real.log ((sLo t : ℚ) : ℝ) := logLo_le_log _ hpos
    _ ≤ Real.log (2 * Real.sin (π * t)) := Real.log_le_log hpos' hle

theorem node_zero (y : ℚ) (N : ℕ) : node y N 0 = 0 := by simp [node]

theorem node_last (y : ℚ) (N : ℕ) (hN : 1 ≤ N) : node y N N = y := by
  have : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp [node, div_self this]

theorem node_pos (y : ℚ) (N : ℕ) (hN : 1 ≤ N) (hy : 0 < y) (i : ℕ) (hi : 1 ≤ i) :
    0 < node y N i := by
  unfold node
  have : (0 : ℚ) < (i : ℚ) / N := div_pos (by exact_mod_cast hi) (by exact_mod_cast hN)
  exact mul_pos hy (pow_pos this 4)

theorem node_lt (y : ℚ) (N : ℕ) (hN : 1 ≤ N) (hy : 0 < y) (i : ℕ) :
    node y N i < node y N (i + 1) := by
  unfold node
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have h1 : (i : ℚ) / N < ((i + 1 : ℕ) : ℚ) / N := by
    rw [div_lt_div_iff_of_pos_right hN']; push_cast; linarith
  have h0 : (0 : ℚ) ≤ (i : ℚ) / N := by positivity
  have := pow_lt_pow_left h1 h0 (by norm_num : (4 : ℕ) ≠ 0)
  nlinarith

theorem node_le (y : ℚ) (N : ℕ) (hN : 1 ≤ N) (hy : 0 < y) (i : ℕ) (hi : i ≤ N) :
    node y N i ≤ y := by
  unfold node
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have h1 : (i : ℚ) / N ≤ 1 := by rw [div_le_one hN']; exact_mod_cast hi
  have h0 : (0 : ℚ) ≤ (i : ℚ) / N := by positivity
  have := pow_le_one₀ h0 h1 (n := 4)
  nlinarith

/-- `trapLo` is a certified lower bound for `Λ(y)`. -/
theorem trapLo_le_Lambda (y : ℚ) (N : ℕ) (hN : 2 ≤ N) (hy0 : 0 < y) (hy1 : y ≤ 49 / 100)
    (hok : okLo y N = true) : (trapLo y N : ℝ) ≤ Λ (y : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have hokn : ∀ i, i < N → 0 < sLo (node y N (i + 1)) := by
    intro i hi
    unfold okLo at hok
    rw [List.all_eq_true] at hok
    have := hok i (List.mem_range.mpr hi)
    simpa using this
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun i : ℕ => ((node y N i : ℚ) : ℝ) := ⟨_, rfl⟩
  have hr0 : r 0 = 0 := by rw [hr]; simp [node_zero]
  have hrN : r N = (y : ℝ) := by rw [hr]; simp only []; rw [node_last y N hN1]
  -- `Λ(y) = ∫_0^{r 1} L + Σ_{i ∈ [1, N)} ∫_{r i}^{r (i+1)} L`
  have hsplit : Λ (y : ℝ) = (∫ t in (0 : ℝ)..r 1, L t) +
      ∑ i ∈ Finset.Ico 1 N, ∫ t in r i..r (i + 1), L t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals_Ico hN1 (fun _ _ => L_intervalIntegrable _ _),
      hrN, intervalIntegral.integral_add_adjacent_intervals (L_intervalIntegrable _ _)
      (L_intervalIntegrable _ _)]
    rfl
  -- the initial piece
  have hr1pos : (0 : ℝ) < r 1 := by rw [hr]; show (0 : ℝ) < ((node y N 1 : ℚ) : ℝ); exact_mod_cast node_pos y N hN1 hy0 1 le_rfl
  have hr1le : r 1 ≤ 1 / 2 := by
    have : node y N 1 ≤ y := node_le y N hN1 hy0 1 hN1
    have : ((node y N 1 : ℚ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast this
    have hy1' : (y : ℝ) ≤ 49 / 100 := ((Rat.cast_le (K := ℝ)).mpr hy1).trans_eq (by norm_num)
    rw [hr]; simp only []; linarith
  have hinit : ((node y N 1 * (logLo (4 * node y N 1) - 1) : ℚ) : ℝ) ≤ ∫ t in (0 : ℝ)..r 1, L t := by
    have h1 := integral_L_ge (r 1) hr1pos hr1le
    have h4 : (0 : ℚ) < 4 * node y N 1 := by have := node_pos y N hN1 hy0 1 le_rfl; linarith
    have h2 := logLo_le_log (4 * node y N 1) h4
    have hr1 : ((node y N 1 : ℚ) : ℝ) = r 1 := by rw [hr]
    push_cast at h2 ⊢
    rw [hr1] at h2 ⊢
    have := mul_le_mul_of_nonneg_left h2 hr1pos.le
    nlinarith
  -- the cells
  have hcells : ∀ i ∈ Finset.Ico 1 N,
      ((((node y N (i + 1) - node y N i) *
        ((Llo (node y N i) + Llo (node y N (i + 1))) / 2) : ℚ)) : ℝ) ≤
      ∫ t in r i..r (i + 1), L t := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have ha := node_pos y N hN1 hy0 i hi.1
    have hb := node_pos y N hN1 hy0 (i + 1) (by omega)
    have hab := node_lt y N hN1 hy0 i
    have hbl := node_le y N hN1 hy0 (i + 1) (by omega)
    have hal := node_le y N hN1 hy0 i (by omega)
    have hLa := Llo_le_L (node y N i) ha (hal.trans hy1) (by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact hokn j (by omega))
    have hLb := Llo_le_L (node y N (i + 1)) hb (hbl.trans hy1) (hokn i hi.2)
    have hab' : (((node y N i : ℚ)) : ℝ) < ((node y N (i + 1) : ℚ) : ℝ) := by exact_mod_cast hab
    have ha' : (0 : ℝ) < ((node y N i : ℚ) : ℝ) := by exact_mod_cast ha
    have hb1 : ((node y N (i + 1) : ℚ) : ℝ) < 1 := by
      have : ((node y N (i + 1) : ℚ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hbl
      have hy1' : (y : ℝ) ≤ 49 / 100 := ((Rat.cast_le (K := ℝ)).mpr hy1).trans_eq (by norm_num)
      linarith
    have hcc := cell_concave 0 (by simpa using ha') hab' (by simpa using hb1)
    rw [hr]; simp only []
    push_cast
    have hd : (0 : ℝ) ≤ ((node y N (i + 1) : ℚ) : ℝ) - ((node y N i : ℚ) : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hLa hLb) hd]
  rw [hsplit]
  unfold trapLo
  push_cast
  have hsum := Finset.sum_le_sum hcells
  push_cast at hsum hinit
  linarith

/-- `midUp` is a certified upper bound for `Λ(y)`. -/
theorem Lambda_le_midUp (y : ℚ) (N : ℕ) (hN : 2 ≤ N) (hy0 : 0 < y) (hy1 : y ≤ 49 / 100) :
    Λ (y : ℝ) ≤ (midUp y N : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun i : ℕ => ((node y N i : ℚ) : ℝ) := ⟨_, rfl⟩
  have hrN : r N = (y : ℝ) := by rw [hr]; simp only []; rw [node_last y N hN1]
  have hsplit : Λ (y : ℝ) = (∫ t in (0 : ℝ)..r 1, L t) +
      ∑ i ∈ Finset.Ico 1 N, ∫ t in r i..r (i + 1), L t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals_Ico hN1 (fun _ _ => L_intervalIntegrable _ _),
      hrN, intervalIntegral.integral_add_adjacent_intervals (L_intervalIntegrable _ _)
      (L_intervalIntegrable _ _)]
    rfl
  have hr1pos : (0 : ℝ) < r 1 := by rw [hr]; show (0 : ℝ) < ((node y N 1 : ℚ) : ℝ); exact_mod_cast node_pos y N hN1 hy0 1 le_rfl
  have hr1le : r 1 ≤ 1 / 6 := by
    -- `t₁ = y/N⁴ ≤ y/16`
    have h : node y N 1 ≤ y / 16 := by
      unfold node
      have hN' : (2 : ℚ) ≤ N := by exact_mod_cast hN
      have : ((1 : ℕ) : ℚ) / N ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith
      have h0 : (0 : ℚ) ≤ ((1 : ℕ) : ℚ) / N := by positivity
      have := pow_le_pow_left h0 this 4
      nlinarith
    have : ((node y N 1 : ℚ) : ℝ) ≤ ((y / 16 : ℚ) : ℝ) := by exact_mod_cast h
    have hy1' : (y : ℝ) ≤ 49 / 100 := ((Rat.cast_le (K := ℝ)).mpr hy1).trans_eq (by norm_num)
    push_cast at this
    rw [hr]; simp only []; linarith
  have hinit : ∫ t in (0 : ℝ)..r 1, L t ≤ 0 := by
    have := intervalIntegral.integral_mono_on hr1pos.le (L_intervalIntegrable 0 (r 1))
      intervalIntegrable_const (fun t ht => L_nonpos_small ht.1 (ht.2.trans hr1le))
    simpa using this
  have hcells : ∀ i ∈ Finset.Ico 1 N, ∫ t in r i..r (i + 1), L t ≤
      ((((node y N (i + 1) - node y N i) *
        Lup ((node y N i + node y N (i + 1)) / 2) : ℚ)) : ℝ) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have ha := node_pos y N hN1 hy0 i hi.1
    have hab := node_lt y N hN1 hy0 i
    have hbl := node_le y N hN1 hy0 (i + 1) (by omega)
    have hmid0 : 0 < (node y N i + node y N (i + 1)) / 2 := by linarith
    have hmid1 : (node y N i + node y N (i + 1)) / 2 ≤ 49 / 100 := by linarith
    have hLm := L_le_Lup _ hmid0 hmid1
    have hab' : (((node y N i : ℚ)) : ℝ) < ((node y N (i + 1) : ℚ) : ℝ) := by exact_mod_cast hab
    have ha' : (0 : ℝ) < ((node y N i : ℚ) : ℝ) := by exact_mod_cast ha
    have hb1 : ((node y N (i + 1) : ℚ) : ℝ) < 1 := by
      have : ((node y N (i + 1) : ℚ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hbl
      have hy1' : (y : ℝ) ≤ 49 / 100 := ((Rat.cast_le (K := ℝ)).mpr hy1).trans_eq (by norm_num)
      linarith
    have hmg := midpoint_ge hab' (L_concaveOn_Icc 0 (by simpa using ha') (by simpa using hb1))
      (L_intervalIntegrable _ _)
    rw [hr]; simp only []
    push_cast at hLm ⊢
    have hd : (0 : ℝ) ≤ ((node y N (i + 1) : ℚ) : ℝ) - ((node y N i : ℚ) : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hLm hd]
  rw [hsplit]
  unfold midUp
  push_cast
  have hsum := Finset.sum_le_sum hcells
  push_cast at hsum
  linarith

end Cert

/-! #### The three integral facts, by `native_decide` -/

theorem cert_Lambda_sixth : (-161538 / 1000000 : ℚ) ≤ Cert.trapLo (1 / 6) 1000 := by
  native_decide
theorem cert_okLo_sixth : Cert.okLo (1 / 6) 1000 = true := by native_decide
theorem cert_H_lo : (0 : ℚ) < 791224 / 1000000 * Cert.Llo (208776 / 1000000) +
    Cert.trapLo (208776 / 1000000) 1000 := by native_decide
theorem cert_okLo_lo : Cert.okLo (208776 / 1000000) 1000 = true := by native_decide
theorem cert_sLo_lo : (0 : ℚ) < Cert.sLo (208776 / 1000000) := by native_decide
theorem cert_H_hi : 791229 / 1000000 * Cert.Lup (208771 / 1000000) +
    Cert.midUp (208771 / 1000000) 1000 < (0 : ℚ) := by native_decide

/-! #### Numerical facts for Lemma 2.1

These five point facts are the only numerical input to Lemma 2.1. Their margins are
`5.0·10⁻⁶`, `8.3·10⁻⁶`, `7.8·10⁻⁶`, `8.9·10⁻⁷` and `7.0·10⁻⁷`. -/

theorem num_Lambda_five_sixths : Λ (5 / 6) ≤ 0.161538 := by
  have h := Cert.trapLo_le_Lambda (1 / 6) 1000 (by norm_num) (by norm_num) (by norm_num)
    cert_okLo_sixth
  have hc : ((-161538 / 1000000 : ℚ) : ℝ) ≤ ((Cert.trapLo (1 / 6) 1000 : ℚ) : ℝ) := by
    exact_mod_cast cert_Lambda_sixth
  have hy : ((1 / 6 : ℚ) : ℝ) = 1 / 6 := by norm_num
  rw [hy] at h
  push_cast at hc
  have hs := Lambda_one_sub (1 / 6)
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] at hs
  rw [hs]
  linarith

theorem num_Hsud_lo : 0 < Hsud 0.791224 := by
  have h := Cert.trapLo_le_Lambda (208776 / 1000000) 1000 (by norm_num) (by norm_num)
    (by norm_num) cert_okLo_lo
  have hL := Cert.Llo_le_L (208776 / 1000000) (by norm_num) (by norm_num) cert_sLo_lo
  have hc : ((0 : ℚ) : ℝ) < ((791224 / 1000000 * Cert.Llo (208776 / 1000000) +
      Cert.trapLo (208776 / 1000000) 1000 : ℚ) : ℝ) := by
    exact_mod_cast cert_H_lo
  have hy : ((208776 / 1000000 : ℚ) : ℝ) = 0.208776 := by norm_num
  rw [hy] at h hL
  push_cast at hc
  have hs := Lambda_one_sub (0.208776 : ℝ)
  have hL1 := L_one_sub (0.208776 : ℝ)
  rw [show (1 : ℝ) - 0.208776 = 0.791224 by norm_num] at hs hL1
  unfold Hsud
  rw [hs, hL1]
  nlinarith [mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 0.791224 by norm_num)]

theorem num_Hsud_hi : Hsud 0.791229 < 0 := by
  have h := Cert.Lambda_le_midUp (208771 / 1000000) 1000 (by norm_num) (by norm_num)
    (by norm_num)
  have hL := Cert.L_le_Lup (208771 / 1000000) (by norm_num) (by norm_num)
  have hc : ((791229 / 1000000 * Cert.Lup (208771 / 1000000) +
      Cert.midUp (208771 / 1000000) 1000 : ℚ) : ℝ) < ((0 : ℚ) : ℝ) := by
    exact_mod_cast cert_H_hi
  have hy : ((208771 / 1000000 : ℚ) : ℝ) = 0.208771 := by norm_num
  rw [hy] at h hL
  push_cast at hc
  have hs := Lambda_one_sub (0.208771 : ℝ)
  have hL1 := L_one_sub (0.208771 : ℝ)
  rw [show (1 : ℝ) - 0.208771 = 0.791229 by norm_num] at hs hL1
  unfold Hsud
  rw [hs, hL1]
  nlinarith [mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 0.791229 by norm_num)]



theorem num_L_lo : L 0.791224 ≤ 0.198629 := by
  have hπ := Real.pi_pos
  have hπlo := Real.pi_gt_d6
  have hπhi := Real.pi_lt_d6
  have hsin_eq : Real.sin (π * 0.791224) = Real.sin (π * 0.208776) := by
    rw [← Real.sin_pi_sub]; congr 1; ring
  have hpos : 0 < Real.sin (π * 0.208776) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hmono : Real.sin (π * 0.208776) ≤ Real.sin (3.141593 * 0.208776) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
  have hT := sin_le_sinT5 (show (0 : ℝ) ≤ 3.141593 * 0.208776 by norm_num)
  have hnum : 2 * sinT 5 (3.141593 * 0.208776) ≤ 1.219729 := by
    unfold sinT
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hexp := Real.exp_bound (x := 0.198629) (n := 8) (by norm_num [abs_le]) (by norm_num)
  rw [abs_of_pos (show (0 : ℝ) < 0.198629 by norm_num), abs_le] at hexp
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  obtain ⟨he1, he2⟩ := hexp
  unfold L
  rw [hsin_eq, abs_of_pos (show (0 : ℝ) < 2 * Real.sin (π * 0.208776) by linarith),
    Real.log_le_iff_le_exp (show (0 : ℝ) < 2 * Real.sin (π * 0.208776) by linarith)]
  linarith

theorem num_L_hi : 0.198607 ≤ L 0.791229 := by
  have hπ := Real.pi_pos
  have hπlo := Real.pi_gt_d6
  have hπhi := Real.pi_lt_d6
  have hsin_eq : Real.sin (π * 0.791229) = Real.sin (π * 0.208771) := by
    rw [← Real.sin_pi_sub]; congr 1; ring
  have hmono : Real.sin (3.141592 * 0.208771) ≤ Real.sin (π * 0.208771) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
  have hT := sinT6_le_sin (show (0 : ℝ) ≤ 3.141592 * 0.208771 by norm_num)
  have hnum : 1.2197028 ≤ 2 * sinT 6 (3.141592 * 0.208771) := by
    unfold sinT
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hexp := Real.exp_bound (x := 0.198607) (n := 8) (by norm_num [abs_le]) (by norm_num)
  rw [abs_of_pos (show (0 : ℝ) < 0.198607 by norm_num), abs_le] at hexp
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  obtain ⟨he1, he2⟩ := hexp
  unfold L
  rw [hsin_eq, abs_of_pos (show (0 : ℝ) < 2 * Real.sin (π * 0.208771) by linarith),
    Real.le_log_iff_exp_le (show (0 : ℝ) < 2 * Real.sin (π * 0.208771) by linarith)]
  linarith


/-- Lemma 2.1, first part: `H` (equivalently `F(π·)`) has a unique zero `x₀` in `(1/2, 1)`.
(On `(0, 1/2]` we have `H ≥ 0`, and `f` is increasing there; see `f_le_f_x0`.) -/
theorem exists_unique_x0 : ∃! x₀ : ℝ, x₀ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ Hsud x₀ = 0 := by
  have hcont : ContinuousOn Hsud (Set.Icc (0.791224 : ℝ) 0.791229) := fun y hy =>
    (hasDerivAt_Hsud (by linarith [hy.1]) (by linarith [hy.2])).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hHx⟩ := intermediate_value_Icc' (by norm_num) hcont
    ⟨num_Hsud_hi.le, num_Hsud_lo.le⟩
  refine ⟨x, ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hHx⟩, ?_⟩
  rintro z ⟨hz, hHz⟩
  exact Hsud_strictAntiOn.injOn ⟨hz.1.le, hz.2⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    (hHz.trans hHx.symm)

/-- `x₀ = 0.79122…`. -/
noncomputable def x0 : ℝ := Classical.choose exists_unique_x0.exists

theorem x0_spec : x0 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ Hsud x0 = 0 :=
  Classical.choose_spec exists_unique_x0.exists

theorem x0_bounds : 0.791224 < x0 ∧ x0 < 0.791229 := by
  obtain ⟨hx, hH⟩ := x0_spec
  have ha : (0.791224 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hb : (0.791229 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx' : x0 ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hlo := num_Hsud_lo
  have hhi := num_Hsud_hi
  constructor
  · by_contra h
    push_neg at h
    rcases h.lt_or_eq with h' | h'
    · have := Hsud_strictAntiOn hx' ha h'
      linarith
    · rw [h'] at hH; linarith
  · by_contra h
    push_neg at h
    rcases h.lt_or_eq with h' | h'
    · have := Hsud_strictAntiOn hb hx' h'
      linarith
    · rw [← h'] at hH; linarith

theorem f_x0_eq : f x0 = L x0 := by
  obtain ⟨hx, hH⟩ := x0_spec
  have hx0 : x0 ≠ 0 := by linarith [hx.1]
  have : Λ x0 = x0 * L x0 := by unfold Hsud at hH; linarith
  unfold f
  rw [this, mul_div_cancel_left₀ _ hx0]

theorem hasDerivAt_f {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : HasDerivAt f (Hsud y / y ^ 2) y := by
  have h := (hasDerivAt_Lambda h0 h1).div (hasDerivAt_id y) h0.ne'
  exact h.congr_deriv (by unfold Hsud; simp only [id]; ring)

/-- `f(y) ≤ f(x₀)` for every `y > 0`. -/
theorem f_le_f_x0 {y : ℝ} (hy : 0 < y) : f y ≤ f x0 := by
  obtain ⟨hx, hH⟩ := x0_spec
  have hx0 : 0 < x0 := by linarith [hx.1]
  have hx' : x0 ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  rcases lt_or_le y 1 with hy1 | hy1
  · rcases le_total y x0 with hyx | hyx
    · have hmono : MonotoneOn f (Set.Ioc 0 x0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 x0)
        · intro z hz
          exact (hasDerivAt_f hz.1 (by linarith [hz.2, hx.2])).continuousAt.continuousWithinAt
        · intro z hz
          rw [interior_Ioc] at hz
          exact (hasDerivAt_f hz.1 (by linarith [hz.2, hx.2])).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [interior_Ioc] at hz
          rw [(hasDerivAt_f hz.1 (by linarith [hz.2, hx.2])).deriv]
          refine div_nonneg ?_ (sq_nonneg z)
          rcases le_or_lt z (1 / 2) with hz2 | hz2
          · exact Hsud_nonneg_left hz.1 hz2
          · have := Hsud_strictAntiOn ⟨hz2.le, by linarith [hz.2, hx.2]⟩ hx' hz.2
            linarith
      exact hmono ⟨hy, hyx⟩ ⟨hx0, le_rfl⟩ hyx
    · have hanti : AntitoneOn f (Set.Ico x0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ico x0 1)
        · intro z hz
          exact (hasDerivAt_f (by linarith [hz.1]) hz.2).continuousAt.continuousWithinAt
        · intro z hz
          rw [interior_Ico] at hz
          exact (hasDerivAt_f (by linarith [hz.1]) hz.2).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [interior_Ico] at hz
          rw [(hasDerivAt_f (by linarith [hz.1]) hz.2).deriv]
          refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg z)
          have := Hsud_strictAntiOn hx' ⟨by linarith [hz.1, hx.1], hz.2⟩ hz.1
          linarith
      exact hanti ⟨le_rfl, hx.2⟩ ⟨hyx, hy1⟩ hyx
  · -- `y ≥ 1`: `f(y) ≤ G* < K`
    have hΛ : Λ y ≤ Gstar := by
      rw [Gstar_eq.1]; exact Gstar_eq.2.2 ⟨_, rfl⟩
    have hG : Gstar ≤ 0.161538 := by rw [Gstar_eq.1]; exact num_Lambda_five_sixths
    have hLx0 : 0.198607 ≤ L x0 :=
      num_L_hi.trans (L_anti_right hx.1.le x0_bounds.2.le (by norm_num))
    rw [f_x0_eq]
    unfold f
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hy1 (show (0 : ℝ) ≤ L x0 by linarith)]

/-- Lemma 2.1: `K = sup_{y>0} f(y) = f(x₀) = L(x₀)`, with certified enclosures. -/
theorem lemma_2_1 :
    IsGreatest (f '' Set.Ioi 0) (f x0) ∧ K = f x0 ∧ K = L x0 ∧
    x0 ∈ Set.Icc (0.791224 : ℝ) 0.791229 ∧
    K ∈ Set.Icc (0.198607 : ℝ) 0.198629 ∧
    Gstar ≤ 0.161538 := by
  obtain ⟨hx, hH⟩ := x0_spec
  have hx0 : 0 < x0 := by linarith [hx.1]
  have hgreat : IsGreatest (f '' Set.Ioi 0) (f x0) :=
    ⟨⟨x0, hx0, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact f_le_f_x0 hy⟩
  have hK : K = f x0 := hgreat.csSup_eq
  have hb := x0_bounds
  refine ⟨hgreat, hK, hK.trans f_x0_eq, ⟨hb.1.le, hb.2.le⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hK, f_x0_eq]
    exact num_L_hi.trans (L_anti_right hx.1.le hb.2.le (by norm_num))
  · rw [hK, f_x0_eq]
    exact (L_anti_right (by norm_num) hb.1.le hx.2).trans num_L_lo
  · rw [Gstar_eq.1]; exact num_Lambda_five_sixths

/-- Lemma 2.3(c). No term vanishes here, so the sum form is faithful. -/
theorem lemma_2_3c (n : ℕ) (hn : 19 ≤ n) :
    n * K - Real.log 2 ≤ ∑ r ∈ Finset.Icc 1 n, L (r * (x0 / n)) := by
  obtain ⟨-, hKf, -, hx0, -, -⟩ := lemma_2_1
  have hn' : (19 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hx0pos : 0 < x0 := by linarith [hx0.1]
  have hx0ne : x0 ≠ 0 := hx0pos.ne'
  have hnne : (n : ℝ) ≠ 0 := hnpos.ne'
  set Δ := x0 / n with hΔdef
  have hΔ : 0 < Δ := div_pos hx0pos hnpos
  have hΔne : Δ ≠ 0 := hΔ.ne'
  have hnΔ : (n : ℝ) * Δ = x0 := by rw [hΔdef]; field_simp
  have hΔsmall : Δ ≤ 0.791229 / 19 := by
    rw [hΔdef, div_le_div_iff₀ hnpos (by norm_num)]
    nlinarith [hx0.2]
  -- `Λ(x₀) = x₀ K`
  have hΛx0 : Λ x0 = x0 * K := by
    rw [hKf]
    unfold f
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hx0ne, mul_one]
  -- the split index `k`: rising for `j < k`, falling for `j ≥ k`
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ⌊1 / (2 * Δ)⌋₊ := ⟨_, rfl⟩
  have hinv : 1 / (2 * Δ) * Δ = 1 / 2 := by field_simp <;> ring
  have hk1 : (k : ℝ) * Δ ≤ 1 / 2 := by
    have h := Nat.floor_le (div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ 2 * Δ))
    rw [← hkdef] at h
    have := mul_le_mul_of_nonneg_right h hΔ.le
    linarith
  have hk2 : 1 / 2 ≤ ((k : ℝ) + 1) * Δ := by
    have h := Nat.lt_floor_add_one (1 / (2 * Δ))
    rw [← hkdef] at h
    have := mul_lt_mul_of_pos_right h hΔ
    linarith
  have hkn : k ≤ n := by
    have h : (k : ℝ) * Δ < (n : ℝ) * Δ := by linarith [hx0.1]
    exact_mod_cast (lt_of_mul_lt_mul_right h hΔ.le).le
  have htop : ((n : ℝ) + 1) * Δ < 1 := by nlinarith [hx0.2]
  have htop' : ((n : ℝ) + 1) * Δ ≤ 5 / 6 := by nlinarith [hx0.2]
  have hR := rising_sum Δ hΔ k hk1
  have hF := falling_sum Δ hΔ k n hk2 htop n hkn le_rfl
  -- integral bookkeeping
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (L_intervalIntegrable 0 ((k : ℝ) * Δ)) (L_intervalIntegrable ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (L_intervalIntegrable 0 (((k : ℝ) + 1) * Δ))
    (L_intervalIntegrable (((k : ℝ) + 1) * Δ) (((n : ℝ) + 1) * Δ))
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (L_intervalIntegrable 0 x0) (L_intervalIntegrable x0 (((n : ℝ) + 1) * Δ))
  have hgap := integral_L_le_log_two (a := (k : ℝ) * Δ) (b := ((k : ℝ) + 1) * Δ) (by linarith)
  have htail : 0 ≤ ∫ u in x0..((n : ℝ) + 1) * Δ, L u :=
    intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (by linarith)
      fun u hu => L_nonneg_mid (by linarith [hu.1, hx0.1]) (hu.2.trans htop')
  have hΛ : Λ x0 = ∫ t in (0 : ℝ)..x0, L t := rfl
  have hxK : x0 * K = Δ * ((n : ℝ) * K) := by rw [← hnΔ]; ring
  -- the sum, reindexed and split at `k`
  have hS : ∑ r ∈ Finset.Icc 1 n, L (r * Δ) = ∑ j ∈ Finset.range n, L (((j + 1 : ℕ) : ℝ) * Δ) :=
    sum_Icc_one_eq_sum_range (fun r : ℕ => L (r * Δ)) n
  rw [hS]
  push_cast
  rw [← Finset.sum_range_add_sum_Ico _ hkn]
  have hmain : Δ * ((n : ℝ) * K - Real.log 2) ≤
      Δ * (∑ j ∈ Finset.range k, L ((j + 1) * Δ) + ∑ j ∈ Finset.Ico k n, L ((j + 1) * Δ)) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left hmain hΔ

/-! ### Lemma 2.4 (grid lemma) -/

/-- `|2 sin π(y - n)| = |2 sin πy|` for integer `n`. -/
theorem abs_two_sin_sub_int (y : ℝ) (n : ℤ) :
    |2 * Real.sin (π * (y - n))| = |2 * Real.sin (π * y)| := by
  rw [show π * (y - n) = π * y - n * π by ring, Real.sin_sub, Real.sin_int_mul_pi, mul_zero,
    sub_zero, abs_mul, abs_mul, abs_mul, abs_cos_int_mul_pi, mul_one]

/-- Jordan: `2t ≤ sin πt` on `[0, 1/2]`. -/
theorem two_mul_le_sin_pi {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 2 * t ≤ Real.sin (π * t) := by
  have hπ := Real.pi_pos
  have hπne : π ≠ 0 := hπ.ne'
  have h := Real.mul_le_sin (mul_nonneg hπ.le h0) (by nlinarith [mul_le_mul_of_nonneg_left h1 hπ.le])
  have e : 2 / π * (π * t) = 2 * t := by field_simp <;> ring
  rwa [e] at h

/-- `|2 sin πz| ≤ |2 sin πr|` for `0 ≤ z ≤ r ≤ 1/2`. -/
theorem abs_two_sin_mono_left {z r : ℝ} (h0 : 0 ≤ z) (hzr : z ≤ r) (hr : r ≤ 1 / 2) :
    |2 * Real.sin (π * z)| ≤ |2 * Real.sin (π * r)| := by
  have hπ := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left hzr hπ.le
  have h2 := mul_le_mul_of_nonneg_left hr hπ.le
  have hz0 : 0 ≤ Real.sin (π * z) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le h0) (by linarith)
  have hle : Real.sin (π * z) ≤ Real.sin (π * r) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by linarith) h1
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.sin (π * z) by linarith),
    abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.sin (π * r) by linarith)]
  linarith

/-- `|2 sin πz| ≤ |2 sin πr|` for `1/2 ≤ r ≤ z ≤ 1`. -/
theorem abs_two_sin_mono_right {z r : ℝ} (hr : 1 / 2 ≤ r) (hrz : r ≤ z) (hz : z ≤ 1) :
    |2 * Real.sin (π * z)| ≤ |2 * Real.sin (π * r)| := by
  have e : ∀ x : ℝ, Real.sin (π * x) = Real.sin (π * (1 - x)) := fun x => by
    rw [show π * (1 - x) = π - π * x by ring, Real.sin_pi_sub]
  rw [e z, e r]
  exact abs_two_sin_mono_left (by linarith) (by linarith) (by linarith)

/-- The grid product for `s < 1/q`. -/
theorem grid_prod_bound_aux (q : ℕ) (hq : 3 ≤ q) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1 / q) :
    (∏ k ∈ Finset.Ico 2 q, |2 * Real.sin (π * (s + ((k : ℝ) - 1) / q))|) * max s (1 / q - s) ≤
      π * q / 8 := by
  have hπ := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := hq0.ne'
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 1 / q - s := ⟨_, rfl⟩
  rw [← htdef]
  have ht0 : 0 < t := by rw [htdef]; linarith
  have hsq : s * q < 1 := by rw [lt_div_iff₀ hq0] at hs1; linarith
  have htq : t * q = 1 - s * q := by rw [htdef, sub_mul, one_div_mul_cancel hqne]
  have hs_half : s ≤ 1 / 2 := by
    have : 1 / (q : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq3
    linarith
  have ht_half : t ≤ 1 / 2 := by
    have : 1 / (q : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq3
    rw [htdef]; linarith
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun k : ℕ => |2 * Real.sin (π * (s + ((k : ℝ) - 1) / q))| :=
    ⟨_, rfl⟩
  have hPg : (∏ k ∈ Finset.Ico 2 q, |2 * Real.sin (π * (s + ((k : ℝ) - 1) / q))|) =
      ∏ k ∈ Finset.Ico 2 q, g k := by rw [hg]
  rw [hPg]
  -- the full product is `|2 sin πqs|`
  have hfull : ∏ k ∈ Finset.Ico 1 (q + 1), g k = |2 * Real.sin (π * (q * s))| := by
    rw [Finset.prod_Ico_eq_prod_range, show q + 1 - 1 = q by omega,
      ← prod_two_sin q (by omega) s]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hg]
    push_cast
    ring_nf
  have hsplit : ∏ k ∈ Finset.Ico 1 (q + 1), g k = g 1 * (∏ k ∈ Finset.Ico 2 q, g k) * g q := by
    rw [Finset.prod_eq_prod_Ico_succ_bot (show 1 < q + 1 by omega),
      show (1 + 1 : ℕ) = 2 from rfl, Finset.prod_Ico_succ_top (show 2 ≤ q by omega)]
    ring
  -- the factors next to the integer
  have hg1 : 4 * s ≤ g 1 := by
    rw [hg]
    simp only [Nat.cast_one, sub_self, zero_div, add_zero]
    have hj := two_mul_le_sin_pi hs0.le hs_half
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.sin (π * s) by linarith)]
    linarith
  have hgq : 4 * t ≤ g q := by
    rw [hg]
    try simp only []
    have e : π * (s + ((q : ℝ) - 1) / q) = π - π * t := by rw [htdef]; field_simp <;> ring
    have hj := two_mul_le_sin_pi ht0.le ht_half
    rw [e, Real.sin_pi_sub, abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.sin (π * t) by linarith)]
    linarith
  -- `|2 sin πqs| ≤ 2πq min(s, t)`
  have hqs : |2 * Real.sin (π * (q * s))| ≤ 2 * π * q * min s t := by
    rw [abs_mul, abs_two]
    have h1 := Real.abs_sin_le_abs (x := π * (q * s))
    have h2 : Real.sin (π * (q * s)) = Real.sin (π * (q * t)) := by
      rw [show π * (q * t) = π - π * (q * s) by rw [mul_comm (q : ℝ) t, htq]; ring,
        Real.sin_pi_sub]
    have h3 := Real.abs_sin_le_abs (x := π * (q * t))
    rw [abs_of_nonneg (show 0 ≤ π * (q * s) by positivity)] at h1
    rw [abs_of_nonneg (show 0 ≤ π * (q * t) by positivity)] at h3
    have hm : min s t * (2 * π * q) = min (s * (2 * π * q)) (t * (2 * π * q)) :=
      min_mul_of_nonneg _ _ (by positivity)
    rw [show 2 * π * q * min s t = min s t * (2 * π * q) by ring, hm, le_min_iff]
    constructor
    · nlinarith
    · rw [h2]; nlinarith
  -- combine
  have hP0 : 0 ≤ ∏ k ∈ Finset.Ico 2 q, g k :=
    Finset.prod_nonneg fun k _ => by rw [hg]; exact abs_nonneg _
  have hge : 4 * s * (∏ k ∈ Finset.Ico 2 q, g k) * (4 * t) ≤
      g 1 * (∏ k ∈ Finset.Ico 2 q, g k) * g q :=
    mul_le_mul (mul_le_mul_of_nonneg_right hg1 hP0) hgq (by positivity)
      (mul_nonneg (by linarith) hP0)
  rw [← hsplit, hfull] at hge
  have hmm : min s t * max s t * (∏ k ∈ Finset.Ico 2 q, g k) =
      s * t * ∏ k ∈ Finset.Ico 2 q, g k := by rw [min_mul_max]
  have key : min s t * (16 * (max s t * ∏ k ∈ Finset.Ico 2 q, g k)) ≤ min s t * (2 * π * q) := by
    linarith [hge, hqs, hmm]
  have := le_of_mul_le_mul_left key (lt_min hs0 ht0)
  nlinarith

/-- The grid product: `(∏_{k=2}^{q-1} |2 sin π r_k|) · max(s, 1/q - s) ≤ π q/8`
for `r_k = s + (k-1)/q`, `0 < s ≤ 1/q`. The endpoint `s = 1/q` (where a grid
point is an integer) follows by continuity. -/
theorem grid_prod_bound (q : ℕ) (hq : 3 ≤ q) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1 / q) :
    (∏ k ∈ Finset.Ico 2 q, |2 * Real.sin (π * (s + ((k : ℝ) - 1) / q))|) * max s (1 / q - s) ≤
      π * q / 8 := by
  rcases hs1.lt_or_eq with h | h
  · exact grid_prod_bound_aux q hq s hs0 h
  · have hcont : Continuous fun x : ℝ =>
        (∏ k ∈ Finset.Ico 2 q, |2 * Real.sin (π * (x + ((k : ℝ) - 1) / q))|) * max x (1 / q - x) :=
      (continuous_finset_prod _ fun k _ => by fun_prop).mul
        (continuous_id.max (continuous_const.sub continuous_id))
    have hlim := (hcont.tendsto s).mono_left (nhdsWithin_le_nhds (s := Set.Iio s))
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT hs0] with x hx
    exact grid_prod_bound_aux q hq x hx.1 (by rw [← h]; exact hx.2)

/-- The grid lemma in normalized position: `y₀ ∈ [s - 1/q, s)` is the point in the
cell around `0`, and `z k ∈ [r_k, r_{k+1})`, `r_k = s + (k-1)/q`, for `1 ≤ k < q`. -/
theorem grid_core (q : ℕ) (hq : 3 ≤ q) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1 / q)
    (y0 : ℝ) (hy0 : s - 1 / q ≤ y0 ∧ y0 < s) (z : ℕ → ℝ)
    (hz : ∀ k ∈ Finset.Ico 1 q, s + ((k : ℝ) - 1) / q ≤ z k ∧ z k < s + (k : ℝ) / q) :
    |2 * Real.sin (π * y0)| * ∏ k ∈ Finset.Ico 1 q, |2 * Real.sin (π * z k)| ≤ q * π ^ 2 / 2 := by
  have hπ := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := hq0.ne'
  have hs_third : s ≤ 1 / 3 := hs1.trans (one_div_le_one_div_of_le (by norm_num) hq3)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun k : ℕ => |2 * Real.sin (π * (s + ((k : ℝ) - 1) / q))| :=
    ⟨_, rfl⟩
  have hgnn : ∀ k, 0 ≤ g k := fun k => by rw [hg]; exact abs_nonneg _
  -- the factor at the cell around `0`
  have hm : |y0| ≤ max s (1 / q - s) := by
    rw [abs_le]; constructor
    · linarith [le_max_right s (1 / q - s), hy0.1]
    · linarith [le_max_left s (1 / q - s), hy0.2]
  have h0 : |2 * Real.sin (π * y0)| ≤ 2 * π * max s (1 / q - s) := by
    rw [abs_mul, abs_two]
    have := Real.abs_sin_le_abs (x := π * y0)
    rw [abs_mul, abs_of_pos hπ] at this
    nlinarith
  -- the split index: the cell containing `1/2`
  obtain ⟨h, hhdef⟩ : ∃ h : ℕ, h = ⌊(1 / 2 - s) * q⌋₊ + 1 := ⟨_, rfl⟩
  have hfl0 : 0 ≤ (1 / 2 - s) * q := by nlinarith
  have hh1 : 1 ≤ h := by omega
  have hhq : h < q := by
    have hlt : (1 / 2 - s) * q < (q : ℝ) - 1 := by nlinarith
    have : ⌊(1 / 2 - s) * q⌋₊ < q - 1 := by
      rw [Nat.floor_lt hfl0]
      push_cast [Nat.cast_sub (show 1 ≤ q by omega)]
      linarith
    omega
  have hrise : ∀ k ∈ Finset.Ico 1 h, s + (k : ℝ) / q ≤ 1 / 2 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk' : k ≤ ⌊(1 / 2 - s) * q⌋₊ := by omega
    rw [Nat.le_floor_iff hfl0] at hk'
    have : s + (k : ℝ) / q = (s * q + k) / q := by field_simp
    rw [this, div_le_iff₀ hq0]
    nlinarith
  have hfall : ∀ k ∈ Finset.Ico (h + 1) q, 1 / 2 < s + ((k : ℝ) - 1) / q := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hlt := Nat.lt_floor_add_one ((1 / 2 - s) * q)
    have hk1 : ((⌊(1 / 2 - s) * q⌋₊ : ℕ) : ℝ) + 1 ≤ (k : ℝ) - 1 := by
      have : ⌊(1 / 2 - s) * q⌋₊ + 1 + 1 ≤ k := by omega
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this
      linarith
    have : s + ((k : ℝ) - 1) / q = (s * q + ((k : ℝ) - 1)) / q := by field_simp
    rw [this, lt_div_iff₀ hq0]
    nlinarith
  -- termwise bounds
  have hz_pos : ∀ k ∈ Finset.Ico 1 q, 0 < s + ((k : ℝ) - 1) / q := by
    intro k hk
    have : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have : 0 ≤ ((k : ℝ) - 1) / q := div_nonneg (by linarith) hq0.le
    linarith
  have hz_top : ∀ k ∈ Finset.Ico 1 q, s + (k : ℝ) / q ≤ 1 := by
    intro k hk
    have : (k : ℝ) ≤ q - 1 := by
      have := (Finset.mem_Ico.mp hk).2
      have : k + 1 ≤ q := this
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this
      linarith
    have : (k : ℝ) / q ≤ (q - 1) / q := div_le_div_of_nonneg_right this hq0.le
    have : ((q : ℝ) - 1) / q = 1 - 1 / q := by field_simp
    linarith
  -- product split at `h`
  have hsplit : ∏ k ∈ Finset.Ico 1 q, |2 * Real.sin (π * z k)| =
      (∏ k ∈ Finset.Ico 1 h, |2 * Real.sin (π * z k)|) * |2 * Real.sin (π * z h)| *
        ∏ k ∈ Finset.Ico (h + 1) q, |2 * Real.sin (π * z k)| := by
    rw [← Finset.prod_Ico_consecutive _ hh1 hhq.le, Finset.prod_eq_prod_Ico_succ_bot hhq]
    ring
  have hA : ∏ k ∈ Finset.Ico 1 h, |2 * Real.sin (π * z k)| ≤ ∏ k ∈ Finset.Ico 2 (h + 1), g k := by
    rw [show ∏ k ∈ Finset.Ico 2 (h + 1), g k = ∏ k ∈ Finset.Ico 1 h, g (1 + k) by
      rw [Finset.prod_Ico_add g 1 h 1]]
    apply Finset.prod_le_prod (fun k _ => abs_nonneg _)
    intro k hk
    have hkq : k ∈ Finset.Ico 1 q := by
      rw [Finset.mem_Ico] at hk ⊢; omega
    obtain ⟨hz1, hz2⟩ := hz k hkq
    rw [hg]
    try simp only []
    rw [show s + (((1 + k : ℕ) : ℝ) - 1) / q = s + (k : ℝ) / q by push_cast; ring]
    exact abs_two_sin_mono_left (by linarith [hz_pos k hkq]) hz2.le (hrise k hk)
  have hB : ∏ k ∈ Finset.Ico (h + 1) q, |2 * Real.sin (π * z k)| ≤
      ∏ k ∈ Finset.Ico (h + 1) q, g k := by
    apply Finset.prod_le_prod (fun k _ => abs_nonneg _)
    intro k hk
    have hkq : k ∈ Finset.Ico 1 q := by
      rw [Finset.mem_Ico] at hk ⊢; omega
    obtain ⟨hz1, hz2⟩ := hz k hkq
    rw [hg]
    exact abs_two_sin_mono_right (hfall k hk).le hz1 (by linarith [hz_top k hkq])
  have hC : |2 * Real.sin (π * z h)| ≤ 2 := by
    rw [abs_mul, abs_two]; linarith [Real.abs_sin_le_one (π * z h)]
  have hprod : ∏ k ∈ Finset.Ico 1 q, |2 * Real.sin (π * z k)| ≤
      2 * ∏ k ∈ Finset.Ico 2 q, g k := by
    rw [hsplit, ← Finset.prod_Ico_consecutive g (show 2 ≤ h + 1 by omega) (show h + 1 ≤ q by omega)]
    have hA0 := Finset.prod_nonneg fun k (_ : k ∈ Finset.Ico 1 h) => abs_nonneg (2 * Real.sin (π * z k))
    have hB0 := Finset.prod_nonneg fun k (_ : k ∈ Finset.Ico (h + 1) q) =>
      abs_nonneg (2 * Real.sin (π * z k))
    have hG2 := Finset.prod_nonneg fun k (_ : k ∈ Finset.Ico 2 (h + 1)) => hgnn k
    have hG3 := Finset.prod_nonneg fun k (_ : k ∈ Finset.Ico (h + 1) q) => hgnn k
    have s1 := mul_le_mul hA hC (abs_nonneg _) hG2
    have s2 := mul_le_mul s1 hB hB0 (mul_nonneg hG2 (by norm_num))
    linarith
  -- assemble
  have hgrid := grid_prod_bound q hq s hs0 hs1
  have hPg : (∏ k ∈ Finset.Ico 2 q, |2 * Real.sin (π * (s + ((k : ℝ) - 1) / q))|) =
      ∏ k ∈ Finset.Ico 2 q, g k := by rw [hg]
  rw [hPg] at hgrid
  have hP0 := Finset.prod_nonneg fun k (_ : k ∈ Finset.Ico 2 q) => hgnn k
  have hmax0 : 0 ≤ max s (1 / q - s) := le_max_of_le_left hs0.le
  calc |2 * Real.sin (π * y0)| * ∏ k ∈ Finset.Ico 1 q, |2 * Real.sin (π * z k)|
      ≤ (2 * π * max s (1 / q - s)) * (2 * ∏ k ∈ Finset.Ico 2 q, g k) :=
        mul_le_mul h0 hprod (Finset.prod_nonneg fun k _ => abs_nonneg _)
          (mul_nonneg (by positivity) hmax0)
    _ = 4 * π * ((∏ k ∈ Finset.Ico 2 q, g k) * max s (1 / q - s)) := by ring
    _ ≤ 4 * π * (π * q / 8) := mul_le_mul_of_nonneg_left hgrid (by positivity)
    _ = q * π ^ 2 / 2 := by ring

/-- Lemma 2.4 (grid lemma), product form. -/
theorem lemma_2_4 (q : ℕ) (hq : 3 ≤ q) (a : ℝ) (y : ℕ → ℝ)
    (hy : ∀ j < q, a + j / q ≤ y j ∧ y j < a + (j + 1) / q) :
    ∏ j ∈ Finset.range q, |2 * Real.sin (π * y j)| ≤ q * π ^ 2 / 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqne : (q : ℝ) ≠ 0 := hq0.ne'
  -- shift by `n = ⌈a⌉` so that `a' = a - n ∈ (-1, 0]`
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌈a⌉ := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = a - n := ⟨_, rfl⟩
  have ha'0 : a' ≤ 0 := by rw [ha', hn]; linarith [Int.le_ceil a]
  have ha'1 : -1 < a' := by rw [ha', hn]; linarith [Int.ceil_lt_add_one a]
  have hshift : ∀ j, |2 * Real.sin (π * y j)| = |2 * Real.sin (π * (y j - n))| :=
    fun j => (abs_two_sin_sub_int (y j) n).symm
  -- the cell `j₀` containing `0`
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, j0 = ⌊-a' * q⌋₊ := ⟨_, rfl⟩
  have hfl0 : 0 ≤ -a' * q := by nlinarith
  have hj0le : (j0 : ℝ) ≤ -a' * q := by rw [hj0]; exact Nat.floor_le hfl0
  have hj0lt : -a' * q < (j0 : ℝ) + 1 := by rw [hj0]; exact Nat.lt_floor_add_one _
  have hj0q : j0 < q := by
    have : (j0 : ℝ) < q := by nlinarith
    exact_mod_cast this
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = a' + ((j0 : ℝ) + 1) / q := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    have : -a' < ((j0 : ℝ) + 1) / q := by rw [lt_div_iff₀ hq0]; linarith
    linarith
  have hs1 : s ≤ 1 / q := by
    rw [hs]
    have : (j0 : ℝ) / q ≤ -a' := by rw [div_le_iff₀ hq0]; linarith
    have : ((j0 : ℝ) + 1) / q = (j0 : ℝ) / q + 1 / q := by ring
    linarith
  -- the rotation `k ↦ j₀ + k (mod q)`
  obtain ⟨σ', hσ⟩ : ∃ σ' : ℕ → ℕ, σ' = fun k => if j0 + k < q then j0 + k else j0 + k - q :=
    ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℕ, τ = fun j : ℕ => if j0 ≤ j then j - j0 else j + q - j0 := ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ → ℝ, z = fun k : ℕ =>
      (y (σ' k) - n) + (if j0 + k < q then 0 else 1) := ⟨_, rfl⟩
  have hrot : ∏ j ∈ Finset.range q, |2 * Real.sin (π * (y j - n))| =
      ∏ k ∈ Finset.range q, |2 * Real.sin (π * z k)| := by
    apply Finset.prod_nbij' τ σ'
    · intro j hj; rw [Finset.mem_range] at hj ⊢; rw [hτ]; try simp only []; split_ifs <;> omega
    · intro k hk; rw [Finset.mem_range] at hk ⊢; rw [hσ]; try simp only []; split_ifs <;> omega
    · intro j hj; rw [Finset.mem_range] at hj; rw [hτ, hσ]; try simp only []; split_ifs <;> omega
    · intro k hk; rw [Finset.mem_range] at hk; rw [hτ, hσ]; try simp only []; split_ifs <;> omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have hσ_τ : σ' (τ j) = j := by rw [hτ, hσ]; try simp only []; split_ifs <;> omega
      rw [hzdef]
      try simp only []
      rw [hσ_τ]
      split_ifs
      · rw [add_zero]
      · have e := abs_two_sin_sub_int (y j - n) (-1)
        rw [show y j - n + 1 = (y j - n) - ((-1 : ℤ) : ℝ) by push_cast; ring, e]
  -- membership of the rotated points
  have hz0 : s - 1 / q ≤ z 0 ∧ z 0 < s := by
    have h := hy j0 hj0q
    rw [hzdef, hσ]
    simp only [add_zero, if_pos hj0q]
    rw [hs, ha']
    constructor
    · have : a - n + ((j0 : ℝ) + 1) / q - 1 / q = a + (j0 : ℝ) / q - n := by ring
      linarith [h.1]
    · have : a + ((j0 : ℝ) + 1) / q - n = a - n + ((j0 : ℝ) + 1) / q := by ring
      linarith [h.2]
  have hzk : ∀ k ∈ Finset.Ico 1 q, s + ((k : ℝ) - 1) / q ≤ z k ∧ z k < s + (k : ℝ) / q := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [hzdef, hσ]
    try simp only []
    by_cases hw : j0 + k < q
    · rw [if_pos hw, if_pos hw, add_zero]
      have h := hy (j0 + k) hw
      push_cast at h
      rw [hs, ha']
      constructor
      · have : a - n + ((j0 : ℝ) + 1) / q + ((k : ℝ) - 1) / q = a + ((j0 : ℝ) + k) / q - n := by ring
        linarith [h.1]
      · have : a - n + ((j0 : ℝ) + 1) / q + (k : ℝ) / q = a + ((j0 : ℝ) + k + 1) / q - n := by ring
        linarith [h.2]
    · rw [if_neg hw, if_neg hw]
      have hjq : j0 + k - q < q := by omega
      have h := hy (j0 + k - q) hjq
      have hc : ((j0 + k - q : ℕ) : ℝ) = (j0 : ℝ) + k - q := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc] at h
      rw [hs, ha']
      have e1 : ((j0 : ℝ) + k - q) / q = ((j0 : ℝ) + k) / q - 1 := by
        rw [sub_div, div_self hqne]
      have e2 : ((j0 : ℝ) + k - q + 1) / q = ((j0 : ℝ) + k + 1) / q - 1 := by
        rw [show (j0 : ℝ) + k - q + 1 = ((j0 : ℝ) + k + 1) - q by ring, sub_div, div_self hqne]
      rw [e1] at h
      rw [e2] at h
      constructor
      · have : a - n + ((j0 : ℝ) + 1) / q + ((k : ℝ) - 1) / q = a + ((j0 : ℝ) + k) / q - n := by ring
        linarith [h.1]
      · have : a - n + ((j0 : ℝ) + 1) / q + (k : ℝ) / q = a + ((j0 : ℝ) + k + 1) / q - n := by ring
        linarith [h.2]
  -- conclude
  rw [Finset.prod_congr rfl fun j _ => hshift j, hrot, Finset.range_eq_Ico,
    Finset.prod_eq_prod_Ico_succ_bot (show 0 < q by omega), show (0 + 1 : ℕ) = 1 from rfl]
  exact grid_core q hq s hs0 hs1 (z 0) hz0 z hzk


/-! ### Lemma 2.5 (perturbation lemma) -/

/-- `‖·‖` is 1-Lipschitz (upper bound). -/
theorem dnear_add_le (z δ : ℝ) : dnear (z + δ) ≤ dnear z + |δ| := by
  unfold dnear
  calc |z + δ - round (z + δ)| ≤ |z + δ - round z| := round_le _ _
    _ = |(z - round z) + δ| := by ring_nf
    _ ≤ |z - round z| + |δ| := abs_add _ _

/-- `‖·‖` is 1-Lipschitz (lower bound). -/
theorem le_dnear_add (z δ : ℝ) : dnear z - |δ| ≤ dnear (z + δ) := by
  unfold dnear
  have h1 : |z - round z| ≤ |z - round (z + δ)| := round_le _ _
  have h2 : |z - round (z + δ)| ≤ |z + δ - round (z + δ)| + |δ| := by
    calc |z - round (z + δ)| = |(z + δ - round (z + δ)) + (-δ)| := by ring_nf
      _ ≤ |z + δ - round (z + δ)| + |-δ| := abs_add _ _
      _ = |z + δ - round (z + δ)| + |δ| := by rw [abs_neg]
  linarith

/-- A factor away from the integers moves by at most a factor `exp(η/(D - η))`. -/
theorem perturb_factor {z δ η D : ℝ} (hD : η < D) (hDz : D ≤ dnear z) (hδ : |δ| ≤ η) :
    |2 * Real.sin (π * (z + δ))| ≤ |2 * Real.sin (π * z)| * Real.exp (η / (D - η)) := by
  have hDη : 0 < D - η := by linarith
  have hη0 : 0 ≤ η := (abs_nonneg δ).trans hδ
  have hseg : ∀ t ∈ Set.uIcc z (z + δ), D - η ≤ dnear t := by
    intro t ht
    have h1 : |t - z| ≤ |z + δ - z| := Set.abs_sub_left_of_mem_uIcc ht
    rw [show z + δ - z = δ by ring] at h1
    have h2 := le_dnear_add z (t - z)
    rw [show z + (t - z) = t by ring] at h2
    linarith
  have hderiv : ∀ t ∈ Set.uIcc z (z + δ),
      HasDerivWithinAt L (π * Real.cot (π * t)) (Set.uIcc z (z + δ)) t :=
    fun t ht => (L_deriv_bound t (lt_of_lt_of_le hDη (hseg t ht)).ne').1.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.uIcc z (z + δ), ‖π * Real.cot (π * t)‖ ≤ 1 / (D - η) := by
    intro t ht
    have hpos := lt_of_lt_of_le hDη (hseg t ht)
    have := (L_deriv_bound t hpos.ne').2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
    calc π * |Real.cot (π * t)| ≤ 1 / dnear t := this
      _ ≤ 1 / (D - η) := one_div_le_one_div_of_le hDη (hseg t ht)
  have hmvt := (convex_uIcc z (z + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show z + δ - z = δ by ring] at hmvt
  have hL : L (z + δ) ≤ L z + η / (D - η) := by
    have h0 := le_abs_self (L (z + δ) - L z)
    have h3 : 1 / (D - η) * |δ| ≤ η / (D - η) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hδ hDη.le
    linarith
  have hpos : 0 < |2 * Real.sin (π * (z + δ))| := by
    have h := (two_sin_bounds (z + δ)).1
    have := lt_of_lt_of_le hDη (hseg (z + δ) Set.right_mem_uIcc)
    linarith
  have hpos0 : 0 < |2 * Real.sin (π * z)| := by
    have h := (two_sin_bounds z).1
    linarith
  calc |2 * Real.sin (π * (z + δ))| = Real.exp (L (z + δ)) := by
        unfold L; rw [Real.exp_log hpos]
    _ ≤ Real.exp (L z + η / (D - η)) := Real.exp_le_exp.mpr hL
    _ = |2 * Real.sin (π * z)| * Real.exp (η / (D - η)) := by
        rw [Real.exp_add]; unfold L; rw [Real.exp_log hpos0]

/-- `sin π(d+η) ≤ sin πd · (1 + η/d)` for `0 < d ≤ 1/2`, `η ≥ 0`. -/
theorem sin_add_le_mul {d η : ℝ} (hd : 0 < d) (hη : 0 ≤ η) (hsmall : d ≤ 1 / 2) :
    Real.sin (π * (d + η)) ≤ Real.sin (π * d) * (1 + η / d) := by
  have hπ := Real.pi_pos
  have hdne : d ≠ 0 := hd.ne'
  rw [mul_add, Real.sin_add]
  have hc : 0 ≤ Real.cos (π * d) := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hs : 0 ≤ Real.sin (π * d) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  have h1 : Real.cos (π * η) ≤ 1 := Real.cos_le_one _
  have h2 : Real.sin (π * η) ≤ π * η := Real.sin_le (by positivity)
  have h3 : π * d * Real.cos (π * d) ≤ Real.sin (π * d) :=
    x_mul_cos_le_sin (by positivity) (by nlinarith)
  have h4 : Real.cos (π * d) * (π * η) ≤ Real.sin (π * d) * (η / d) := by
    rw [show Real.cos (π * d) * (π * η) = (π * d * Real.cos (π * d)) * (η / d) by
      field_simp <;> ring]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 := mul_le_mul_of_nonneg_left h1 hs
  have h6 := mul_le_mul_of_nonneg_left h2 hc
  nlinarith [h4, h5, h6]

/-- The factor nearest to an integer: `|2 sin π(z+δ)| ≤ 2 sin π(‖z‖ + η)`. -/
theorem perturb_near {z δ η : ℝ} (hδ : |δ| ≤ η) (hsmall : dnear z + η ≤ 1 / 2) :
    |2 * Real.sin (π * (z + δ))| ≤ 2 * Real.sin (π * (dnear z + η)) := by
  have hπ := Real.pi_pos
  have h1 := dnear_add_le z δ
  have h2 : 0 ≤ dnear (z + δ) := abs_nonneg _
  rw [abs_mul, abs_two, abs_sin_pi]
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π * dnear (z + δ))
    (y := π * (dnear z + η)) (by nlinarith) (by nlinarith) (by nlinarith)
  linarith

/-- The degenerate grid: if `z_{j₀} = j₀/q + x` is an integer, the other factors
multiply to at most `q` (a limit of `sin πqε / sin πε`). -/
theorem grid_erase_le (q : ℕ) (hq : 2 ≤ q) (x : ℝ) (j0 : ℕ) (hj0 : j0 < q) (n : ℤ)
    (hn : (j0 : ℝ) / q + x = n) :
    ∏ j ∈ (Finset.range q).erase j0, |2 * Real.sin (π * (j / q + x))| ≤ q := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d6
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ,
      F = fun y : ℝ => ∏ j ∈ (Finset.range q).erase j0, |2 * Real.sin (π * ((j : ℝ) / q + y))| :=
    ⟨_, rfl⟩
  have hFc : Continuous F := by
    rw [hF]; exact continuous_finset_prod _ fun j _ => by fun_prop
  have hqx0 : (q : ℝ) * x = q * n - j0 := by
    have h1 : (j0 : ℝ) / q * q = j0 := div_mul_cancel₀ _ hq0.ne'
    have h2 : ((j0 : ℝ) / q + x) * q = n * q := by rw [hn]
    nlinarith [h1, h2]
  have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → F (x + ε) ≤ q / (1 - (π * ε) ^ 2 / 4) := by
    intro ε hε hε'
    have hall := prod_two_sin q (by omega) (x + ε)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj0)] at hall
    have hFeq : F (x + ε) =
        ∏ j ∈ (Finset.range q).erase j0, |2 * Real.sin (π * ((x + ε) + j / q))| := by
      rw [hF]
      exact Finset.prod_congr rfl fun j _ => by ring_nf
    have hpe0 : 0 < π * ε := by positivity
    have hpe : π * ε < 0.7854 := by nlinarith [mul_lt_mul_of_pos_right hπ4 hε]
    have hsinε : 0 < Real.sin (π * ε) :=
      Real.sin_pos_of_pos_of_lt_pi hpe0 (by nlinarith [Real.pi_gt_three])
    have hj0f : |2 * Real.sin (π * (x + ε + j0 / q))| = 2 * Real.sin (π * ε) := by
      rw [show x + ε + (j0 : ℝ) / q = ε - ((-n : ℤ) : ℝ) by push_cast; linarith [hn],
        abs_two_sin_sub_int, abs_of_pos (show (0 : ℝ) < 2 * Real.sin (π * ε) by linarith)]
    have hfull : |2 * Real.sin (π * (q * (x + ε)))| ≤ 2 * (π * (q * ε)) := by
      have hqx : (q : ℝ) * (x + ε) = q * ε - (((j0 : ℤ) - q * n : ℤ) : ℝ) := by
        push_cast; linarith [hqx0]
      rw [hqx, abs_two_sin_sub_int, abs_mul, abs_two]
      have := Real.abs_sin_le_abs (x := π * (q * ε))
      rw [abs_of_pos (show (0 : ℝ) < π * (q * ε) by positivity)] at this
      linarith
    rw [hj0f, ← hFeq] at hall
    have key : 2 * Real.sin (π * ε) * F (x + ε) ≤ 2 * (π * (q * ε)) := by rw [hall]; exact hfull
    have hFε0 : 0 ≤ F (x + ε) := by
      rw [hF]; exact Finset.prod_nonneg fun j _ => abs_nonneg _
    have hsin := Real.sin_gt_sub_cube hpe0 (by linarith)
    have hw : 0 < 1 - (π * ε) ^ 2 / 4 := by nlinarith
    rw [le_div_iff₀ hw]
    have h5 := mul_le_mul_of_nonneg_right hsin.le hFε0
    have h6 : π * ε * ((1 - (π * ε) ^ 2 / 4) * F (x + ε)) ≤ π * ε * q := by nlinarith [h5, key]
    have := le_of_mul_le_mul_left h6 (by positivity)
    linarith
  have hlimF : Filter.Tendsto (fun ε => F (x + ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F x)) := by
    have : Filter.Tendsto (fun ε => F (x + ε)) (nhds 0) (nhds (F (x + 0))) :=
      (hFc.comp (continuous_const.add continuous_id)).tendsto 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlimG : Filter.Tendsto (fun ε : ℝ => (q : ℝ) / (1 - (π * ε) ^ 2 / 4))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (q : ℝ)) := by
    have hc : ContinuousAt (fun ε : ℝ => (q : ℝ) / (1 - (π * ε) ^ 2 / 4)) 0 :=
      continuousAt_const.div (by fun_prop) (by norm_num)
    have h0 : (q : ℝ) / (1 - (π * 0) ^ 2 / 4) = (q : ℝ) := by norm_num
    have ht := hc.tendsto
    rw [h0] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hFx : F x = ∏ j ∈ (Finset.range q).erase j0, |2 * Real.sin (π * (j / q + x))| := by
    rw [hF]
  rw [← hFx]
  apply le_of_tendsto_of_tendsto hlimF hlimG
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hε
  exact hbound ε hε.1 hε.2

/-- The error sum: with distinct nonzero labels `m_j`, `|m_j| ≤ ⌈q/2⌉`,
`Σ η/(|θ + m_j|/q - η) ≤ η q e_q`. Labels on the side of `θ` get `1/(k - 1/4)`,
those on the other side `1/(k - 3/4)`. -/
theorem error_sum_le (q : ℕ) (hq : 2 ≤ q) (θ : ℝ) (hθ : |θ| ≤ 1 / 2) (η : ℝ) (hη : 0 ≤ η)
    (hη' : η * q ≤ 1 / 4) (S : Finset ℕ) (m : ℕ → ℤ)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, m i = m j → i = j)
    (hm0 : ∀ j ∈ S, m j ≠ 0) (hmK : ∀ j ∈ S, (m j).natAbs ≤ (q + 1) / 2) :
    ∑ j ∈ S, η / (|θ + m j| / q - η) ≤ η * q * eq_ q := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqne : (q : ℝ) ≠ 0 := hq0.ne'
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = (q + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℤ → ℝ, g = fun m : ℤ =>
      if (0 ≤ θ ↔ 0 < m) then (q : ℝ) / (|(m : ℝ)| - 1 / 4) else (q : ℝ) / (|(m : ℝ)| - 3 / 4) :=
    ⟨_, rfl⟩
  -- each nonzero label is at least 1 in size
  have habs1 : ∀ k : ℤ, k ≠ 0 → (1 : ℝ) ≤ |(k : ℝ)| := fun k hk => by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  have hg0 : ∀ k : ℤ, k ≠ 0 → 0 ≤ g k := fun k hk => by
    have := habs1 k hk
    rw [hg]; try simp only []
    split_ifs
    · exact div_nonneg hq0.le (by linarith)
    · exact div_nonneg hq0.le (by linarith)
  -- termwise bound
  have hterm : ∀ k : ℤ, k ≠ 0 → η / (|θ + k| / q - η) ≤ η * g k := by
    intro k hk
    have h1 := habs1 k hk
    have hθ' := abs_le.mp hθ
    -- the lower bound `|θ + k| ≥ |k| - c` with the right `c`
    have hlow : ∀ c : ℝ, 1 / 4 ≤ c → c < 1 → |(k : ℝ)| - (c - 1 / 4) ≤ |θ + k| →
        η / (|θ + k| / q - η) ≤ η * ((q : ℝ) / (|(k : ℝ)| - c)) := by
      intro c hc1 hc2 hb
      have hpos : 0 < (|(k : ℝ)| - c) / q := div_pos (by linarith) hq0
      have hle : (|(k : ℝ)| - c) / q ≤ |θ + k| / q - η := by
        have : η ≤ 1 / (4 * q) := by rw [le_div_iff₀ (by positivity)]; linarith
        have e : (|(k : ℝ)| - c) / q = (|(k : ℝ)| - (c - 1 / 4)) / q - 1 / (4 * q) := by
          field_simp <;> ring
        rw [e]
        have := div_le_div_of_nonneg_right hb hq0.le
        linarith
      calc η / (|θ + k| / q - η) ≤ η / ((|(k : ℝ)| - c) / q) :=
            div_le_div_of_nonneg_left hη hpos hle
        _ = η * ((q : ℝ) / (|(k : ℝ)| - c)) := by
            have : |(k : ℝ)| - c ≠ 0 := by linarith
            field_simp
    rw [hg]
    try simp only []
    split_ifs with hs
    · -- same side: `|θ + k| ≥ |k|`
      apply hlow (1 / 4) le_rfl (by norm_num)
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      by_cases h0 : 0 ≤ θ
      · have hkpos : (0 : ℝ) < k := by exact_mod_cast hs.mp h0
        rw [abs_of_pos hkpos, abs_of_pos (show (0 : ℝ) < θ + k by linarith)]; linarith
      · have hkneg : (k : ℝ) < 0 := by
          have : ¬ (0 < k) := fun h => h0 (hs.mpr h)
          have : k < 0 := lt_of_le_of_ne (not_lt.mp this) hk
          exact_mod_cast this
        rw [abs_of_neg hkneg, abs_of_neg (show θ + (k : ℝ) < 0 by linarith)]; linarith
    · -- other side: `|θ + k| ≥ |k| - 1/2`
      apply hlow (3 / 4) (by norm_num) (by norm_num)
      have := abs_add (θ + k) (-θ)
      rw [show θ + (k : ℝ) + -θ = k by ring, abs_neg] at this
      linarith
  -- sum over the labels
  have hstep1 : ∑ j ∈ S, η / (|θ + m j| / q - η) ≤ η * ∑ j ∈ S, g (m j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => hterm (m j) (hm0 j hj)
  obtain ⟨Tp, hTp⟩ : ∃ T : Finset ℤ, T = (Finset.Icc 1 K).image (fun k : ℕ => (k : ℤ)) := ⟨_, rfl⟩
  obtain ⟨Tn, hTn⟩ : ∃ T : Finset ℤ, T = (Finset.Icc 1 K).image (fun k : ℕ => -(k : ℤ)) := ⟨_, rfl⟩
  have himg : S.image m ⊆ Tp ∪ Tn := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    have h0 := hm0 j hj
    have hK' := hmK j hj
    rw [← hK] at hK'
    rw [Finset.mem_union, hTp, hTn, Finset.mem_image, Finset.mem_image]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · right
      refine ⟨(-(m j)).toNat, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · omega
    · left
      refine ⟨(m j).toNat, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · omega
  have hTnz : ∀ y ∈ Tp ∪ Tn, y ≠ 0 := by
    intro y hy
    rw [Finset.mem_union, hTp, hTn, Finset.mem_image, Finset.mem_image] at hy
    rcases hy with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> rw [Finset.mem_Icc] at hk <;> omega
  have hstep2 : ∑ j ∈ S, g (m j) ≤ ∑ y ∈ Tp ∪ Tn, g y := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun y hy _ => hg0 y (hTnz y hy)
  have hdisj : Disjoint Tp Tn := by
    rw [Finset.disjoint_left]
    intro y hp hn
    rw [hTp, Finset.mem_image] at hp
    rw [hTn, Finset.mem_image] at hn
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, hab⟩ := hn
    rw [Finset.mem_Icc] at ha hb
    omega
  have hsumT : ∑ y ∈ Tp ∪ Tn, g y = q * eq_ q := by
    rw [Finset.sum_union hdisj, hTp, hTn,
      Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
      Finset.sum_image (fun a _ b _ h => by simpa using h), ← Finset.sum_add_distrib]
    unfold eq_
    rw [← hK, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hkpos : (0 : ℤ) < k := by exact_mod_cast hk.1
    have hkneg : ¬ ((0 : ℤ) < -(k : ℤ)) := by omega
    have a1 : |((k : ℤ) : ℝ)| = k := by push_cast; exact abs_of_pos (by linarith)
    have a2 : |((-(k : ℤ) : ℤ) : ℝ)| = k := by push_cast; rw [abs_neg]; exact abs_of_pos (by linarith)
    rw [hg]
    try simp only []
    rw [a1, a2]
    by_cases h0 : 0 ≤ θ
    · rw [if_pos (iff_of_true h0 hkpos), if_neg (fun h => hkneg (h.mp h0))]
      ring
    · rw [if_neg (fun h => h0 (h.mpr hkpos)), if_pos (iff_of_false h0 hkneg)]
      ring
  calc ∑ j ∈ S, η / (|θ + m j| / q - η) ≤ η * ∑ j ∈ S, g (m j) := hstep1
    _ ≤ η * ∑ y ∈ Tp ∪ Tn, g y := mul_le_mul_of_nonneg_left hstep2 hη
    _ = η * q * eq_ q := by rw [hsumT]; ring

set_option maxHeartbeats 1000000 in
/-- Lemma 2.5 (perturbation lemma), product form.

Write `z_j = j/q + x`, `θ = qx - round(qx)` and label each `j` by the integer
`m_j = round(qx) + j - q·round(z_j)`, so that `‖z_j‖ = |θ + m_j|/q`. The labels are
distinct, `m_{j₀} = 0` for exactly one `j₀`, and `|m_j| ≤ ⌈q/2⌉`. The factor `j₀` is
handled by `perturb_near` and `sin_add_le_mul`, the others by `perturb_factor` and
`error_sum_le`, and the unperturbed product by (2.2) (or, when `θ = 0`, by
`grid_erase_le`). -/
theorem lemma_2_5 (q : ℕ) (hq : 2 ≤ q) (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1 / (4 * q))
    (x : ℝ) (xs : ℕ → ℝ) (hxs : ∀ j < q, |xs j - x| ≤ η) :
    ∏ j ∈ Finset.range q, |2 * Real.sin (π * (j / q + xs j))| ≤
      Real.exp (Λc (q * η) (q * x) + Eq_ q η) := by
  classical
  have hπ := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqne : (q : ℝ) ≠ 0 := hq0.ne'
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqz : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  have hηq : η * q ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hη'; linarith
  -- labels
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = round ((q : ℝ) * x) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = q * x - R := ⟨_, rfl⟩
  have hθ2 : |θ| ≤ 1 / 2 := by rw [hθ, hR]; exact abs_sub_round _
  have hdu : dnear ((q : ℝ) * x) = |θ| := by unfold dnear; rw [hθ, hR]
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℤ, m = fun j : ℕ => R + j - q * round ((j : ℝ) / q + x) := ⟨_, rfl⟩
  have hqz_e : ∀ j : ℕ, (q : ℝ) * ((j : ℝ) / q + x - round ((j : ℝ) / q + x)) = θ + m j := by
    intro j
    rw [hm, hθ]
    push_cast
    field_simp <;> ring
  have hdz : ∀ j : ℕ, dnear ((j : ℝ) / q + x) = |θ + m j| / q := by
    intro j
    unfold dnear
    rw [← hqz_e j, abs_mul, abs_of_pos hq0]
    exact (mul_div_cancel_left₀ _ hqne).symm
  have hinj : ∀ i ∈ Finset.range q, ∀ j ∈ Finset.range q, m i = m j → i = j := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    rw [hm] at hij
    try simp only [] at hij
    obtain ⟨t, ht⟩ : ∃ t : ℤ,
        t = round ((i : ℝ) / q + x) - round ((j : ℝ) / q + x) := ⟨_, rfl⟩
    have h : (i : ℤ) - j = q * t := by rw [ht]; linarith
    have hi' : (i : ℤ) < q := by exact_mod_cast hi
    have hj' : (j : ℤ) < q := by exact_mod_cast hj
    have hi0 : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    rcases lt_trichotomy t 0 with h0 | h0 | h0
    · nlinarith
    · rw [h0, mul_zero, sub_eq_zero] at h; exact_mod_cast h
    · nlinarith
  obtain ⟨j0, hj0q, hmj0⟩ : ∃ j0 : ℕ, j0 < q ∧ m j0 = 0 := by
    obtain ⟨r, hr⟩ : ∃ r : ℤ, r = (-R) % q := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ hqz.ne'
    have hrq : r < q := by rw [hr]; exact Int.emod_lt_of_pos _ hqz
    have hdiv := Int.emod_add_ediv (-R) q
    rw [← hr] at hdiv
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k = -((-R) / q) := ⟨_, rfl⟩
    have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    have hRk : R + r = q * k := by rw [hk]; linarith
    refine ⟨r.toNat, by omega, ?_⟩
    have hround : round (((r.toNat : ℕ) : ℝ) / q + x) = k := by
      have hcr : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hcast
      have hRk' : (R : ℝ) + r = q * k := by exact_mod_cast hRk
      have hz : ((r.toNat : ℕ) : ℝ) / q + x = k + θ / q := by
        rw [hcr, hθ]
        field_simp
        linarith
      have hsmall : |θ / q| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]; linarith
      have hb := abs_le.mp hsmall
      rw [round_eq, Int.floor_eq_iff, hz]
      constructor <;> linarith [hb.1, hb.2]
    rw [hm]
    try simp only []
    rw [hround, hcast]
    linarith
  have hmK : ∀ j, (m j).natAbs ≤ (q + 1) / 2 := by
    intro j
    have h1 : dnear ((j : ℝ) / q + x) ≤ 1 / 2 := abs_sub_round _
    rw [hdz j, div_le_iff₀ hq0] at h1
    have h2 : |((m j : ℤ) : ℝ)| ≤ |θ + m j| + |θ| := by
      calc |((m j : ℤ) : ℝ)| = |(θ + m j) + (-θ)| := by ring_nf
        _ ≤ |θ + m j| + |-θ| := abs_add _ _
        _ = |θ + m j| + |θ| := by rw [abs_neg]
    have h3 : 2 * |m j| ≤ (q : ℤ) + 1 := by
      have : 2 * |((m j : ℤ) : ℝ)| ≤ q + 1 := by linarith
      rw [← Int.cast_abs] at this
      exact_mod_cast this
    rw [Int.abs_eq_natAbs] at h3
    omega
  -- the nonzero labels are at distance ≥ 1/(2q) > η
  have hgap : ∀ j ∈ (Finset.range q).erase j0, η < dnear ((j : ℝ) / q + x) := by
    intro j hj
    have hj' := Finset.mem_erase.mp hj
    have hm0 : m j ≠ 0 := fun h => hj'.1 (hinj j hj'.2 j0 (Finset.mem_range.mpr hj0q) (by rw [h, hmj0]))
    have h1 : (1 : ℝ) ≤ |((m j : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
    have h2 : |((m j : ℤ) : ℝ)| ≤ |θ + m j| + |θ| := by
      calc |((m j : ℤ) : ℝ)| = |(θ + m j) + (-θ)| := by ring_nf
        _ ≤ |θ + m j| + |-θ| := abs_add _ _
        _ = |θ + m j| + |θ| := by rw [abs_neg]
    rw [hdz j, lt_div_iff₀ hq0]
    linarith
  -- split off the factor `j₀`
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj0q)]
  have hδ : ∀ j, j < q → |xs j - x| ≤ η := hxs
  have hrw : ∀ j : ℕ, (j : ℝ) / q + xs j = ((j : ℝ) / q + x) + (xs j - x) := fun j => by ring
  -- the other factors
  have hothers : ∏ j ∈ (Finset.range q).erase j0, |2 * Real.sin (π * (j / q + xs j))| ≤
      (∏ j ∈ (Finset.range q).erase j0, |2 * Real.sin (π * (j / q + x))|) *
        Real.exp (Eq_ q η) := by
    have hstep : ∏ j ∈ (Finset.range q).erase j0, |2 * Real.sin (π * (j / q + xs j))| ≤
        ∏ j ∈ (Finset.range q).erase j0, (|2 * Real.sin (π * (j / q + x))| *
          Real.exp (η / (dnear ((j : ℝ) / q + x) - η))) := by
      apply Finset.prod_le_prod (fun j _ => abs_nonneg _)
      intro j hj
      rw [hrw j]
      exact perturb_factor (hgap j hj) le_rfl
        (hδ j (Finset.mem_range.mp (Finset.mem_erase.mp hj).2))
    rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hstep
    have hsum : ∑ j ∈ (Finset.range q).erase j0, η / (dnear ((j : ℝ) / q + x) - η) ≤ Eq_ q η := by
      unfold Eq_
      simp only [hdz]
      apply error_sum_le q hq θ hθ2 η hη hηq
      · intro i hi j hj h
        exact hinj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) h
      · intro j hj h
        have hj' := Finset.mem_erase.mp hj
        exact hj'.1 (hinj j hj'.2 j0 (Finset.mem_range.mpr hj0q) (by rw [h, hmj0]))
      · intro j _; exact hmK j
    have hP0 : 0 ≤ ∏ j ∈ (Finset.range q).erase j0, |2 * Real.sin (π * (j / q + x))| :=
      Finset.prod_nonneg fun j _ => abs_nonneg _
    calc _ ≤ _ := hstep
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hP0
  -- the factor `j₀`
  have hd : dnear ((j0 : ℝ) / q + x) = |θ| / q := by rw [hdz j0, hmj0]; simp
  have hdsmall : |θ| / q + η ≤ 1 / 2 := by
    have : |θ| / q ≤ 1 / 4 := by rw [div_le_iff₀ hq0]; linarith
    have : η ≤ 1 / 4 := by nlinarith
    linarith
  have hnear : |2 * Real.sin (π * (j0 / q + xs j0))| ≤ 2 * Real.sin (π * (|θ| / q + η)) := by
    rw [hrw j0, ← hd]
    exact perturb_near (hδ j0 hj0q) (by rw [hd]; exact hdsmall)
  -- the unperturbed product: `P · |2 sin π z_{j₀}| = |2 sin πqx|`
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ,
      P = ∏ j ∈ (Finset.range q).erase j0, |2 * Real.sin (π * (j / q + x))| := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hPdef]; exact Finset.prod_nonneg fun j _ => abs_nonneg _
  rw [← hPdef] at hothers
  have hident : |2 * Real.sin (π * ((j0 : ℝ) / q + x))| * P = |2 * Real.sin (π * (q * x))| := by
    rw [← prod_two_sin q (by omega) x, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj0q),
      hPdef]
    congr 1
    · ring_nf
    · exact Finset.prod_congr rfl fun j _ => by ring_nf
  have hz0 : |2 * Real.sin (π * ((j0 : ℝ) / q + x))| = 2 * Real.sin (π * (|θ| / q)) := by
    rw [abs_mul, abs_two, abs_sin_pi, hd]
  have hE0 : 0 ≤ Real.exp (Eq_ q η) := (Real.exp_pos _).le
  have hA0 : 0 ≤ |2 * Real.sin (π * (j0 / q + xs j0))| := abs_nonneg _
  have hmain : |2 * Real.sin (π * (j0 / q + xs j0))| *
      ∏ j ∈ (Finset.range q).erase j0, |2 * Real.sin (π * (j / q + xs j))| ≤
      2 * Real.sin (π * (|θ| / q + η)) * (P * Real.exp (Eq_ q η)) :=
    mul_le_mul hnear hothers (Finset.prod_nonneg fun j _ => abs_nonneg _)
      (by have := Real.sin_nonneg_of_nonneg_of_le_pi (x := π * (|θ| / q + η)) (by positivity)
            (by nlinarith)
          linarith)
  refine hmain.trans ?_
  rw [Real.exp_add]
  by_cases hθ0 : θ = 0
  · -- degenerate case: `z_{j₀}` is an integer
    have hn : (j0 : ℝ) / q + x = round ((j0 : ℝ) / q + x) := by
      have := hqz_e j0
      rw [hmj0, hθ0] at this
      simp only [Int.cast_zero, add_zero, mul_eq_zero, hqne, false_or] at this
      linarith
    have hPq : P ≤ q := by
      rw [hPdef]; exact grid_erase_le q hq x j0 hj0q _ hn
    have hcond : dnear ((q : ℝ) * x) = 0 := by rw [hdu, hθ0, abs_zero]
    have hΛ : Λc (q * η) (q * x) = Real.log (2 * π * (q * η)) := by
      unfold Λc; rw [if_pos hcond]
    rw [hΛ, hθ0, abs_zero, zero_div, zero_add]
    have hs : 2 * Real.sin (π * η) ≤ 2 * (π * η) := by
      linarith [Real.sin_le (show 0 ≤ π * η by positivity)]
    rcases hη.lt_or_eq with hpos | hzero
    · rw [Real.exp_log (show (0 : ℝ) < 2 * π * (q * η) by positivity)]
      have h1 : 2 * Real.sin (π * η) * (P * Real.exp (Eq_ q η)) ≤
          2 * (π * η) * (q * Real.exp (Eq_ q η)) :=
        mul_le_mul hs (mul_le_mul_of_nonneg_right hPq hE0) (by positivity) (by positivity)
      exact h1.trans (le_of_eq (by ring))
    · rw [← hzero]
      simp only [mul_zero, Real.sin_zero, zero_mul]
      positivity
  · -- `θ ≠ 0`: `Λc = L(qx) + log(1 + qη/|θ|)`
    have hθpos : 0 < |θ| := abs_pos.mpr hθ0
    have hdpos : 0 < |θ| / q := div_pos hθpos hq0
    have hcond : dnear ((q : ℝ) * x) ≠ 0 := by rw [hdu]; exact hθpos.ne'
    have hΛ : Λc (q * η) (q * x) = L (q * x) + Real.log (1 + q * η / |θ|) := by
      unfold Λc; rw [if_neg hcond, hdu]
    have hsinqx : 0 < |2 * Real.sin (π * (q * x))| := by
      have := (two_sin_bounds ((q : ℝ) * x)).1
      rw [hdu] at this
      linarith
    rw [hΛ, Real.exp_add, Real.exp_log (show (0 : ℝ) < 1 + q * η / |θ| by positivity)]
    have hL : Real.exp (L (q * x)) = |2 * Real.sin (π * (q * x))| := by
      unfold L; exact Real.exp_log hsinqx
    rw [hL, ← hident, hz0]
    have hsa := sin_add_le_mul hdpos hη (by linarith)
    have hθne : |θ| ≠ 0 := hθpos.ne'
    have hratio : η / (|θ| / q) = q * η / |θ| := by field_simp <;> ring
    rw [hratio] at hsa
    have hsin0 : 0 ≤ Real.sin (π * (|θ| / q)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    have hPE : 0 ≤ P * Real.exp (Eq_ q η) := mul_nonneg hP0 hE0
    have := mul_le_mul_of_nonneg_right hsa hPE
    nlinarith [this]


end MaxCoeff.Analytic
