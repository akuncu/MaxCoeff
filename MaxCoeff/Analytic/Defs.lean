import Mathlib
/-!
# Definitions for the analytic part (paper §1–§2)

**Status:** this file compiles with Lean v4.15.0 and Mathlib v4.15.0 and is checked by Lean (no `sorry`).

## Note on `Real.log 0 = 0`
The paper uses `L(t) = log |2 sin πt| ∈ [-∞, log 2]`, so a sum of `L`s is `-∞`
as soon as one term vanishes. Mathlib has `Real.log 0 = 0`, so the literal
transcription of an upper bound on such a sum can be *false*: a zero term
becomes `0` instead of `-∞`. Every upper bound below is therefore stated for
the **product** `∏ |2 sin(·)|`, bounded by `exp(…)`. Lower bounds and
statements where no term can vanish are kept as sums.
-/

open Real Polynomial

namespace MaxCoeff.Analytic

/-- `(q;q)_m = ∏_{r=1}^m (1 - q^r)`. -/
noncomputable def qPoch (m : ℕ) : ℤ[X] := ∏ r ∈ Finset.Icc 1 m, (1 - X ^ r)

/-- Degree `D_m = m(m+1)/2`. -/
def D (m : ℕ) : ℕ := m * (m + 1) / 2

/-- `M_m = max_k |a_{m,k}|`, as a function of Mathlib's polynomial. -/
noncomputable def Mpoly (m : ℕ) : ℕ :=
  (Finset.range (D m + 1)).sup fun k => ((qPoch m).coeff k).natAbs

/-- `‖t‖`: distance from `t` to the nearest integer. -/
noncomputable def dnear (t : ℝ) : ℝ := |t - round t|

/-- `L(t) = log |2 sin πt|` (with Mathlib's convention `log 0 = 0`). -/
noncomputable def L (t : ℝ) : ℝ := Real.log |2 * Real.sin (π * t)|

/-- `Λ(x) = ∫_0^x L`. -/
noncomputable def Λ (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, L t

/-- `G* = max Λ`. -/
noncomputable def Gstar : ℝ := sSup (Set.range Λ)

/-- `f(y) = Λ(y)/y`. -/
noncomputable def f (y : ℝ) : ℝ := Λ y / y

/-- `F(U) = ∫_0^U u cot u du`. -/
noncomputable def Fsud (U : ℝ) : ℝ := ∫ u in (0 : ℝ)..U, u * Real.cot u

/-- Sudler's constant `K = sup_{y>0} f(y)`. -/
noncomputable def K : ℝ := sSup (f '' Set.Ioi 0)

/-- `Σ_m(α) = Σ_{r ≤ m} L(rα)` (only used where no term vanishes). -/
noncomputable def Sig (m : ℕ) (α : ℝ) : ℝ := ∑ r ∈ Finset.Icc 1 m, L (r * α)

/-- The Sudler product `∏_{r ≤ m} |2 sin(π r α)| = |P_m(2πα)|`. -/
noncomputable def sudler (m : ℕ) (α : ℝ) : ℝ :=
  ∏ r ∈ Finset.Icc 1 m, |2 * Real.sin (π * r * α)|

/-- `P_m(θ) = ∏_{r ≤ m} (1 - e^{irθ})`. -/
noncomputable def P (m : ℕ) (θ : ℝ) : ℂ :=
  ∏ r ∈ Finset.Icc 1 m, (1 - Complex.exp (Complex.I * ((r : ℂ) * θ)))

/-- `φ(θ) = Σ_{r ≤ m} log |2 sin(rθ/2)|`, used on `0 < θ < 2π/m`. -/
noncomputable def phi (m : ℕ) (θ : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 m, Real.log |2 * Real.sin (r * θ / 2)|

/-- `Λ_c(u) = log(|2 sin πu| (1 + c/‖u‖))`, extended by `log(2πc)` on `ℤ`. -/
noncomputable def Λc (c u : ℝ) : ℝ :=
  if dnear u = 0 then Real.log (2 * π * c) else L u + Real.log (1 + c / dnear u)

/-- `e_q = Σ_{k=1}^{⌈q/2⌉} (1/(k-3/4) + 1/(k-1/4))`. -/
noncomputable def eq_ (q : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ((q + 1) / 2), (1 / ((k : ℝ) - 3/4) + 1 / ((k : ℝ) - 1/4))

/-- `E_q(η) = η q e_q`. -/
noncomputable def Eq_ (q : ℕ) (η : ℝ) : ℝ := η * q * eq_ q

end MaxCoeff.Analytic
