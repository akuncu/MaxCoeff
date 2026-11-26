/-!
# Coefficients of `(q;q)_m` (core Lean, no Mathlib)

`coeffs m` is the coefficient array `[a_{m,0}, …, a_{m,D}]` of
`(1-q)(1-q^2)⋯(1-q^m)`, built with the recurrence
`a_{m,k} = a_{m-1,k} - a_{m-1,k-m}` (paper, §7.1).
`M m` is the largest absolute value of a coefficient.

The link with Mathlib's `Polynomial ℤ` is `MaxCoeff.Analytic.coeffs_getD` and
`MaxCoeff.Analytic.M_eq_Mpoly` in `MaxCoeff/Analytic/Bridge.lean`.
-/

namespace MaxCoeff

/-- Multiply the polynomial with coefficient array `a` by `(1 - q^m)`. -/
def step (a : Array Int) (m : Nat) : Array Int :=
  Array.ofFn (n := a.size + m) fun k =>
    a.getD k.1 0 - (if m ≤ k.1 then a.getD (k.1 - m) 0 else 0)

/-- Coefficient array of `(q;q)_m`. -/
def coeffs : Nat → Array Int
  | 0 => #[1]
  | m + 1 => step (coeffs m) (m + 1)

/-- Largest absolute value in a list of integers (`0` for the empty list). -/
def maxAbs (l : List Int) : Nat := l.foldr (fun x acc => max x.natAbs acc) 0

/-- `M m = max_k |a_{m,k}|`. -/
def M (m : Nat) : Nat := maxAbs (coeffs m).toList

theorem coeffs_succ (m : Nat) : coeffs (m + 1) = step (coeffs m) (m + 1) := rfl

/-- Iterative checker: starting from `a = coeffs m` and `prev = M m`, checks
`M (m+i) < M (m+i+1)` for `i < fuel`, reusing each coefficient array. -/
def go (a : Array Int) (m prev : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    let a' := step a (m + 1)
    let cur := maxAbs a'.toList
    decide (prev < cur) && go a' (m + 1) cur fuel

theorem go_spec : ∀ (fuel m : Nat), go (coeffs m) m (M m) fuel = true →
    ∀ i, i < fuel → M (m + i) < M (m + i + 1) := by
  intro fuel
  induction fuel with
  | zero => intro m _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro m h i hi
    simp only [go, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have h2' : go (coeffs (m + 1)) (m + 1) (M (m + 1)) fuel = true := h2
    cases i with
    | zero => exact h1
    | succ i =>
      have := ih (m + 1) h2' i (by omega)
      rw [show m + (i + 1) = m + 1 + i by omega]
      exact this

end MaxCoeff
