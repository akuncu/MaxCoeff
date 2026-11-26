import Lake
open Lake DSL

package maxCoeff

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.15.0"

/-- The computable functions (`coeffs`, `M`, the checker `go`), precompiled
so that `native_decide` in `MaxCoeff.Compute.Data` runs native code. -/
lean_lib MaxCoeffKernel where
  roots := #[`MaxCoeff.Kernel]
  precompileModules := true

/-- Exact computation for m < 2000 and Theorem 1.2 ⇒ Conjecture 1.1.
No Mathlib. Deliberately not precompiled: a precompiled `Data` would re-run
its `native_decide` certificate every time it is imported. -/
@[default_target]
lean_lib MaxCoeffCompute where
  roots := #[`MaxCoeff.Compute]

/-- Analytic part (§2–§6) and final assembly. Requires Mathlib.
Complete proofs without `sorry`; builds successfully. -/
lean_lib MaxCoeff where
  roots := #[`MaxCoeff.Analytic]
  -- Larger thread stack (in KB): tactics such as `nlinarith` and the `native_decide`
  -- checkers run in Lean's interpreter, which can exceed the default stack on Windows.
  moreLeanArgs := #["--tstack=262144"]

/-- Entry point importing the whole project (`lake build MaxCoeffMain`).
Requires Mathlib. -/
lean_lib MaxCoeffMain where
  roots := #[`MaxCoeffMain]
