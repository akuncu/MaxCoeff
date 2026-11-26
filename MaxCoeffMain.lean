import MaxCoeff.Compute
import MaxCoeff.Analytic
/-!
# Entry point: the whole formalization

Imports every module of the project.

* `MaxCoeff.Compute` (core Lean, no Mathlib, fully checked):
  `MaxCoeff.Kernel`, `MaxCoeff.Compute.Data`, `MaxCoeff.Compute.Corollary`.
* `MaxCoeff.Analytic` (Mathlib, fully checked, no `sorry`):
  `Defs`, `Bridge`, `Prelim`, `Saddle`, `Local`, `Large`, `Away`, `Main`.

Headline results:
* `MaxCoeff.conjecture_of_theorem : MaxCoeff.Theorem12 → MaxCoeff.Conjecture11`
  (Corollary 1.3, fully checked);
* `MaxCoeff.M_strictMono_small` (Theorem 1.2 for `25 ≤ m < 2000`, fully checked);
* `MaxCoeff.Analytic.theorem12 : MaxCoeff.Theorem12` (Theorem 1.2);
* `MaxCoeff.Analytic.conjecture : MaxCoeff.Conjecture11` (Berkovich–Uncu).

Status: `lake build MaxCoeffMain` succeeds (Lean v4.15.0, Mathlib v4.15.0) with no errors and
no `sorry`; `#print axioms MaxCoeff.Analytic.conjecture` reports exactly
`[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`.

This module is deliberately not called `MaxCoeff`. A library rooted at
`MaxCoeff` would own `MaxCoeff.Kernel`, which turns off its precompilation
and makes `native_decide` in `Data` run in the interpreter.
-/
