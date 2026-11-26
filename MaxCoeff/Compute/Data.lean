import MaxCoeff.Kernel
/-!
# Exact computations (paper §7.1)

The large check (`25 ≤ m < 2000`) uses `native_decide`, i.e. it trusts the
Lean compiler and runtime (GMP big integers) in addition to the kernel.
`table_correct` (the values `M 0, …, M 26`) also uses `native_decide`: the kernel
unfolds `Array.ofFn` (well-founded recursion) too slowly. All facts derived
from the table are then checked by `decide` in the kernel.
-/
namespace MaxCoeff

/-- Raw certificate: `M` is strictly increasing on `[25, 2000]`. -/
theorem go_25_2000 : go (coeffs 25) 25 (M 25) 1975 = true := by native_decide

/-- Theorem 1.2 in the range `25 ≤ m < 2000` (exact computation). -/
theorem M_strictMono_small (m : Nat) (h1 : 25 ≤ m) (h2 : m < 2000) :
    M m < M (m + 1) := by
  have := go_spec 1975 25 go_25_2000 (m - 25) (by omega)
  rwa [show 25 + (m - 25) = m by omega] at this

/-- Table of `M 0, …, M 26`. -/
def table : List Nat := [1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 4, 3, 3, 4, 6, 5, 6, 7, 8, 8,
  10, 11, 16, 16, 19]

theorem table_correct : (List.range 27).map M = table := by native_decide

theorem M_eq_table (m : Nat) (h : m ≤ 26) : M m = table.getD m 0 := by
  rw [← table_correct]
  simp [List.getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le h)]

theorem M_26 : M 26 = 19 := M_eq_table 26 (by omega)

theorem M_le_16 (m : Nat) (h : m ≤ 25) : M m ≤ 16 := by
  rw [M_eq_table m (by omega)]
  have : ∀ i, i < 26 → table.getD i 0 ≤ 16 := by decide
  exact this m (by omega)

theorem M_pos_small (m : Nat) (h : m ≤ 25) : 1 ≤ M m := by
  rw [M_eq_table m (by omega)]
  have : ∀ i, i < 26 → 1 ≤ table.getD i 0 := by decide
  exact this m (by omega)

/-- `M m' ≤ max 6 (M m)` for `m' < m ≤ 25` (used for the second part of Corollary 1.3). -/
theorem M_initial_small (m' m : Nat) (h : m' < m) (hm : m ≤ 25) :
    M m' ≤ max 6 (M m) := by
  rw [M_eq_table m' (by omega), M_eq_table m (by omega)]
  have : ∀ j, j < 26 → ∀ i, i < j → table.getD i 0 ≤ max 6 (table.getD j 0) := by decide
  exact this m (by omega) m' h

end MaxCoeff
