import MaxCoeff.Compute.Data
/-!
# Corollary 1.3: Theorem 1.2 implies the Berkovich–Uncu conjecture

Everything here is checked by the kernel; the only computational input is
the table of `M 0, …, M 26` from `MaxCoeff.Compute.Data`.
-/
namespace MaxCoeff

/-- Theorem 1.2 of the paper: `M (m+1) > M m` for every `m ≥ 25`. -/
def Theorem12 : Prop := ∀ m, 25 ≤ m → M m < M (m + 1)

/-- Conjecture 1.1 (Berkovich–Uncu, PAMS 146 (2018), Conj. 4.1), with
`S h = {m | M m = h}`:
1. for `h > 16`, `S h` has at most one element,
2. which is a positive integer,
3. `i(h₁) > i(h₂)` whenever `h₁ > h₂ > 16`,
4. for `h > 5`, `S 1 ∪ ⋯ ∪ S h` is `{0, 1, …, N}` for some `N`. -/
def Conjecture11 : Prop :=
  (∀ h, 16 < h → ∀ m₁ m₂, M m₁ = h → M m₂ = h → m₁ = m₂) ∧
  (∀ h, 16 < h → ∀ m, M m = h → 0 < m) ∧
  (∀ h₁ h₂, 16 < h₂ → h₂ < h₁ → ∀ m₁ m₂, M m₁ = h₁ → M m₂ = h₂ → m₂ < m₁) ∧
  (∀ h, 5 < h → ∃ N, ∀ m, (∃ i, 1 ≤ i ∧ i ≤ h ∧ M m = i) ↔ m ≤ N)

section
variable (T : Theorem12)
include T

theorem M_add : ∀ k a, 25 ≤ a → M a + k ≤ M (a + k) := by
  intro k
  induction k with
  | zero => intro a _; simp
  | succ k ih =>
    intro a ha
    have h1 := ih a ha
    have h2 := T (a + k) (by omega)
    rw [show a + (k + 1) = a + k + 1 by omega]
    omega

theorem M_lt {a b : Nat} (ha : 25 ≤ a) (hab : a < b) : M a < M b := by
  have := M_add T (b - a) a ha
  rw [show a + (b - a) = b by omega] at this
  omega

theorem M_ge (m : Nat) (hm : 26 ≤ m) : 19 + (m - 26) ≤ M m := by
  have := M_add T (m - 26) 26 (by omega)
  rw [show 26 + (m - 26) = m by omega, M_26] at this
  exact this

theorem M_pos (m : Nat) : 1 ≤ M m := by
  by_cases h : m ≤ 25
  · exact M_pos_small m h
  · have := M_ge T m (by omega); omega

theorem M_initial (m' m : Nat) (h : m' < m) : M m' ≤ max 6 (M m) := by
  by_cases hm : m ≤ 25
  · exact M_initial_small m' m h hm
  · by_cases hm' : m' ≤ 25
    · have h1 := M_le_16 m' hm'
      have h2 := M_ge T m (by omega)
      omega
    · have := M_lt T (show 25 ≤ m' by omega) h
      omega

omit T in
theorem large_of_gt16 (m h : Nat) (hh : 16 < h) (hm : M m = h) : 26 ≤ m := by
  false_or_by_contra
  have := M_le_16 m (by omega)
  omega

theorem exists_N (h : Nat) (h5 : 5 < h) :
    ∀ B, (∀ m, M m ≤ h → m ≤ B) → ∃ N, ∀ m, M m ≤ h ↔ m ≤ N := by
  intro B
  induction B with
  | zero =>
    intro hB
    refine ⟨0, fun m => ⟨hB m, fun hm => ?_⟩⟩
    have : m = 0 := by omega
    subst this
    rw [M_eq_table 0 (by omega)]
    show 1 ≤ h
    omega
  | succ B ih =>
    intro hB
    by_cases hc : M (B + 1) ≤ h
    · refine ⟨B + 1, fun m => ⟨hB m, fun hm => ?_⟩⟩
      by_cases he : m = B + 1
      · subst he; exact hc
      · have := M_initial T m (B + 1) (by omega)
        omega
    · apply ih
      intro m hm
      have := hB m hm
      by_cases he : m = B + 1
      · subst he; exact absurd hm hc
      · omega

/-- **Corollary 1.3.** Theorem 1.2 implies Conjecture 1.1. -/
theorem conjecture_of_theorem : Conjecture11 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hh m₁ m₂ h₁ h₂
    have a₁ := large_of_gt16 m₁ h hh h₁
    have a₂ := large_of_gt16 m₂ h hh h₂
    rcases Nat.lt_trichotomy m₁ m₂ with c | c | c
    · have := M_lt T (show 25 ≤ m₁ by omega) c; omega
    · exact c
    · have := M_lt T (show 25 ≤ m₂ by omega) c; omega
  · intro h hh m hm
    have := large_of_gt16 m h hh hm
    omega
  · intro h₁ h₂ hh hlt m₁ m₂ e₁ e₂
    have a₁ := large_of_gt16 m₁ h₁ (by omega) e₁
    have a₂ := large_of_gt16 m₂ h₂ hh e₂
    false_or_by_contra
    rcases Nat.lt_or_eq_of_le (show m₁ ≤ m₂ by omega) with c | c
    · have := M_lt T (show 25 ≤ m₁ by omega) c; omega
    · subst c; omega
  · intro h h5
    obtain ⟨N, hN⟩ := exists_N T h h5 (h + 26) (by
      intro m hm
      by_cases h25 : m ≤ 25
      · omega
      · have := M_ge T m (by omega); omega)
    refine ⟨N, fun m => ?_⟩
    rw [← hN m]
    constructor
    · rintro ⟨i, _, hi, rfl⟩; exact hi
    · intro hm; exact ⟨M m, M_pos T m, hm, rfl⟩

end

end MaxCoeff
