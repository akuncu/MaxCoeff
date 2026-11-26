import MaxCoeff.Analytic.Local
/-!
# §5 Large angles: Proposition 5.1 for `0.02 ≤ α ≤ 1/2`

**Status:** this file compiles with Lean v4.15.0 and Mathlib v4.15.0 and is checked by Lean (no `sorry`).
Dirichlet approximation is used with `Q = 400` (the original draft of the paper used `360`;
the larger `Q` gives margins of about `0.004` instead of `1.6·10⁻⁴`). The certificates
`cert_caseL`, `certS_A` and `certS_B` are executed by `native_decide` during the build.

* `dirichlet_400`: `q (±α) - p = β ∈ [0, 1/401]` with `2 ≤ q ≤ 400`, `gcd(p, q) = 1`;
* `sudler_blocks`, `block_prod`: the Sudler product splits into `⌊m/q⌋` blocks of `q`
  consecutive factors; in each block the points are `j/q + x_j` (`j` over all residues,
  `x_j` in an interval of length `(q-1)β/q`), up to integer shifts;
* `caseL`: for `60 ≤ q ≤ 400`, Lemma 2.4 on each block; the numerical condition is checked by
  `native_decide` (`cert_caseL`);
* `caseS` (`2 ≤ q ≤ 59`): Lemma 2.5 on each block, averaged (`caseS_blocks`); near points
  contribute `≤ 0` (`2πqβ < 1`), far points are bounded by Lemma 2.3(b) (`far_L_sum`) and a
  harmonic sum (`harmonic_far`); the main term by `main_term`. The resulting bound is checked in
  two regimes, `y = mβ ≥ 1/2` (`num_caseS_A`, in `β`) and `0.15 ≤ y ≤ 1/2` (`num_caseS_B`, in
  `y`); for `y ≤ 0.15` every term is `≤ 0`. Both are certified by `native_decide` on cells (`CertS`).
* Logarithms in the certificates use `logUpG`, which halves large arguments before applying
  `Cert.logUp` (that one only reduces small arguments, by doubling).
-/

open Real

namespace MaxCoeff.Analytic

/-! ### Dirichlet approximation -/

theorem dist_int_ge {α : ℝ} (h1 : 0.02 ≤ α) (h2 : α ≤ 1 / 2) (p : ℤ) : 0.02 ≤ |α - p| := by
  rcases le_or_lt p 0 with hp | hp
  · have : (p : ℝ) ≤ 0 := by exact_mod_cast hp
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Dirichlet with `Q = 400`, normalized: `q a - p ∈ [0, 1/401]` for `a = ±α`. -/
theorem dirichlet_400 (α : ℝ) (h1 : 0.02 ≤ α) (h2 : α ≤ 1 / 2) :
    ∃ (q : ℕ) (p : ℤ) (a : ℝ), (a = α ∨ a = -α) ∧ 2 ≤ q ∧ q ≤ 400 ∧ Int.gcd p q = 1 ∧
      0 ≤ q * a - p ∧ q * a - p ≤ 1 / 401 := by
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α (n := 400) (by norm_num)
  have hg0 : 0 < Int.gcd j k := Int.gcd_pos_of_ne_zero_right j hk0.ne'
  obtain ⟨g, hg⟩ : ∃ g : ℤ, g = (Int.gcd j k : ℤ) := ⟨_, rfl⟩
  have hgpos : (0 : ℤ) < g := by rw [hg]; exact_mod_cast hg0
  obtain ⟨j', hj'⟩ : ∃ j' : ℤ, j' = j / g := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k' : ℤ, k' = k / g := ⟨_, rfl⟩
  have hjg : j' * g = j := by rw [hj', hg]; exact Int.ediv_mul_cancel Int.gcd_dvd_left
  have hkg : k' * g = k := by rw [hk', hg]; exact Int.ediv_mul_cancel Int.gcd_dvd_right
  have hcop : Int.gcd j' k' = 1 := by rw [hj', hk', hg]; exact Int.gcd_div_gcd_div_gcd hg0
  have hk'pos : 0 < k' := by
    by_contra h; push_neg at h; nlinarith
  have hk'le : k' ≤ 400 := by
    have h1 : k' ≤ k' * g := le_mul_of_one_le_right hk'pos.le (by omega)
    have h2 : k ≤ 400 := by exact_mod_cast hkn
    linarith
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hgpos
  -- `|k'α - j'| = |kα - j|/g ≤ 1/401`
  have hbound : |(k' : ℝ) * α - j'| ≤ 1 / 401 := by
    have e : (k : ℝ) * α - j = g * ((k' : ℝ) * α - j') := by
      rw [← hjg, ← hkg]; push_cast; ring
    rw [e, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < g)] at hjk
    have : |(k' : ℝ) * α - j'| ≤ g * |(k' : ℝ) * α - j'| := by
      nlinarith [abs_nonneg ((k' : ℝ) * α - j')]
    have h401 : (1 : ℝ) / ((400 : ℕ) + 1) = 1 / 401 := by norm_num
    rw [h401] at hjk
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = k' := ⟨k'.toNat, Int.toNat_of_nonneg hk'pos.le⟩
  have hqR : (q : ℝ) = (k' : ℝ) := by rw [← hq]; norm_cast
  have hq1 : 1 ≤ q := by omega
  have hq400 : q ≤ 400 := by omega
  -- `q ≥ 2`
  have hq2 : 2 ≤ q := by
    by_contra h
    have hq1' : q = 1 := by omega
    rw [hq1'] at hqR
    norm_num at hqR
    rw [← hqR, one_mul] at hbound
    have := dist_int_ge h1 h2 j'
    linarith
  by_cases hs : 0 ≤ (k' : ℝ) * α - j'
  · refine ⟨q, j', α, Or.inl rfl, hq2, hq400, ?_, ?_, ?_⟩
    · rw [hq]; exact hcop
    · rw [hqR]; exact hs
    · rw [hqR]; exact (le_abs_self _).trans hbound
  · push_neg at hs
    refine ⟨q, -j', -α, Or.inr rfl, hq2, hq400, ?_, ?_, ?_⟩
    · rw [hq, Int.gcd_comm, Int.gcd_neg, Int.gcd_comm]; exact hcop
    · rw [hqR]; push_cast; linarith
    · rw [hqR]; push_cast
      have := neg_abs_le ((k' : ℝ) * α - j')
      linarith

/-! ### Blocks -/

/-- In a block of `q` consecutive integers the residues of `r p` mod `q` are distinct. -/
theorem block_residues (q : ℕ) (hq : 1 ≤ q) (p : ℤ) (hp : Int.gcd p q = 1) (c : ℕ)
    (s₁ s₂ : ℕ) (h1 : s₁ < q) (h2 : s₂ < q)
    (heq : (((c + s₁ + 1 : ℕ) : ℤ) * p) % q = (((c + s₂ + 1 : ℕ) : ℤ) * p) % q) : s₁ = s₂ := by
  have hd1 := Int.dvd_sub_of_emod_eq heq
  have hd2 : (q : ℤ) ∣ ((c + s₂ + 1 : ℕ) : ℤ) * p - (((c + s₂ + 1 : ℕ) : ℤ) * p) % q :=
    Int.dvd_sub_of_emod_eq rfl
  have hd : (q : ℤ) ∣ (((s₁ : ℤ) - s₂)) * p := by
    have := dvd_sub hd1 hd2
    have e : ((c + s₁ + 1 : ℕ) : ℤ) * p - (((c + s₂ + 1 : ℕ) : ℤ) * p) % q -
        (((c + s₂ + 1 : ℕ) : ℤ) * p - (((c + s₂ + 1 : ℕ) : ℤ) * p) % q) = ((s₁ : ℤ) - s₂) * p := by
      push_cast; ring
    rwa [e] at this
  have hcop : IsCoprime (q : ℤ) p := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hp
  have hd' := hcop.dvd_of_dvd_mul_right hd
  have hlt : |(s₁ : ℤ) - s₂| < q := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hd' hlt
  omega

/-- A block of `q` consecutive factors, rewritten as `∏_{j<q} |2 sin π(j/q + x_j)|`. -/
theorem block_prod (q : ℕ) (hq : 1 ≤ q) (p : ℤ) (hp : Int.gcd p q = 1) (β a : ℝ) (hβ : 0 ≤ β)
    (ha : q * a - p = β) (c : ℕ) :
    ∃ xs : ℕ → ℝ, (∀ j < q, ((c + 1 : ℕ) : ℝ) * (β / q) ≤ xs j ∧
        xs j ≤ ((c + q : ℕ) : ℝ) * (β / q)) ∧
      ∏ s ∈ Finset.range q, |2 * Real.sin (π * ((c + s + 1 : ℕ) : ℝ) * a)| =
        ∏ j ∈ Finset.range q, |2 * Real.sin (π * ((j : ℝ) / q + xs j))| := by
  classical
  have hq0 : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqne : (q : ℝ) ≠ 0 := hqR.ne'
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℕ, σ = fun s : ℕ => ((((c + s + 1 : ℕ) : ℤ) * p) % q).toNat := ⟨_, rfl⟩
  have hσint : ∀ s, ((σ s : ℕ) : ℤ) = (((c + s + 1 : ℕ) : ℤ) * p) % q := by
    intro s; rw [hσ]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')
  have hmaps : ∀ s ∈ Finset.range q, σ s ∈ Finset.range q := by
    intro s _
    rw [Finset.mem_range]
    have := Int.emod_lt_of_pos (((c + s + 1 : ℕ) : ℤ) * p) hq0
    have h := hσint s
    omega
  have hinj : Set.InjOn σ (Finset.range q : Set ℕ) := by
    intro s₁ h1 s₂ h2 heq
    rw [Finset.coe_range, Set.mem_Iio] at h1 h2
    apply block_residues q hq p hp c s₁ s₂ h1 h2
    rw [← hσint, ← hσint, heq]
  have hsurj : Set.SurjOn σ (Finset.range q : Set ℕ) (Finset.range q : Set ℕ) := by
    intro j hj
    have := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range q) (t := Finset.range q)
      (fun s _ => σ s) (fun s hs => hmaps s hs)
      (fun a₁ a₂ ha₁ ha₂ h => hinj (Finset.mem_coe.mpr ha₁) (Finset.mem_coe.mpr ha₂) h) le_rfl j
      (Finset.mem_coe.mp hj)
    obtain ⟨s, hs, hsj⟩ := this
    exact ⟨s, Finset.mem_coe.mpr hs, hsj.symm⟩
  obtain ⟨inv, hinv⟩ : ∃ inv : ℕ → ℕ, inv = Function.invFunOn σ (Finset.range q : Set ℕ) :=
    ⟨_, rfl⟩
  have hinv_mem : ∀ j ∈ Finset.range q, inv j ∈ Finset.range q := by
    intro j hj
    rw [hinv]
    obtain ⟨s, hs, hsj⟩ := hsurj (Finset.mem_coe.mpr hj)
    exact Finset.mem_coe.mp (Function.invFunOn_mem ⟨s, hs, hsj⟩)
  have hleft : ∀ s ∈ Finset.range q, inv (σ s) = s := by
    intro s hs
    rw [hinv]
    exact hinj.leftInvOn_invFunOn (Finset.mem_coe.mpr hs)
  refine ⟨fun j => ((c + inv j + 1 : ℕ) : ℝ) * (β / q), ?_, ?_⟩
  · intro j hj
    have hm := Finset.mem_range.mp (hinv_mem j (Finset.mem_range.mpr hj))
    have hε : 0 ≤ β / q := div_nonneg hβ hqR.le
    constructor
    · apply mul_le_mul_of_nonneg_right _ hε
      exact_mod_cast (show c + 1 ≤ c + inv j + 1 by omega)
    · apply mul_le_mul_of_nonneg_right _ hε
      exact_mod_cast (show c + inv j + 1 ≤ c + q by omega)
  · apply Finset.prod_nbij σ hmaps hinj hsurj
    intro s hs
    simp only []
    rw [hleft s hs]
    -- `r a = σ(s)/q + r β/q + ⌊r p/q⌋`
    obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (((c + s + 1 : ℕ) : ℤ) * p) / q := ⟨_, rfl⟩
    have hdiv := Int.emod_add_ediv (((c + s + 1 : ℕ) : ℤ) * p) q
    rw [← hσint s, ← hN] at hdiv
    have hdivR : ((σ s : ℕ) : ℝ) + q * N = ((c + s + 1 : ℕ) : ℝ) * p := by exact_mod_cast hdiv
    have ha' : a = (p + β) / q := by rw [eq_div_iff hqne]; linarith
    have hra : ((c + s + 1 : ℕ) : ℝ) * a = (((σ s : ℕ) : ℝ) + q * N + ((c + s + 1 : ℕ) : ℝ) * β) / q := by
      rw [ha', mul_div_assoc', mul_add, ← hdivR]
    have hrel : π * ((c + s + 1 : ℕ) : ℝ) * a =
        π * ((((σ s : ℕ) : ℝ) / q + ((c + s + 1 : ℕ) : ℝ) * (β / q)) + N) := by
      rw [mul_assoc, hra]
      congr 1
      field_simp
      ring
    rw [hrel]
    have := abs_two_sin_sub_int ((((σ s : ℕ) : ℝ) / q + ((c + s + 1 : ℕ) : ℝ) * (β / q)) + N) N
    rw [show ((((σ s : ℕ) : ℝ) / q + ((c + s + 1 : ℕ) : ℝ) * (β / q)) + N) - N =
      ((σ s : ℕ) : ℝ) / q + ((c + s + 1 : ℕ) : ℝ) * (β / q) by ring] at this
    rw [← this]

/-- `∏_{x < B q} f(x) = ∏_{b < B} ∏_{s < q} f(bq + s)`. -/
theorem prod_range_mul_blocks {M : Type*} [CommMonoid M] (f : ℕ → M) (q : ℕ) :
    ∀ B : ℕ, ∏ x ∈ Finset.range (B * q), f x = ∏ b ∈ Finset.range B, ∏ s ∈ Finset.range q, f (b * q + s)
  | 0 => by simp
  | B + 1 => by
    rw [show (B + 1) * q = B * q + q by ring, Finset.prod_range_add, prod_range_mul_blocks f q B,
      Finset.prod_range_succ]

/-- The Sudler product in blocks of length `q`, with a remainder of `m mod q` factors. -/
theorem sudler_blocks (m q : ℕ) (a : ℝ) :
    sudler m a = (∏ b ∈ Finset.range (m / q), ∏ s ∈ Finset.range q,
        |2 * Real.sin (π * ((b * q + s + 1 : ℕ) : ℝ) * a)|) *
      ∏ t ∈ Finset.range (m % q), |2 * Real.sin (π * ((m / q * q + t + 1 : ℕ) : ℝ) * a)| := by
  have e1 : sudler m a = ∏ x ∈ Finset.range m, |2 * Real.sin (π * ((x + 1 : ℕ) : ℝ) * a)| := by
    unfold sudler
    rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.prod_Ico_eq_prod_range, show m + 1 - 1 = m by omega]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [show 1 + x = x + 1 by ring]
  rw [e1]
  conv_lhs => rw [← Nat.div_add_mod' m q]
  rw [Finset.prod_range_add, prod_range_mul_blocks (fun x => |2 * Real.sin (π * ((x + 1 : ℕ) : ℝ) * a)|)]

theorem block_rem_le (m q : ℕ) (a : ℝ) :
    ∏ t ∈ Finset.range (m % q), |2 * Real.sin (π * ((m / q * q + t + 1 : ℕ) : ℝ) * a)| ≤
      2 ^ (m % q) := by
  calc _ ≤ ∏ _t ∈ Finset.range (m % q), (2 : ℝ) := by
        apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        intro t _
        rw [abs_mul, abs_two]
        linarith [Real.abs_sin_le_one (π * ((m / q * q + t + 1 : ℕ) : ℝ) * a)]
    _ = 2 ^ (m % q) := by rw [Finset.prod_const, Finset.card_range]

/-! ### Case L: `60 ≤ q ≤ 400` -/

theorem caseL_prod (m q : ℕ) (hq : 60 ≤ q) (hq' : q ≤ 400) (p : ℤ) (hp : Int.gcd p q = 1)
    (a β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 401) (ha : q * a - p = β) :
    sudler m a ≤ (q * π ^ 2 / 2) ^ (m / q) * 2 ^ (m % q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hblock : ∀ b, ∏ s ∈ Finset.range q, |2 * Real.sin (π * ((b * q + s + 1 : ℕ) : ℝ) * a)| ≤
      q * π ^ 2 / 2 := by
    intro b
    obtain ⟨xs, hxs, heq⟩ := block_prod q (by omega) p hp β a hβ0 ha (b * q)
    rw [heq]
    apply lemma_2_4 q (by omega) (((b * q + 1 : ℕ) : ℝ) * (β / q)) (fun j => (j : ℝ) / q + xs j)
    intro j hj
    obtain ⟨h1, h2⟩ := hxs j hj
    have hq1β : ((q : ℝ) - 1) * β < 1 := by
      have : (q : ℝ) ≤ 400 := by exact_mod_cast hq'
      nlinarith
    have hlen : ((b * q + q : ℕ) : ℝ) * (β / q) < ((b * q + 1 : ℕ) : ℝ) * (β / q) + 1 / q := by
      have e : ((b * q + q : ℕ) : ℝ) * (β / q) = ((b * q + 1 : ℕ) : ℝ) * (β / q) + ((q : ℝ) - 1) * β / q := by
        push_cast; field_simp <;> ring
      have : ((q : ℝ) - 1) * β / q < 1 / q := by rw [div_lt_div_iff_of_pos_right hq0]; exact hq1β
      linarith
    constructor
    · show ((b * q + 1 : ℕ) : ℝ) * (β / q) + (j : ℝ) / q ≤ (j : ℝ) / q + xs j
      linarith
    · show (j : ℝ) / q + xs j < ((b * q + 1 : ℕ) : ℝ) * (β / q) + ((j : ℝ) + 1) / q
      rw [show ((j : ℝ) + 1) / q = (j : ℝ) / q + 1 / q by ring]
      linarith
  rw [sudler_blocks]
  apply mul_le_mul _ (block_rem_le m q a) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (by positivity)
  calc _ ≤ ∏ _b ∈ Finset.range (m / q), (q * π ^ 2 / 2 : ℝ) :=
        Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
          (fun b _ => hblock b)
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

/-- Halving until the argument is at most `3/2`; returns the argument and the count. -/
def halfRed : ℕ → ℚ → ℕ → ℚ × ℕ
  | 0, w, j => (w, j)
  | fuel + 1, w, j => if 3 / 2 < w then halfRed fuel (w / 2) (j + 1) else (w, j)

theorem halfRed_spec : ∀ (fuel : ℕ) (w : ℚ) (j : ℕ),
    (halfRed fuel w j).1 * 2 ^ (halfRed fuel w j).2 = w * 2 ^ j
  | 0, w, j => rfl
  | fuel + 1, w, j => by
    unfold halfRed
    split_ifs with h
    · rw [halfRed_spec fuel (w / 2) (j + 1)]; ring
    · rfl

/-- Certified upper bound for `log w`, accurate for every `w > 0`. (`Cert.logUp` only
reduces small arguments, by doubling; for `w > 3/2` it falls back to `log w ≤ w - 1`.)
Here large arguments are first halved: `log w = log (w / 2ʲ) + j log 2`. -/
def logUpG (w : ℚ) : ℚ := Cert.logUp (halfRed 400 w 0).1 + (halfRed 400 w 0).2 * Cert.l2hi

theorem log_le_logUpG (w : ℚ) (hw : 0 < w) : Real.log (w : ℝ) ≤ ((logUpG w : ℚ) : ℝ) := by
  have hs := halfRed_spec 400 w 0
  obtain ⟨p, hp⟩ : ∃ p : ℚ × ℕ, p = halfRed 400 w 0 := ⟨_, rfl⟩
  rw [← hp] at hs
  have h2 : (0 : ℚ) < 2 ^ p.2 := by positivity
  have hp1 : 0 < p.1 := by
    have h3 : 0 * 2 ^ p.2 < p.1 * 2 ^ p.2 := by rw [hs, zero_mul]; positivity
    exact lt_of_mul_lt_mul_right h3 h2.le
  have hwR : (w : ℝ) = (p.1 : ℝ) * 2 ^ p.2 := by
    have h4 := congrArg (fun x : ℚ => (x : ℝ)) hs
    push_cast at h4
    rw [pow_zero, mul_one] at h4
    exact h4.symm
  have hp1R : (0 : ℝ) < p.1 := by exact_mod_cast hp1
  rw [hwR, Real.log_mul hp1R.ne' (by positivity), Real.log_pow]
  unfold logUpG
  rw [← hp]
  push_cast
  have h5 := Cert.log_le_logUp p.1 hp1
  have h6 : (p.2 : ℝ) * Real.log 2 ≤ p.2 * ((Cert.l2hi : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_left Cert.cast_l2.2.le (Nat.cast_nonneg _)
  linarith

/-- The numerical condition of Case L, checked with the certified logarithm bounds. -/
def chk_caseL : Bool :=
  (List.range 341).all fun i =>
    decide ((logUpG (60 + i) + logUpG (Cert.piHi ^ 2 / 2)) / (60 + i) +
      (62 + i) * Cert.l2hi / 2000 ≤ 198607 / 1000000 - 358 / 10000)

theorem cert_caseL : chk_caseL = true := by native_decide

set_option maxHeartbeats 4000000 in
theorem caseL (m : ℕ) (hm : 2000 ≤ m) (q : ℕ) (hq : 60 ≤ q) (hq' : q ≤ 400) (p : ℤ)
    (hp : Int.gcd p q = 1) (a β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 401) (ha : q * a - p = β) :
    sudler m a ≤ Real.exp ((K - 0.0358) * m - 3 * Real.log 2) := by
  have hπ := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hM : (2000 : ℝ) ≤ m := by exact_mod_cast hm
  refine (caseL_prod m q hq hq' p hp a β hβ0 hβ1 ha).trans ?_
  -- the numerical condition for this `q`
  have hc := cert_caseL
  unfold chk_caseL at hc
  rw [List.all_eq_true] at hc
  have hcq := hc (q - 60) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hcq
  have e1 : (60 : ℚ) + ((q - 60 : ℕ) : ℚ) = (q : ℚ) := by rw [Nat.cast_sub (by omega)]; ring
  have e2 : (62 : ℚ) + ((q - 60 : ℕ) : ℚ) = (q : ℚ) + 2 := by rw [Nat.cast_sub (by omega)]; ring
  rw [e1, e2] at hcq
  have hcq' := (Rat.cast_le (K := ℝ)).mpr hcq
  push_cast at hcq'
  have hlq := log_le_logUpG (q : ℚ) (by exact_mod_cast (show 0 < q by omega))
  have hlpi : Real.log (π ^ 2 / 2) ≤ ((logUpG (Cert.piHi ^ 2 / 2) : ℚ) : ℝ) := by
    have h1 := log_le_logUpG (Cert.piHi ^ 2 / 2) (by unfold Cert.piHi; norm_num)
    have h2 : Real.log (π ^ 2 / 2) ≤ Real.log (((Cert.piHi ^ 2 / 2 : ℚ) : ℝ)) := by
      apply Real.log_le_log (by positivity)
      have := Cert.cast_piHi
      push_cast
      nlinarith
    exact h2.trans h1
  have hl2 := (Cert.cast_l2).2
  have hK := lemma_2_1.2.2.2.2.1
  push_cast at hlq
  -- bound the exponent
  have hB : ((m / q : ℕ) : ℝ) ≤ m / q := by
    rw [le_div_iff₀ hq0]; exact_mod_cast Nat.div_mul_le_self m q
  have hr : ((m % q : ℕ) : ℝ) ≤ q - 1 := by
    have : m % q < q := Nat.mod_lt m (by omega)
    have : ((m % q : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast this
    linarith
  have hlogq : 0 ≤ Real.log (q * π ^ 2 / 2) := by
    apply Real.log_nonneg
    have : (60 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [Real.pi_gt_three]
  have hsplit : Real.log (q * π ^ 2 / 2) = Real.log q + Real.log (π ^ 2 / 2) := by
    rw [show (q : ℝ) * π ^ 2 / 2 = q * (π ^ 2 / 2) by ring,
      Real.log_mul hq0.ne' (by positivity)]
  rw [← Real.exp_log (show (0 : ℝ) < (q * π ^ 2 / 2) ^ (m / q) * 2 ^ (m % q) by positivity),
    Real.exp_le_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  -- `B log(qπ²/2) + t log 2 ≤ (m/q)(log q + log(π²/2)) + (q-1) log 2`
  have h1 : ((m / q : ℕ) : ℝ) * Real.log (q * π ^ 2 / 2) ≤
      m / q * (Real.log q + Real.log (π ^ 2 / 2)) := by
    rw [← hsplit]; exact mul_le_mul_of_nonneg_right hB hlogq
  have h2 : ((m % q : ℕ) : ℝ) * Real.log 2 ≤ (q - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hr (Real.log_nonneg one_le_two)
  -- the per-`m` condition
  have hcond : (Real.log q + Real.log (π ^ 2 / 2)) / q + (q + 2) * Real.log 2 / 2000 ≤
      K - 0.0358 := by
    have : (Real.log q + Real.log (π ^ 2 / 2)) / q ≤
        (((logUpG q : ℚ) : ℝ) + ((logUpG (Cert.piHi ^ 2 / 2) : ℚ) : ℝ)) / q :=
      div_le_div_of_nonneg_right (by linarith) hq0.le
    have h3 : (q + 2) * Real.log 2 / 2000 ≤ (q + 2) * ((Cert.l2hi : ℚ) : ℝ) / 2000 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hl2.le (by positivity)
    linarith [hK.1]
  have hmq : m / q * (Real.log q + Real.log (π ^ 2 / 2)) =
      m * ((Real.log q + Real.log (π ^ 2 / 2)) / q) := by ring
  have hmain : (m : ℝ) * ((Real.log q + Real.log (π ^ 2 / 2)) / q) + (q + 2) * Real.log 2 ≤
      (K - 0.0358) * m := by
    have hl2pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have h4 : (q + 2) * Real.log 2 ≤ m * ((q + 2) * Real.log 2 / 2000) := by
      have hA : 0 ≤ ((q : ℝ) + 2) * Real.log 2 := mul_nonneg (by positivity) hl2pos
      have : m * (((q : ℝ) + 2) * Real.log 2 / 2000) - ((q : ℝ) + 2) * Real.log 2 =
          (((q : ℝ) + 2) * Real.log 2) * ((m - 2000) / 2000) := by ring
      have : 0 ≤ (((q : ℝ) + 2) * Real.log 2) * ((m - 2000) / 2000) :=
        mul_nonneg hA (div_nonneg (by linarith) (by norm_num))
      linarith
    have h5 := mul_le_mul_of_nonneg_left hcond (by positivity : (0 : ℝ) ≤ m)
    nlinarith
  nlinarith [h1, h2, hmq, hmain]

/-! ### Case S: the analytic part -/

theorem sum_range_mul_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (q : ℕ) :
    ∀ B : ℕ, ∑ x ∈ Finset.range (B * q), f x = ∑ b ∈ Finset.range B, ∑ s ∈ Finset.range q, f (b * q + s)
  | 0 => by simp
  | B + 1 => by
    rw [show (B + 1) * q = B * q + q by ring, Finset.sum_range_add, sum_range_mul_blocks f q B,
      Finset.sum_range_succ]

/-- Lemma 2.5 on each block (with `x` running over the block), averaged over the block. -/
theorem caseS_blocks (m q : ℕ) (hq : 2 ≤ q) (hq' : q ≤ 59) (p : ℤ) (hp : Int.gcd p q = 1)
    (a β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 401) (ha : q * a - p = β) :
    sudler m a ≤ Real.exp ((1 / q) * ∑ r ∈ Finset.Icc 1 (m / q * q), Λc ((q - 1) * β) (r * β) +
      (m / q : ℕ) * Eq_ q ((q - 1) * β / q)) * 2 ^ (m % q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqne : (q : ℝ) ≠ 0 := hq0.ne'
  have hq1 : (1 : ℝ) ≤ q - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (q - 1) * β / q := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hη' : η ≤ 1 / (4 * q) := by
    rw [hη, div_le_div_iff₀ hq0 (by positivity)]
    have h59 : (q : ℝ) ≤ 59 := by exact_mod_cast hq'
    have hb : ((q : ℝ) - 1) * β ≤ 58 * (1 / 401) :=
      mul_le_mul (by linarith) hβ1 hβ0.le (by norm_num)
    have h := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 4 * q)
    linarith only [h, hq0]
  have hqη : (q : ℝ) * η = (q - 1) * β := by rw [hη]; field_simp <;> ring
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Eq_ q η := ⟨_, rfl⟩
  -- one block
  have hblock : ∀ b : ℕ, ∏ s ∈ Finset.range q, |2 * Real.sin (π * ((b * q + s + 1 : ℕ) : ℝ) * a)| ≤
      Real.exp ((1 / q) * ∑ s ∈ Finset.range q, Λc ((q - 1) * β) (((b * q + s + 1 : ℕ) : ℝ) * β) +
        E) := by
    intro b
    obtain ⟨xs, hxs, heq⟩ := block_prod q (by omega) p hp β a hβ0.le ha (b * q)
    rw [heq]
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ j ∈ Finset.range q, |2 * Real.sin (π * ((j : ℝ) / q + xs j))| :=
      ⟨_, rfl⟩
    rw [← hP]
    have hP0 : 0 ≤ P := by rw [hP]; exact Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hone : ∀ s < q, P ≤ Real.exp (Λc ((q - 1) * β) (((b * q + s + 1 : ℕ) : ℝ) * β) + E) := by
      intro s hs
      have hx := lemma_2_5 q hq η hη0 hη' (((b * q + s + 1 : ℕ) : ℝ) * (β / q)) xs (by
        intro j hj
        obtain ⟨h1, h2⟩ := hxs j hj
        have hlo : ((b * q + 1 : ℕ) : ℝ) * (β / q) ≤ ((b * q + s + 1 : ℕ) : ℝ) * (β / q) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (show b * q + 1 ≤ b * q + s + 1 by omega)
        have hhi : ((b * q + s + 1 : ℕ) : ℝ) * (β / q) ≤ ((b * q + q : ℕ) : ℝ) * (β / q) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (show b * q + s + 1 ≤ b * q + q by omega)
        have hwidth : ((b * q + q : ℕ) : ℝ) * (β / q) - ((b * q + 1 : ℕ) : ℝ) * (β / q) = η := by
          rw [hη]; push_cast; field_simp <;> ring
        rw [abs_le]; constructor <;> linarith)
      rw [hqη, show (q : ℝ) * (((b * q + s + 1 : ℕ) : ℝ) * (β / q)) = ((b * q + s + 1 : ℕ) : ℝ) * β by
        field_simp, ← hE] at hx
      rw [hP]; exact hx
    rcases hP0.lt_or_eq with hpos | hzero
    · have hlog : ∀ s < q, Real.log P ≤ Λc ((q - 1) * β) (((b * q + s + 1 : ℕ) : ℝ) * β) + E := by
        intro s hs
        rw [Real.log_le_iff_le_exp hpos]; exact hone s hs
      have hsum := Finset.sum_le_sum fun s (hs : s ∈ Finset.range q) => hlog s (Finset.mem_range.mp hs)
      rw [Finset.sum_const, Finset.card_range, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum
      rw [← Real.exp_log hpos, Real.exp_le_exp]
      have : Real.log P ≤ (1 / q) * ∑ s ∈ Finset.range q,
          Λc ((q - 1) * β) (((b * q + s + 1 : ℕ) : ℝ) * β) + E := by
        rw [one_div, ← div_eq_inv_mul, div_add' _ _ _ hqne, le_div_iff₀ hq0]
        linarith
      exact this
    · rw [← hzero]; positivity
  rw [sudler_blocks]
  apply mul_le_mul _ (block_rem_le m q a) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (by positivity)
  calc _ ≤ ∏ b ∈ Finset.range (m / q), Real.exp ((1 / q) * ∑ s ∈ Finset.range q,
          Λc ((q - 1) * β) (((b * q + s + 1 : ℕ) : ℝ) * β) + E) :=
        Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
          (fun b _ => hblock b)
    _ = _ := by
        have h1 := sum_range_mul_blocks (fun x => Λc ((q - 1) * β) (((x + 1 : ℕ) : ℝ) * β)) q (m / q)
        have h2 := sum_Icc_one_eq_sum_range (fun r => Λc ((q - 1) * β) ((r : ℝ) * β)) (m / q * q)
        try simp only [] at h1 h2
        have hre : ∑ b ∈ Finset.range (m / q), ∑ s ∈ Finset.range q,
            Λc ((q - 1) * β) (((b * q + s + 1 : ℕ) : ℝ) * β) =
            ∑ r ∈ Finset.Icc 1 (m / q * q), Λc ((q - 1) * β) ((r : ℝ) * β) := by
          rw [h2, h1]
        rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, hre, hE, hη]

/-- `Λ_c(u) ≤ log(2π(‖u‖ + c))` for `c > 0`. -/
theorem Λc_le_log {c u : ℝ} (hc : 0 < c) : Λc c u ≤ Real.log (2 * π * (dnear u + c)) := by
  have hπ := Real.pi_pos
  unfold Λc
  split_ifs with h
  · rw [h, zero_add]
  · have hd : 0 < dnear u := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
    obtain ⟨hlo, hhi⟩ := two_sin_bounds u
    have hs : 0 < |2 * Real.sin (π * u)| := by linarith
    have hL : L u ≤ Real.log (2 * π * dnear u) := by
      unfold L; exact Real.log_le_log hs hhi
    have e : Real.log (2 * π * dnear u) + Real.log (1 + c / dnear u) =
        Real.log (2 * π * (dnear u + c)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp <;> ring
    linarith

/-- `Λ_c(u) ≤ L(u) + c/‖u‖` away from the integers. -/
theorem Λc_le_far {c u : ℝ} (hc : 0 ≤ c) (hu : 0 < dnear u) : Λc c u ≤ L u + c / dnear u := by
  unfold Λc
  rw [if_neg hu.ne']
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + c / dnear u by positivity)
  linarith

/-- The far points: `Σ_{far} L(rβ)` by Lemma 2.3(b). -/
theorem far_L_sum (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 50) :
    ∑ r ∈ (Finset.Icc 1 n).filter (fun r : ℕ => β ≤ dnear (r * β)), L (r * β) ≤
      Λ (n * β) / β + 3 * (n * β + 2) * (Real.log (1 / (6 * β)) + 1) +
        (2 * (n * β) + 3) * Real.log 2 := by
  classical
  have hpos : ∀ r ∈ (Finset.Icc 1 n).filter (fun r : ℕ => β ≤ dnear (r * β)),
      0 < |2 * Real.sin (π * (r * β))| := by
    intro r hr
    rw [Finset.mem_filter] at hr
    have := (two_sin_bounds ((r : ℝ) * β)).1
    linarith [hr.2]
  have h := lemma_2_3b β hβ0 hβ1 n hn ((Finset.Icc 1 n).filter (fun r : ℕ => β ≤ dnear (r * β)))
    (Finset.filter_subset _ _) (fun r hr hd => Finset.mem_filter.mpr ⟨hr, hd⟩)
  have hlog := Real.log_le_log (Finset.prod_pos hpos) h
  rw [Real.log_exp, Real.log_prod _ _ (fun r hr => (hpos r hr).ne')] at hlog
  unfold L
  exact hlog

/-- The harmonic sum over the far points: `Σ β/‖rβ‖ ≤ 2(nβ + 2)(1 + log(1/(2β)))`. -/
theorem harmonic_far (n : ℕ) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (F : Finset ℕ)
    (hF : ∀ r ∈ F, r ≤ n ∧ β ≤ dnear (r * β)) :
    ∑ r ∈ F, β / dnear (r * β) ≤ 2 * (n * β + 2) * (1 + Real.log (1 / (2 * β))) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊1 / (2 * β)⌋₊ := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, K0 = ⌊(n : ℝ) * β⌋₊ + 2 := ⟨_, rfl⟩
  have h2β : (2 : ℝ) ≤ 1 / (2 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.le_floor (by push_cast; linarith)
  have hNle : (N : ℝ) ≤ 1 / (2 * β) := by rw [hN]; exact Nat.floor_le (by positivity)
  -- the labels `(k, side, i)`
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℕ × Bool × ℕ, τ = fun r : ℕ =>
      ((round ((r : ℝ) * β)).toNat, decide (((round ((r : ℝ) * β) : ℤ) : ℝ) ≤ (r : ℝ) * β),
        ⌊dnear ((r : ℝ) * β) / β⌋₊) := ⟨_, rfl⟩
  have hround0 : ∀ r : ℕ, 0 ≤ round ((r : ℝ) * β) := by
    intro r
    rw [round_eq]
    exact Int.floor_nonneg.mpr (by positivity)
  have hdn : ∀ r : ℕ, dnear ((r : ℝ) * β) = |(r : ℝ) * β - (round ((r : ℝ) * β) : ℤ)| := fun r => rfl
  have hhalf : ∀ r : ℕ, dnear ((r : ℝ) * β) ≤ 1 / 2 := fun r => abs_sub_round _
  have hi_bounds : ∀ r ∈ F, 1 ≤ ⌊dnear ((r : ℝ) * β) / β⌋₊ ∧ ⌊dnear ((r : ℝ) * β) / β⌋₊ ≤ N := by
    intro r hr
    obtain ⟨-, hd⟩ := hF r hr
    constructor
    · exact Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hβ0]; linarith)
    · rw [hN]; apply Nat.floor_le_floor
      rw [div_le_div_iff₀ hβ0 (by positivity)]
      nlinarith [hhalf r]
  have hmaps : ∀ r ∈ F, τ r ∈ Finset.range K0 ×ˢ (Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 N := by
    intro r hr
    obtain ⟨hrn, -⟩ := hF r hr
    rw [hτ]
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨?_, hi_bounds r hr⟩
    have hk : ((round ((r : ℝ) * β) : ℤ) : ℝ) ≤ (r : ℝ) * β + 1 / 2 := by
      have := abs_sub_round ((r : ℝ) * β)
      rw [abs_le] at this; linarith [this.1]
    have hrn' : (r : ℝ) * β ≤ n * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hrn) hβ0.le
    have hfl := Nat.lt_floor_add_one ((n : ℝ) * β)
    have : ((round ((r : ℝ) * β)).toNat : ℝ) < (⌊(n : ℝ) * β⌋₊ : ℝ) + 2 := by
      rw [show (((round ((r : ℝ) * β)).toNat : ℕ) : ℝ) = ((round ((r : ℝ) * β) : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (hround0 r)]
      linarith
    rw [hK0]; exact_mod_cast this
  have hinj : Set.InjOn τ (F : Set ℕ) := by
    intro r₁ h1 r₂ h2 heq
    rw [hτ] at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hk, hside, hi⟩ := heq
    have hk' : round ((r₁ : ℝ) * β) = round ((r₂ : ℝ) * β) := by
      have := congrArg (fun z : ℕ => (z : ℤ)) hk
      simp only [Int.toNat_of_nonneg (hround0 r₁), Int.toNat_of_nonneg (hround0 r₂)] at this
      exact this
    obtain ⟨K, hK⟩ : ∃ K : ℤ, K = round ((r₁ : ℝ) * β) := ⟨_, rfl⟩
    rw [← hK] at hk' hside
    rw [← hk'] at hside
    -- both distances lie in `[iβ, (i+1)β)`
    have hfl : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ⌊x⌋₊ = ⌊y⌋₊ → |x - y| < 1 := by
      intro x y hx hy hxy
      have a1 := Nat.floor_le hx
      have a2 := Nat.lt_floor_add_one x
      have a3 := Nat.floor_le hy
      have a4 := Nat.lt_floor_add_one y
      rw [hxy] at a1 a2
      rw [abs_lt]; constructor <;> linarith
    have hd := hfl (dnear ((r₁ : ℝ) * β) / β) (dnear ((r₂ : ℝ) * β) / β)
      (div_nonneg (abs_nonneg _) hβ0.le) (div_nonneg (abs_nonneg _) hβ0.le) hi
    rw [hdn, hdn, ← hK, ← hk', ← sub_div, abs_div, abs_of_pos hβ0, div_lt_one hβ0] at hd
    have hr : |((r₁ : ℝ) - r₂) * β| < β := by
      by_cases hs : ((K : ℝ) ≤ (r₁ : ℝ) * β)
      · have hs2 : (K : ℝ) ≤ (r₂ : ℝ) * β := by
          simpa [hs] using hside
        rw [abs_of_nonneg (show (0 : ℝ) ≤ (r₁ : ℝ) * β - K by linarith),
          abs_of_nonneg (show (0 : ℝ) ≤ (r₂ : ℝ) * β - K by linarith)] at hd
        rw [show ((r₁ : ℝ) - r₂) * β = ((r₁ : ℝ) * β - K) - ((r₂ : ℝ) * β - K) by ring]
        exact hd
      · have hs2 : ¬ ((K : ℝ) ≤ (r₂ : ℝ) * β) := by
          simpa [hs] using hside
        push_neg at hs hs2
        rw [abs_of_neg (show (r₁ : ℝ) * β - K < 0 by linarith),
          abs_of_neg (show (r₂ : ℝ) * β - K < 0 by linarith)] at hd
        rw [show ((r₁ : ℝ) - r₂) * β = -(-((r₁ : ℝ) * β - K) - -((r₂ : ℝ) * β - K)) by ring, abs_neg]
        exact hd
    rw [abs_mul, abs_of_pos hβ0] at hr
    have : |(r₁ : ℝ) - r₂| < 1 := by
      by_contra hc
      push_neg at hc
      nlinarith
    rw [abs_lt] at this
    have h1' : (r₁ : ℤ) - r₂ < 1 := by exact_mod_cast (by linarith [this.2] : (r₁ : ℝ) - r₂ < 1)
    have h2' : -1 < (r₁ : ℤ) - r₂ := by exact_mod_cast (by linarith [this.1] : (-1 : ℝ) < r₁ - r₂)
    omega
  -- compare with `Σ_{k, side, i} 1/i`
  obtain ⟨h, hh⟩ : ∃ h : ℕ × Bool × ℕ → ℝ, h = fun t => 1 / (t.2.2 : ℝ) := ⟨_, rfl⟩
  have hpt : ∀ r ∈ F, β / dnear ((r : ℝ) * β) ≤ h (τ r) := by
    intro r hr
    obtain ⟨-, hd⟩ := hF r hr
    obtain ⟨hi1, -⟩ := hi_bounds r hr
    rw [hh, hτ]
    simp only []
    have hi : (⌊dnear ((r : ℝ) * β) / β⌋₊ : ℝ) * β ≤ dnear ((r : ℝ) * β) := by
      have hnn : (0 : ℝ) ≤ dnear ((r : ℝ) * β) / β := div_nonneg (abs_nonneg _) hβ0.le
      have := Nat.floor_le hnn
      rw [le_div_iff₀ hβ0] at this
      exact this
    have hi0 : (0 : ℝ) < ⌊dnear ((r : ℝ) * β) / β⌋₊ := by exact_mod_cast hi1
    rw [div_le_div_iff₀ (by linarith) hi0]
    linarith
  have hh0 : ∀ t, 0 ≤ h t := fun t => by rw [hh]; positivity
  calc ∑ r ∈ F, β / dnear ((r : ℝ) * β) ≤ ∑ r ∈ F, h (τ r) := Finset.sum_le_sum hpt
    _ = ∑ t ∈ F.image τ, h t := (Finset.sum_image hinj).symm
    _ ≤ ∑ t ∈ Finset.range K0 ×ˢ (Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 N, h t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
          exact hmaps r hr
        · intro t _ _; exact hh0 t
    _ = K0 * (2 * ∑ i ∈ Finset.Icc 1 N, 1 / (i : ℝ)) := by
        rw [hh]
        simp only [Finset.sum_product, Finset.sum_const, Finset.card_range, Finset.card_univ,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast
        try ring
    _ ≤ 2 * (n * β + 2) * (1 + Real.log (1 / (2 * β))) := by
        have hH : ∑ i ∈ Finset.Icc 1 N, 1 / (i : ℝ) = (harmonic N : ℝ) := by
          rw [sum_Icc_one_eq_sum_range (fun i => 1 / (i : ℝ)) N, harmonic]
          push_cast
          simp only [one_div]
        rw [hH]
        have h1 := harmonic_le_one_add_log N
        have h2 : Real.log N ≤ Real.log (1 / (2 * β)) :=
          Real.log_le_log (by exact_mod_cast hN1) hNle
        have hK0' : (K0 : ℝ) ≤ n * β + 2 := by
          rw [hK0]; push_cast
          linarith [Nat.floor_le (show (0 : ℝ) ≤ n * β by positivity)]
        have hHnn : (0 : ℝ) ≤ harmonic N := by
          rw [← hH]; exact Finset.sum_nonneg fun i _ => by positivity
        have hlog0 : 0 ≤ 1 + Real.log (1 / (2 * β)) := by
          have : 0 ≤ Real.log (1 / (2 * β)) := Real.log_nonneg (by linarith)
          linarith
        calc (K0 : ℝ) * (2 * (harmonic N : ℝ)) ≤ (n * β + 2) * (2 * (1 + Real.log (1 / (2 * β)))) :=
              mul_le_mul hK0' (by linarith) (by positivity) (by positivity)
          _ = 2 * (n * β + 2) * (1 + Real.log (1 / (2 * β))) := by ring

/-- The main term: `Λ(Y)/β = (Y/β) f(Y) ≤ (Y/β) K`, and `≤ (Y/β) log(2πY)` for `Y ≤ 1/2`. -/
theorem main_term {Y β : ℝ} (hY : 0 < Y) (hβ : 0 < β) :
    Λ Y / β ≤ Y / β * K ∧ (Y ≤ 1 / 2 → Λ Y / β ≤ Y / β * Real.log (2 * π * Y)) := by
  have hYne : Y ≠ 0 := hY.ne'
  have hβne : β ≠ 0 := hβ.ne'
  have hf : Λ Y / β = Y / β * f Y := by unfold f; field_simp <;> ring
  constructor
  · rw [hf]
    have hfK : f Y ≤ K := by
      rw [lemma_2_1.2.1]
      exact lemma_2_1.1.2 ⟨Y, hY, rfl⟩
    exact mul_le_mul_of_nonneg_left hfK (by positivity)
  · intro hY2
    have h1 := Hsud_nonneg_left hY hY2
    unfold Hsud at h1
    have h2 := L_le_log hY hY2
    have h3 : Λ Y ≤ Y * Real.log (2 * π * Y) := by nlinarith
    rw [show Y / β * Real.log (2 * π * Y) = (Y * Real.log (2 * π * Y)) / β by ring]
    exact div_le_div_of_nonneg_right h3 hβ.le

/-! ### Case S: the numerical input and the assembly -/

theorem eq_bound (q : ℕ) (hq : q ≤ 59) : 0 ≤ eq_ q ∧ eq_ q ≤ 160 := by
  unfold eq_
  have hterm : ∀ k ∈ Finset.Icc 1 ((q + 1) / 2),
      0 ≤ 1 / ((k : ℝ) - 3 / 4) + 1 / ((k : ℝ) - 1 / 4) ∧
      1 / ((k : ℝ) - 3 / 4) + 1 / ((k : ℝ) - 1 / 4) ≤ 16 / 3 := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have a1 : 1 / ((k : ℝ) - 3 / 4) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have a2 : 1 / ((k : ℝ) - 1 / 4) ≤ 4 / 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have b1 : 0 ≤ 1 / ((k : ℝ) - 3 / 4) := div_nonneg zero_le_one (by linarith)
    have b2 : 0 ≤ 1 / ((k : ℝ) - 1 / 4) := div_nonneg zero_le_one (by linarith)
    constructor <;> linarith
  constructor
  · exact Finset.sum_nonneg fun k hk => (hterm k hk).1
  · calc _ ≤ ∑ _k ∈ Finset.Icc 1 ((q + 1) / 2), (16 / 3 : ℝ) := Finset.sum_le_sum fun k hk => (hterm k hk).2
      _ = ((q + 1) / 2 : ℕ) * (16 / 3) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ 160 := by
          have : ((q + 1) / 2 : ℕ) ≤ 30 := by omega
          have : (((q + 1) / 2 : ℕ) : ℝ) ≤ 30 := by exact_mod_cast this
          linarith

/-- `x ↦ x(1 - log 2x)` is increasing on `[0, 1/2]`. -/
theorem xlog2x_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    x * (1 - Real.log (2 * x)) ≤ y * (1 - Real.log (2 * y)) := by
  have hy2 : Real.log (2 * y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left hy2 (show 0 ≤ y - x by linarith)
  rcases hx.lt_or_eq with hx0 | hx0
  · have hy0 : 0 < y := by linarith
    have hdiv : Real.log (2 * y) - Real.log (2 * x) = Real.log (y / x) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp <;> ring
    have hl := Real.log_le_sub_one_of_pos (show 0 < y / x by positivity)
    have h1 : x * (Real.log (2 * y) - Real.log (2 * x)) ≤ x * (y / x - 1) := by
      rw [hdiv]; exact mul_le_mul_of_nonneg_left hl hx0.le
    have h2 : x * (y / x - 1) = y - x := by field_simp <;> ring
    nlinarith [h1, h2, h3]
  · rw [← hx0]
    simp only [mul_zero, Real.log_zero, sub_zero, zero_mul]
    nlinarith [mul_le_mul_of_nonneg_left hy2 (show 0 ≤ y by linarith)]

/-! ### Certification of the Case S numerics

Each regime is covered by cells: `β ∈ (0, 1/401]` by a first cell `(0, 1/25664]` (where every
term is increasing in `β`) and 63 cells of width `1/25664`; `y ∈ [0.15, 1/2]` by 16 cells. On a
cell, increasing factors are evaluated at the right end and decreasing ones at the left end,
with the certified logarithm bounds `logUpG`. -/

/-- Every `t ∈ [0, T]` lies in some `[k, k+1]`, `k < T`. -/
theorem cover_int (t : ℝ) (T : ℕ) (hT : 1 ≤ T) (h0 : 0 ≤ t) (h1 : t ≤ T) :
    ∃ k : ℕ, k < T ∧ (k : ℝ) ≤ t ∧ t ≤ k + 1 := by
  refine ⟨min ⌊t⌋₊ (T - 1), by omega, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le h0)
  · rcases Nat.lt_or_ge ⌊t⌋₊ (T - 1) with h | h
    · rw [min_eq_left h.le]; exact (Nat.lt_floor_add_one t).le
    · rw [min_eq_right h, Nat.cast_sub hT]; push_cast; linarith

namespace CertS

def qeq (q : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 ((q + 1) / 2), (1 / ((k : ℚ) - 3 / 4) + 1 / ((k : ℚ) - 1 / 4))
def Klo : ℚ := 198607 / 1000000
def a5q (b : ℚ) : ℚ := min (5 * b) (b + 1 / 1000)
def a8q (b : ℚ) : ℚ := min (8 * b) (2 * b + 15 / 10000)
/-- `max 0 (x + 1)`, kept as a named function so that `push_cast` leaves it as one atom. -/
def pos1 (x : ℚ) : ℚ := max 0 (x + 1)

/-- Regime A on the cell `[b₁, b₂]`. -/
def RA (q : ℕ) (b1 b2 : ℚ) : ℚ :=
  Klo * (1 / q - 1) + (3 * a5q b2 * (logUpG (1 / (6 * b1)) + 1) + a8q b2 * Cert.l2hi +
    2 * ((q : ℚ) - 1) * a5q b2 * (1 + logUpG (1 / (2 * b1)))) / q +
    ((q : ℚ) - 1) * b2 / q * qeq q + ((q : ℚ) + 2) * Cert.l2hi / 2000 + 358 / 10000

/-- Regime A on the first cell `(0, b₁]`. -/
def RAt (q : ℕ) (b1 : ℚ) : ℚ :=
  Klo * (1 / q - 1) + (15 * b1 * (logUpG (1 / (6 * b1)) + 1) + 8 * b1 * Cert.l2hi +
    10 * ((q : ℚ) - 1) * b1 * (1 + logUpG (1 / (2 * b1)))) / q +
    ((q : ℚ) - 1) * b1 / q * qeq q + ((q : ℚ) + 2) * Cert.l2hi / 2000 + 358 / 10000

/-- Regime B on the cell `[y₁, y₂]`. -/
def RB (q : ℕ) (y1 y2 : ℚ) : ℚ :=
  Klo * (1 / q - 1) + (3 * (y2 + 2) * (logUpG 2000 / 2000 +
      pos1 (logUpG (1 / (6 * y1))) / 2000) +
    (2 * y2 + 3) * Cert.l2hi / 2000 +
    2 * ((q : ℚ) - 1) * (y2 + 2) * (logUpG 2000 / 2000 + (1 + logUpG (1 / (2 * y1))) / 2000)) / q +
    ((q : ℚ) - 1) * y2 / (2000 * q) * qeq q + ((q : ℚ) + 2) * Cert.l2hi / 2000 + 358 / 10000

def chkA : Bool :=
  (List.range 58).all fun i =>
    decide (RAt (i + 2) (1 / 25664) ≤ 0) &&
    (List.range 63).all fun k => decide (RA (i + 2) (((k : ℚ) + 1) / 25664) (((k : ℚ) + 2) / 25664) ≤ 0)

def chkB : Bool :=
  (List.range 58).all fun i =>
    (List.range 16).all fun k =>
      decide (RB (i + 2) (3 / 20 + 7 / 320 * (k : ℚ)) (3 / 20 + 7 / 320 * ((k : ℚ) + 1)) ≤ 0)

theorem cast_qeq (q : ℕ) : ((qeq q : ℚ) : ℝ) = eq_ q := by
  unfold qeq eq_
  push_cast
  try rfl

end CertS

theorem certS_A : CertS.chkA = true := by native_decide
theorem certS_B : CertS.chkB = true := by native_decide

/-- `log(1/(c x)) ≤ logUp(1/(c b))` for `0 < b ≤ x` (rational `b`, `c`). -/
theorem log_inv_le_logUp {x : ℝ} {b : ℚ} (hb : 0 < b) (hbx : (b : ℝ) ≤ x) (c : ℚ) (hc : 0 < c) :
    Real.log (1 / ((c : ℝ) * x)) ≤ ((logUpG (1 / (c * b)) : ℚ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h1 : Real.log (1 / ((c : ℝ) * x)) ≤ Real.log (((1 / (c * b) : ℚ) : ℝ)) := by
    have e : (((1 / (c * b) : ℚ)) : ℝ) = 1 / ((c : ℝ) * b) := by push_cast; ring
    rw [e]
    apply Real.log_le_log (one_div_pos.mpr (mul_pos hc' (lt_of_lt_of_le hb' hbx)))
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hbx hc'.le)
  exact h1.trans (log_le_logUpG _ (by positivity))

/-- `x(1 + log(1/(6x)))` is increasing on `[0, 1/6]`. -/
theorem xlog6_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 6) :
    x * (1 + Real.log (1 / (6 * x))) ≤ y * (1 + Real.log (1 / (6 * y))) := by
  have h := xlog2x_mono (by linarith : (0 : ℝ) ≤ 3 * x) (by linarith : 3 * x ≤ 3 * y) (by linarith)
  rw [show (2 : ℝ) * (3 * x) = 6 * x by ring, show (2 : ℝ) * (3 * y) = 6 * y by ring] at h
  rw [one_div, Real.log_inv, one_div, Real.log_inv]
  nlinarith

/-- `x(1 + log(1/(2x)))` is increasing on `[0, 1/2]`. -/
theorem xlog2_mono' {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    x * (1 + Real.log (1 / (2 * x))) ≤ y * (1 + Real.log (1 / (2 * y))) := by
  have h := xlog2x_mono hx hxy hy
  rw [one_div, Real.log_inv, one_div, Real.log_inv]
  nlinarith

set_option maxHeartbeats 4000000 in
theorem num_caseS_A (q : ℕ) (hq : 2 ≤ q) (hq' : q ≤ 59) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 401) :
    K / q + (3 * min (5 * β) (β + 0.001) * (Real.log (1 / (6 * β)) + 1) +
      min (8 * β) (2 * β + 0.0015) * Real.log 2 +
      2 * (q - 1) * min (5 * β) (β + 0.001) * (1 + Real.log (1 / (2 * β)))) / q +
      (q - 1) * β / q * eq_ q + (q + 2) * Real.log 2 / 2000 ≤ K - 0.0358 := by
  have hK := lemma_2_1.2.2.2.2.1
  have hl2 := (Cert.cast_l2).2
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨heq0, -⟩ := eq_bound q hq'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : 0 ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hKq : K * (1 / q - 1) ≤ 198607 / 1000000 * (1 / q - 1) := by
    have hKlo : (198607 / 1000000 : ℝ) ≤ K := by have h := hK.1; norm_num at h ⊢; linarith
    apply mul_le_mul_of_nonpos_right hKlo
    have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one hq0]; exact_mod_cast (show 1 ≤ q by omega)
    linarith
  have hℓ6 : 0 ≤ Real.log (1 / (6 * β)) + 1 := by
    have : 1 ≤ 1 / (6 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith [Real.log_nonneg this]
  have hℓ2 : 0 ≤ 1 + Real.log (1 / (2 * β)) := by
    have : 1 ≤ 1 / (2 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith [Real.log_nonneg this]
  have ha50 : 0 ≤ min (5 * β) (β + 0.001) := le_min (by linarith) (by linarith)
  have ha80 : 0 ≤ min (8 * β) (2 * β + 0.0015) := le_min (by linarith) (by linarith)
  have hl2q : ((q : ℝ) + 2) * Real.log 2 / 2000 ≤ ((q : ℝ) + 2) * ((Cert.l2hi : ℚ) : ℝ) / 2000 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl2.le (by positivity)) (by norm_num)
  -- the certificate for this `q`
  have hc := certS_A
  unfold CertS.chkA at hc
  rw [List.all_eq_true] at hc
  have hcq := hc (q - 2) (List.mem_range.mpr (by omega))
  rw [show q - 2 + 2 = q by omega, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcq
  obtain ⟨htail, hcells⟩ := hcq
  have hgoal : K * (1 / q - 1) + (3 * min (5 * β) (β + 0.001) * (Real.log (1 / (6 * β)) + 1) +
      min (8 * β) (2 * β + 0.0015) * Real.log 2 +
      2 * (q - 1) * min (5 * β) (β + 0.001) * (1 + Real.log (1 / (2 * β)))) / q +
      (q - 1) * β / q * eq_ q + (q + 2) * Real.log 2 / 2000 + 0.0358 ≤ 0 := by
    rcases le_or_lt β (1 / 25664) with hβt | hβt
    · -- the first cell: every term increasing in `β`
      obtain ⟨b, hb⟩ : ∃ b : ℚ, b = 1 / 25664 := ⟨_, rfl⟩
      rw [← hb] at htail
      have hbR : ((b : ℚ) : ℝ) = 1 / 25664 := by rw [hb]; norm_num
      have hb0 : (0 : ℚ) < b := by rw [hb]; norm_num
      have h := (Rat.cast_le (K := ℝ)).mpr htail
      simp only [CertS.RAt, CertS.Klo] at h
      push_cast at h
      rw [CertS.cast_qeq] at h
      have hβb : β ≤ (b : ℝ) := by rw [hbR]; exact hβt
      have hbs : (b : ℝ) ≤ 1 / 12 := by rw [hbR]; norm_num
      have hm6 := xlog6_mono hβ0.le hβb (by linarith)
      have hm2 := xlog2_mono' hβ0.le hβb (by linarith)
      have l6 := log_inv_le_logUp (x := (b : ℝ)) (b := b) hb0 le_rfl 6 (by norm_num)
      have l2' := log_inv_le_logUp (x := (b : ℝ)) (b := b) hb0 le_rfl 2 (by norm_num)
      push_cast at l6 l2'
      have hbn : (0 : ℝ) ≤ b := by exact_mod_cast hb0.le
      have t1 : 3 * min (5 * β) (β + 0.001) * (Real.log (1 / (6 * β)) + 1) ≤
          15 * (b : ℝ) * (((logUpG (1 / (6 * b)) : ℚ) : ℝ) + 1) := by
        have g1 := mul_le_mul_of_nonneg_right (min_le_left (5 * β) (β + 0.001)) hℓ6
        have g2 := mul_le_mul_of_nonneg_left l6 hbn
        linarith only [g1, g2, hm6]
      have t2 : 2 * ((q : ℝ) - 1) * min (5 * β) (β + 0.001) * (1 + Real.log (1 / (2 * β))) ≤
          10 * ((q : ℝ) - 1) * (b : ℝ) * (1 + ((logUpG (1 / (2 * b)) : ℚ) : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right (min_le_left (5 * β) (β + 0.001)) hℓ2
        have h2 := mul_le_mul_of_nonneg_left l2' hbn
        have h3 : min (5 * β) (β + 0.001) * (1 + Real.log (1 / (2 * β))) ≤
            5 * ((b : ℝ) * (1 + ((logUpG (1 / (2 * b)) : ℚ) : ℝ))) := by
          linarith only [h1, h2, hm2]
        have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * ((q : ℝ) - 1) by linarith)
        linarith only [h4]
      have t3 : min (8 * β) (2 * β + 0.0015) * Real.log 2 ≤ 8 * (b : ℝ) * ((Cert.l2hi : ℚ) : ℝ) :=
        mul_le_mul ((min_le_left _ _).trans (by linarith)) hl2.le hl20 (by positivity)
      have t4 : ((q : ℝ) - 1) * β / q * eq_ q ≤ ((q : ℝ) - 1) * (b : ℝ) / q * eq_ q :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβb hq1) hq0.le) heq0
      have tsum := div_le_div_of_nonneg_right (add_le_add (add_le_add t1 t3) t2) hq0.le
      linarith
    · -- a cell `[(k+1)/25664, (k+2)/25664]`
      have ht0 : 0 ≤ β * 25664 - 1 := by linarith
      have ht1 : β * 25664 - 1 ≤ (63 : ℕ) := by push_cast; linarith
      obtain ⟨k, hk, hk1, hk2⟩ := cover_int (β * 25664 - 1) 63 (by norm_num) ht0 ht1
      have hR := hcells k (List.mem_range.mpr hk)
      rw [decide_eq_true_eq] at hR
      obtain ⟨b1, hb1⟩ : ∃ b : ℚ, b = ((k : ℚ) + 1) / 25664 := ⟨_, rfl⟩
      obtain ⟨b2, hb2⟩ : ∃ b : ℚ, b = ((k : ℚ) + 2) / 25664 := ⟨_, rfl⟩
      rw [← hb1, ← hb2] at hR
      have h := (Rat.cast_le (K := ℝ)).mpr hR
      simp only [CertS.RA, CertS.Klo] at h
      push_cast at h
      rw [CertS.cast_qeq] at h
      have hb1R : ((b1 : ℚ) : ℝ) = ((k : ℝ) + 1) / 25664 := by rw [hb1]; push_cast; ring
      have hb2R : ((b2 : ℚ) : ℝ) = ((k : ℝ) + 2) / 25664 := by rw [hb2]; push_cast; ring
      have hb10 : (0 : ℚ) < b1 := by rw [hb1]; positivity
      have hβ1' : ((b1 : ℚ) : ℝ) ≤ β := by rw [hb1R, div_le_iff₀ (by norm_num)]; linarith
      have hβ2' : β ≤ ((b2 : ℚ) : ℝ) := by rw [hb2R, le_div_iff₀ (by norm_num)]; linarith
      have l6 := log_inv_le_logUp (x := β) (b := b1) hb10 hβ1' 6 (by norm_num)
      have l2' := log_inv_le_logUp (x := β) (b := b1) hb10 hβ1' 2 (by norm_num)
      push_cast at l6 l2'
      -- the rational `min`s stay atoms `↑(a5q b2)`, `↑(a8q b2)` (as in `h`)
      have ha5 : min (5 * β) (β + 0.001) ≤ ((CertS.a5q b2 : ℚ) : ℝ) := by
        unfold CertS.a5q; push_cast; exact min_le_min (by linarith) (by linarith)
      have ha8 : min (8 * β) (2 * β + 0.0015) ≤ ((CertS.a8q b2 : ℚ) : ℝ) := by
        unfold CertS.a8q; push_cast; exact min_le_min (by linarith) (by linarith)
      have t1 := mul_le_mul ha5 (by linarith : Real.log (1 / (6 * β)) + 1 ≤
        ((logUpG (1 / (6 * b1)) : ℚ) : ℝ) + 1) hℓ6 (ha50.trans ha5)
      have t2 := mul_le_mul ha5 (by linarith : 1 + Real.log (1 / (2 * β)) ≤
        1 + ((logUpG (1 / (2 * b1)) : ℚ) : ℝ)) hℓ2 (ha50.trans ha5)
      have t2' := mul_le_mul_of_nonneg_left t2 (show (0 : ℝ) ≤ 2 * ((q : ℝ) - 1) by linarith)
      have t3 := mul_le_mul ha8 hl2.le hl20 (ha80.trans ha8)
      have t4 : ((q : ℝ) - 1) * β / q * eq_ q ≤ ((q : ℝ) - 1) * ((b2 : ℚ) : ℝ) / q * eq_ q :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβ2' hq1) hq0.le) heq0
      have tsum := div_le_div_of_nonneg_right
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left t1 (by norm_num : (0 : ℝ) ≤ 3)) t3) t2')
        hq0.le
      -- explicit combination (each equality checked by `ring`)
      have hsum := add_le_add (add_le_add (add_le_add hKq tsum) t4) hl2q
      refine le_trans (le_of_eq ?_)
        (le_trans (add_le_add_right hsum (358 / 10000 : ℝ)) (le_trans (le_of_eq ?_) h))
      · ring
      · ring
  have e : K / q = K * (1 / q - 1) + K := by ring
  linarith

set_option maxHeartbeats 4000000 in
theorem num_caseS_B (q : ℕ) (hq : 2 ≤ q) (hq' : q ≤ 59) (y : ℝ) (hy0 : 0.15 ≤ y) (hy1 : y ≤ 1 / 2) :
    max 0 (min K (Real.log (2 * π * y))) / q +
      (3 * (y + 2) * (Real.log 2000 / 2000 + max 0 (Real.log (1 / (6 * y)) + 1) / 2000) +
        (2 * y + 3) * Real.log 2 / 2000 +
        2 * (q - 1) * (y + 2) * (Real.log 2000 / 2000 + (1 + Real.log (1 / (2 * y))) / 2000)) / q +
      (q - 1) * y / (2000 * q) * eq_ q + (q + 2) * Real.log 2 / 2000 ≤ K - 0.0358 := by
  have hK := lemma_2_1.2.2.2.2.1
  have hl2 := (Cert.cast_l2).2
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨heq0, -⟩ := eq_bound q hq'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : 0 ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hKq : K * (1 / q - 1) ≤ 198607 / 1000000 * (1 / q - 1) := by
    have hKlo : (198607 / 1000000 : ℝ) ≤ K := by have h := hK.1; norm_num at h ⊢; linarith
    apply mul_le_mul_of_nonpos_right hKlo
    have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one hq0]; exact_mod_cast (show 1 ≤ q by omega)
    linarith
  have hμ : max 0 (min K (Real.log (2 * π * y))) / q ≤ K / q :=
    div_le_div_of_nonneg_right (max_le (by linarith [hK.1]) (min_le_left _ _)) hq0.le
  -- the cell
  have ht0 : 0 ≤ (y - 0.15) * (320 / 7) := by nlinarith
  have ht1 : (y - 0.15) * (320 / 7) ≤ (16 : ℕ) := by push_cast; nlinarith
  obtain ⟨k, hk, hk1, hk2⟩ := cover_int ((y - 0.15) * (320 / 7)) 16 (by norm_num) ht0 ht1
  have hc := certS_B
  unfold CertS.chkB at hc
  rw [List.all_eq_true] at hc
  have hcq := hc (q - 2) (List.mem_range.mpr (by omega))
  rw [show q - 2 + 2 = q by omega, List.all_eq_true] at hcq
  have hR := hcq k (List.mem_range.mpr hk)
  rw [decide_eq_true_eq] at hR
  obtain ⟨y1, hy1d⟩ : ∃ z : ℚ, z = 3 / 20 + 7 / 320 * (k : ℚ) := ⟨_, rfl⟩
  obtain ⟨y2, hy2d⟩ : ∃ z : ℚ, z = 3 / 20 + 7 / 320 * ((k : ℚ) + 1) := ⟨_, rfl⟩
  rw [← hy1d, ← hy2d] at hR
  have h := (Rat.cast_le (K := ℝ)).mpr hR
  simp only [CertS.RB, CertS.Klo] at h
  push_cast at h
  rw [CertS.cast_qeq] at h
  have hy1R : ((y1 : ℚ) : ℝ) = 3 / 20 + 7 / 320 * (k : ℝ) := by rw [hy1d]; push_cast; ring
  have hy2R : ((y2 : ℚ) : ℝ) = 3 / 20 + 7 / 320 * ((k : ℝ) + 1) := by rw [hy2d]; push_cast; ring
  have hy10 : (0 : ℚ) < y1 := by rw [hy1d]; positivity
  have hyl : ((y1 : ℚ) : ℝ) ≤ y := by rw [hy1R]; nlinarith
  have hyu : y ≤ ((y2 : ℚ) : ℝ) := by rw [hy2R]; nlinarith
  have l6 := log_inv_le_logUp (x := y) (b := y1) hy10 hyl 6 (by norm_num)
  have l2' := log_inv_le_logUp (x := y) (b := y1) hy10 hyl 2 (by norm_num)
  have l2000 := log_le_logUpG 2000 (by norm_num)
  push_cast at l6 l2' l2000
  have hy2n : (0 : ℝ) ≤ ((y2 : ℚ) : ℝ) + 2 := by linarith
  have h2y : 0 ≤ 1 + Real.log (1 / (2 * y)) := by
    have : 1 ≤ 1 / (2 * y) := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith [Real.log_nonneg this]
  have hlm0 : 0 ≤ Real.log 2000 / 2000 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have f1 : Real.log 2000 / 2000 + max 0 (Real.log (1 / (6 * y)) + 1) / 2000 ≤
      ((logUpG 2000 : ℚ) : ℝ) / 2000 + ((CertS.pos1 (logUpG (1 / (6 * y1))) : ℚ) : ℝ) / 2000 := by
    have hp : max 0 (Real.log (1 / (6 * y)) + 1) ≤ ((CertS.pos1 (logUpG (1 / (6 * y1))) : ℚ) : ℝ) := by
      unfold CertS.pos1; push_cast
      exact max_le_max le_rfl (by linarith)
    linarith [hp, l2000]
  have f2 : Real.log 2000 / 2000 + (1 + Real.log (1 / (2 * y))) / 2000 ≤
      ((logUpG 2000 : ℚ) : ℝ) / 2000 + (1 + ((logUpG (1 / (2 * y1)) : ℚ) : ℝ)) / 2000 := by
    linarith
  have hf10 : 0 ≤ Real.log 2000 / 2000 + max 0 (Real.log (1 / (6 * y)) + 1) / 2000 := by
    have := le_max_left 0 (Real.log (1 / (6 * y)) + 1)
    have : 0 ≤ max 0 (Real.log (1 / (6 * y)) + 1) / 2000 := div_nonneg this (by norm_num)
    linarith
  have hf20 : 0 ≤ Real.log 2000 / 2000 + (1 + Real.log (1 / (2 * y))) / 2000 := by
    have : 0 ≤ (1 + Real.log (1 / (2 * y))) / 2000 := div_nonneg h2y (by norm_num)
    linarith
  have t1 := mul_le_mul (by linarith : y + 2 ≤ ((y2 : ℚ) : ℝ) + 2) f1 hf10 hy2n
  have t2 := mul_le_mul (by linarith : y + 2 ≤ ((y2 : ℚ) : ℝ) + 2) f2 hf20 hy2n
  have t2' := mul_le_mul_of_nonneg_left t2 (show (0 : ℝ) ≤ 2 * ((q : ℝ) - 1) by linarith)
  have t3 : (2 * y + 3) * Real.log 2 / 2000 ≤ (2 * ((y2 : ℚ) : ℝ) + 3) * ((Cert.l2hi : ℚ) : ℝ) / 2000 :=
    div_le_div_of_nonneg_right (mul_le_mul (by linarith) hl2.le hl20 (by linarith)) (by norm_num)
  have t4 : ((q : ℝ) - 1) * y / (2000 * q) * eq_ q ≤ ((q : ℝ) - 1) * ((y2 : ℚ) : ℝ) / (2000 * q) * eq_ q :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyu hq1) (by positivity)) heq0
  have hl2q : ((q : ℝ) + 2) * Real.log 2 / 2000 ≤ ((q : ℝ) + 2) * ((Cert.l2hi : ℚ) : ℝ) / 2000 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl2.le (by positivity)) (by norm_num)
  have tsum := div_le_div_of_nonneg_right
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left t1 (by norm_num : (0 : ℝ) ≤ 3)) t3) t2')
    hq0.le
  -- explicit combination (each equality checked by `ring`)
  rw [← sub_nonpos]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hμ tsum) t4) hl2q) hKq
  refine le_trans (le_of_eq ?_)
    (le_trans (add_le_add_right hsum (-(K * (1 / (q : ℝ) - 1)) - K + 358 / 10000))
      (le_trans (le_of_eq ?_) h))
  · ring
  · ring


/-- `X ≤ m (X / 2000)` for `X ≥ 0` and `m ≥ 2000`. -/
theorem le_mul_div_2000 {X m : ℝ} (hX : 0 ≤ X) (hm : 2000 ≤ m) : X ≤ m * (X / 2000) := by
  have e : m * (X / 2000) = (m / 2000) * X := by ring
  rw [e]
  exact le_mul_of_one_le_left hX (by rw [le_div_iff₀ (by norm_num)]; linarith)

set_option maxHeartbeats 8000000 in
theorem caseS (m : ℕ) (hm : 2000 ≤ m) (q : ℕ) (hq : 2 ≤ q) (hq' : q ≤ 59) (p : ℤ)
    (hp : Int.gcd p q = 1) (a β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 401) (ha : q * a - p = β) :
    sudler m a ≤ Real.exp ((K - 0.0358) * m - 3 * Real.log 2) := by
  classical
  have hπ := Real.pi_pos
  have hπ6 := Real.pi_lt_d6
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqR2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqR59 : (q : ℝ) ≤ 59 := by exact_mod_cast hq'
  have hM : (2000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hK := lemma_2_1.2.2.2.2.1
  obtain ⟨heq0, heq1⟩ := eq_bound q hq'
  -- notation
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = m / q := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = m / q * q := ⟨_, rfl⟩
  have hBn : n = B * q := by rw [hn, hB]
  have hnm : n ≤ m := by rw [hn]; exact Nat.div_mul_le_self m q
  have hB1 : 1 ≤ B := by rw [hB]; exact (Nat.one_le_div_iff (by omega)).mpr (by omega)
  have hn1 : 1 ≤ n := by rw [hBn]; nlinarith
  have hnR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hBR : (B : ℝ) * q = n := by rw [hBn]; push_cast; ring
  have hBm : (B : ℝ) ≤ m / q := by rw [le_div_iff₀ hq0, hBR]; exact hnR
  have ht : ((m % q : ℕ) : ℝ) ≤ q - 1 := by
    have : m % q < q := Nat.mod_lt m (by omega)
    have : ((m % q : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast this
    linarith
  have hq1 : 0 ≤ (q : ℝ) - 1 := by linarith
  have hβne : β ≠ 0 := hβ0.ne'
  have hmne : (m : ℝ) ≠ 0 := hm0.ne'
  have hc0 : 0 < (q - 1) * β := by nlinarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ r ∈ Finset.Icc 1 n, Λc ((q - 1) * β) (r * β) := ⟨_, rfl⟩
  have hEq : Eq_ q ((q - 1) * β / q) = (q - 1) * β * eq_ q := by
    unfold Eq_; field_simp <;> ring
  -- the block bound
  have hblk := caseS_blocks m q hq hq' p hp a β hβ0 hβ1 ha
  rw [hEq, ← hn, ← hS, ← hB] at hblk
  have h2t : (2 : ℝ) ^ (m % q) = Real.exp ((m % q : ℕ) * Real.log 2) := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 ^ (m % q) by positivity), Real.log_pow]
  rw [h2t, ← Real.exp_add] at hblk
  refine hblk.trans (Real.exp_le_exp.mpr ?_)
  -- common bounds
  have hEterm : (B : ℝ) * ((q - 1) * β * eq_ q) ≤ m * ((q - 1) * β / q * eq_ q) := by
    have h0 : 0 ≤ (q - 1) * β * eq_ q := mul_nonneg (mul_nonneg hq1 hβ0.le) heq0
    calc (B : ℝ) * ((q - 1) * β * eq_ q) ≤ m / q * ((q - 1) * β * eq_ q) :=
          mul_le_mul_of_nonneg_right hBm h0
      _ = m * ((q - 1) * β / q * eq_ q) := by ring
  have htlog : ((m % q : ℕ) : ℝ) * Real.log 2 ≤ (q - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_right ht hl2
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = m * β := ⟨_, rfl⟩
  have hY : (n : ℝ) * β ≤ y := by rw [hy]; exact mul_le_mul_of_nonneg_right hnR hβ0.le
  have hY0 : 0 < (n : ℝ) * β := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    exact mul_pos (by linarith) hβ0
  rcases le_or_lt y 0.15 with hys | hyl
  · -- `y ≤ 0.15`: every `Λ_c(c, rβ) ≤ log(2π(y + c)) ≤ 0`
    have hS0 : S ≤ 0 := by
      rw [hS]
      apply Finset.sum_nonpos
      intro r hr
      have hr' := Finset.mem_Icc.mp hr
      refine (Λc_le_log hc0).trans (Real.log_nonpos
        (mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) hc0.le)) ?_)
      have hd : dnear ((r : ℝ) * β) ≤ (r : ℝ) * β := by
        have := round_le ((r : ℝ) * β) 0
        simp only [Int.cast_zero, sub_zero] at this
        rw [abs_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) * β by positivity)] at this
        exact this
      have hrn : (r : ℝ) * β ≤ n * β :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr'.2) hβ0.le
      have hcy : (q - 1) * β ≤ 0.005 := by
        have hb2 : β * 2000 ≤ β * m := mul_le_mul_of_nonneg_left hM hβ0.le
        have hq58 : ((q : ℝ) - 1) * β ≤ 58 * β :=
          mul_le_mul_of_nonneg_right (by linarith only [hqR59]) hβ0.le
        linarith only [hys, hy, hb2, hq58]
      have hs : dnear ((r : ℝ) * β) + (q - 1) * β ≤ 0.155 := by
        linarith only [hd, hrn, hY, hys, hcy]
      have hpis := mul_le_mul_of_nonneg_left hs hπ.le
      linarith only [hpis, hπ6]
    have h1 : (1 / q) * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hS0
    have h2 : (B : ℝ) * ((q - 1) * β * eq_ q) ≤ 0.15 * 160 := by
      calc (B : ℝ) * ((q - 1) * β * eq_ q) ≤ m * ((q - 1) * β / q * eq_ q) := hEterm
        _ = y * ((q - 1) / q) * eq_ q := by rw [hy]; ring
        _ ≤ 0.15 * 1 * 160 := by
            apply mul_le_mul (mul_le_mul hys (by rw [div_le_one hq0]; linarith)
              (div_nonneg hq1 hq0.le) (by norm_num)) heq1 heq0 (by norm_num)
        _ = 0.15 * 160 := by ring
    have h3 : (q - 1) * Real.log 2 ≤ 58 * 0.6931471808 := by
      have hl := Real.log_two_lt_d9
      exact mul_le_mul (by linarith only [hqR59]) hl.le hl2 (by norm_num)
    have h4 : (0.198607 - 0.0358) * 2000 - 3 * 0.6931471808 ≤ (K - 0.0358) * m - 3 * Real.log 2 := by
      have hl := Real.log_two_lt_d9
      have hKm := mul_le_mul_of_nonneg_right
        (show (0.198607 : ℝ) - 0.0358 ≤ K - 0.0358 by linarith [hK.1]) hm0.le
      linarith only [hKm, hM, hl]
    linarith
  -- `y > 0.15`: near points contribute `≤ 0`, far points by Lemma 2.3(b) and `harmonic_far`
  obtain ⟨Fr, hFr⟩ : ∃ Fr : Finset ℕ, Fr = (Finset.Icc 1 n).filter (fun r : ℕ => β ≤ dnear (r * β)) :=
    ⟨_, rfl⟩
  have hnear : ∀ r ∈ (Finset.Icc 1 n).filter (fun r : ℕ => ¬ (β ≤ dnear (r * β))),
      Λc ((q - 1) * β) (r * β) ≤ 0 := by
    intro r hr
    rw [Finset.mem_filter] at hr
    push_neg at hr
    refine (Λc_le_log hc0).trans (Real.log_nonpos
      (mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) hc0.le)) ?_)
    have : 2 * π * (dnear ((r : ℝ) * β) + (q - 1) * β) ≤ 2 * π * (q * β) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [hr.2]
    have hqb : (q : ℝ) * β ≤ 59 / 401 := by
      calc (q : ℝ) * β ≤ 59 * (1 / 401) := mul_le_mul hqR59 hβ1 hβ0.le (by norm_num)
        _ = 59 / 401 := by ring
    have hpq := mul_le_mul_of_nonneg_left hqb hπ.le
    linarith only [this, hpq, hπ6]
  have hfar : ∀ r ∈ Fr, Λc ((q - 1) * β) (r * β) ≤ L (r * β) + (q - 1) * (β / dnear (r * β)) := by
    intro r hr
    rw [hFr, Finset.mem_filter] at hr
    have hd : 0 < dnear ((r : ℝ) * β) := lt_of_lt_of_le hβ0 hr.2
    have := Λc_le_far (c := (q - 1) * β) hc0.le hd
    rw [show (q - 1 : ℝ) * β / dnear ((r : ℝ) * β) = (q - 1) * (β / dnear ((r : ℝ) * β)) by ring] at this
    exact this
  have hSsplit : S ≤ ∑ r ∈ Fr, L (r * β) + (q - 1) * ∑ r ∈ Fr, β / dnear (r * β) := by
    rw [hS, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun r => β ≤ dnear (r * β)),
      ← hFr, Finset.mul_sum, ← Finset.sum_add_distrib]
    have h1 := Finset.sum_le_sum hfar
    have h2 := Finset.sum_nonpos hnear
    linarith
  have hL := far_L_sum n hn1 β hβ0 (by linarith)
  rw [← hFr] at hL
  have hH := harmonic_far n β hβ0 (by linarith) Fr (fun r hr => by
    rw [hFr, Finset.mem_filter] at hr; exact ⟨(Finset.mem_Icc.mp hr.1).2, hr.2⟩)
  obtain ⟨hmainK, hmainL⟩ := main_term hY0 hβ0
  have hnβ : (n : ℝ) * β / β = n := by field_simp <;> ring
  rw [hnβ] at hmainK
  -- the logarithms
  have hℓ6 : Real.log (1 / (6 * β)) = Real.log m + Real.log (1 / (6 * y)) := by
    rw [hy, ← Real.log_mul hm0.ne' (show (1 : ℝ) / (6 * (m * β)) ≠ 0 by positivity)]
    congr 1; field_simp <;> ring
  have hℓ2 : Real.log (1 / (2 * β)) = Real.log m + Real.log (1 / (2 * y)) := by
    rw [hy, ← Real.log_mul hm0.ne' (show (1 : ℝ) / (2 * (m * β)) ≠ 0 by positivity)]
    congr 1; field_simp <;> ring
  have hℓ6pos : 0 ≤ Real.log (1 / (6 * β)) + 1 := by
    have : 1 ≤ 1 / (6 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith [Real.log_nonneg this]
  have hℓ2pos : 0 ≤ 1 + Real.log (1 / (2 * β)) := by
    have : 1 ≤ 1 / (2 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith [Real.log_nonneg this]
  have hlogm : Real.log m ≤ m * (Real.log 2000 / 2000) := by
    have h := Real.log_div_self_antitoneOn (show Real.exp 1 ≤ (2000 : ℝ) by
        have := Real.exp_one_lt_d9; linarith) (show Real.exp 1 ≤ (m : ℝ) by
        have := Real.exp_one_lt_d9; linarith) hM
    try simp only [] at h
    rw [div_le_div_iff₀ hm0 (by norm_num)] at h
    linarith only [h]
  -- `S ≤ Λ(nβ)/β + errors`
  have hSb : S ≤ Λ (n * β) / β + 3 * (n * β + 2) * (Real.log (1 / (6 * β)) + 1) +
      (2 * (n * β) + 3) * Real.log 2 + (q - 1) * (2 * (n * β + 2) * (1 + Real.log (1 / (2 * β)))) := by
    have := mul_le_mul_of_nonneg_left hH hq1
    linarith
  rcases le_or_lt y (1 / 2) with hyB | hyA
  · -- regime B: `0.15 < y ≤ 1/2`
    have hnum := num_caseS_B q hq hq' y hyl.le hyB
    have hYh : (n : ℝ) * β ≤ 1 / 2 := hY.trans hyB
    have hmain := hmainL hYh
    rw [hnβ] at hmain
    -- `Λ(nβ)/β ≤ m μ`
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = max 0 (min K (Real.log (2 * π * y))) := ⟨_, rfl⟩
    have hμ0 : 0 ≤ μ := by rw [hμ]; exact le_max_left _ _
    have hlogY : Real.log (2 * π * (n * β)) ≤ Real.log (2 * π * y) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hY (by positivity))
    have hΛμ : Λ (n * β) / β ≤ m * μ := by
      rcases le_or_lt K (Real.log (2 * π * y)) with h1 | h1
      · have : μ = K := by rw [hμ, min_eq_left h1]; exact max_eq_right (by linarith [hK.1])
        rw [this]
        have hnK := mul_le_mul_of_nonneg_right hnR (by linarith [hK.1] : (0 : ℝ) ≤ K)
        linarith only [hmainK, hnK]
      · rcases le_or_lt 0 (Real.log (2 * π * y)) with h2 | h2
        · have : μ = Real.log (2 * π * y) := by rw [hμ, min_eq_right h1.le]; exact max_eq_right h2
          rw [this]
          have g1 := mul_le_mul_of_nonneg_left hlogY (show (0 : ℝ) ≤ n by positivity)
          have g2 := mul_le_mul_of_nonneg_right hnR h2
          linarith only [hmain, g1, g2]
        · have g0 : Real.log (2 * π * (n * β)) < 0 := lt_of_le_of_lt hlogY h2
          have g1 := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ n by positivity) g0.le
          have g2 := mul_nonneg hm0.le hμ0
          linarith only [hmain, g1, g2]
    -- the error terms, per unit `m`
    have hy0 : 0 < y := by linarith
    have hℓ6m : Real.log (1 / (6 * β)) + 1 ≤
        m * (Real.log 2000 / 2000 + max 0 (Real.log (1 / (6 * y)) + 1) / 2000) := by
      rw [hℓ6]
      have hin : Real.log (1 / (6 * y)) + 1 ≤ m * (max 0 (Real.log (1 / (6 * y)) + 1) / 2000) := by
        have hmax := le_max_right 0 (Real.log (1 / (6 * y)) + 1)
        have hmax0 := le_max_left 0 (Real.log (1 / (6 * y)) + 1)
        have := le_mul_div_2000 hmax0 hM
        linarith only [hmax, this]
      linarith only [hlogm, hin]
    have hℓ2m : 1 + Real.log (1 / (2 * β)) ≤
        m * (Real.log 2000 / 2000 + (1 + Real.log (1 / (2 * y))) / 2000) := by
      rw [hℓ2]
      have hpos : 0 ≤ 1 + Real.log (1 / (2 * y)) := by
        have : 1 ≤ 1 / (2 * y) := by rw [le_div_iff₀ (by positivity)]; linarith
        linarith [Real.log_nonneg this]
      have hin : 1 + Real.log (1 / (2 * y)) ≤ m * ((1 + Real.log (1 / (2 * y))) / 2000) :=
        le_mul_div_2000 hpos hM
      linarith only [hlogm, hin]
    have hY2 : (n : ℝ) * β + 2 ≤ y + 2 := by linarith
    have hE2 : (B : ℝ) * ((q - 1) * β * eq_ q) ≤ m * ((q - 1) * y / (2000 * q) * eq_ q) := by
      refine hEterm.trans ?_
      have e : (m : ℝ) * ((q - 1) * β / q * eq_ q) = (q - 1) * y / q * eq_ q := by rw [hy]; ring
      rw [e]
      have h0 : 0 ≤ (q - 1) * y / q * eq_ q :=
        mul_nonneg (div_nonneg (mul_nonneg hq1 hy0.le) hq0.le) heq0
      have e2 : (m : ℝ) * ((q - 1) * y / (2000 * q) * eq_ q) = (m / 2000) * ((q - 1) * y / q * eq_ q) := by
        ring
      rw [e2]
      have : (1 : ℝ) ≤ m / 2000 := by rw [le_div_iff₀ (by norm_num)]; linarith
      exact le_mul_of_one_le_left h0 this
    have hlin : (2 * ((n : ℝ) * β) + 3) * Real.log 2 ≤ m * ((2 * y + 3) * Real.log 2 / 2000) := by
      have : (2 * ((n : ℝ) * β) + 3) * Real.log 2 ≤ (2 * y + 3) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hl2
      have : (2 * y + 3) * Real.log 2 ≤ m * ((2 * y + 3) * Real.log 2 / 2000) := by
        have h0 : 0 ≤ (2 * y + 3) * Real.log 2 := mul_nonneg (by linarith) hl2
        exact le_mul_div_2000 h0 hM
      linarith
    have hT6 : 3 * ((n : ℝ) * β + 2) * (Real.log (1 / (6 * β)) + 1) ≤
        m * (3 * (y + 2) * (Real.log 2000 / 2000 + max 0 (Real.log (1 / (6 * y)) + 1) / 2000)) := by
      have g := mul_le_mul hY2 hℓ6m hℓ6pos (by linarith)
      linarith only [g]
    have hT2 : (q - 1) * (2 * ((n : ℝ) * β + 2) * (1 + Real.log (1 / (2 * β)))) ≤
        m * (2 * (q - 1) * (y + 2) * (Real.log 2000 / 2000 + (1 + Real.log (1 / (2 * y))) / 2000)) := by
      have g1 := mul_le_mul hY2 hℓ2m hℓ2pos (by linarith)
      have g2 := mul_le_mul_of_nonneg_left g1 (show (0 : ℝ) ≤ 2 * (q - 1) by linarith)
      linarith only [g2]
    have hrem : (q - 1) * Real.log 2 + 3 * Real.log 2 ≤ m * ((q + 2) * Real.log 2 / 2000) := by
      have h0 : 0 ≤ (q + 2) * Real.log 2 := mul_nonneg (by positivity) hl2
      have g := le_mul_div_2000 h0 hM
      linarith only [g]
    have hnum' := mul_le_mul_of_nonneg_left hnum hm0.le
    have hSq : (1 / q) * S ≤ (1 / q) * (m * μ + m * (3 * (y + 2) * (Real.log 2000 / 2000 +
        max 0 (Real.log (1 / (6 * y)) + 1) / 2000)) + m * ((2 * y + 3) * Real.log 2 / 2000) +
        m * (2 * (q - 1) * (y + 2) * (Real.log 2000 / 2000 + (1 + Real.log (1 / (2 * y))) / 2000))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [← hμ] at hnum'
    have hdist : (1 / q) * (m * μ + m * (3 * (y + 2) * (Real.log 2000 / 2000 +
        max 0 (Real.log (1 / (6 * y)) + 1) / 2000)) + m * ((2 * y + 3) * Real.log 2 / 2000) +
        m * (2 * (q - 1) * (y + 2) * (Real.log 2000 / 2000 + (1 + Real.log (1 / (2 * y))) / 2000))) =
        m * (μ / q + (3 * (y + 2) * (Real.log 2000 / 2000 + max 0 (Real.log (1 / (6 * y)) + 1) / 2000) +
        (2 * y + 3) * Real.log 2 / 2000 +
        2 * (q - 1) * (y + 2) * (Real.log 2000 / 2000 + (1 + Real.log (1 / (2 * y))) / 2000)) / q) := by
      ring
    linarith
  · -- regime A: `y > 1/2`
    have hnum := num_caseS_A q hq hq' β hβ0 hβ1
    obtain ⟨a5, ha5⟩ : ∃ a5 : ℝ, a5 = min (5 * β) (β + 0.001) := ⟨_, rfl⟩
    obtain ⟨a8, ha8⟩ : ∃ a8 : ℝ, a8 = min (8 * β) (2 * β + 0.0015) := ⟨_, rfl⟩
    rw [← ha5, ← ha8] at hnum
    have h2m : 2 / (m : ℝ) ≤ 4 * β := by
      rw [div_le_iff₀ hm0]; linarith only [hyA, hy]
    have h2m' : 2 / (m : ℝ) ≤ 0.001 := by
      rw [div_le_iff₀ hm0]; linarith only [hM]
    have hY2 : (n : ℝ) * β + 2 ≤ m * a5 := by
      rw [ha5, mul_min_of_nonneg _ _ hm0.le]
      apply le_min
      · have e2 : (m : ℝ) * (2 / m) = 2 := by field_simp <;> ring
        linarith only [hY, hy, e2, mul_le_mul_of_nonneg_left h2m hm0.le]
      · have e2 : (m : ℝ) * (2 / m) = 2 := by field_simp <;> ring
        linarith only [hY, hy, e2, mul_le_mul_of_nonneg_left h2m' hm0.le]
    have hY3 : 2 * ((n : ℝ) * β) + 3 ≤ m * a8 := by
      rw [ha8, mul_min_of_nonneg _ _ hm0.le]
      apply le_min
      · have e2 : (m : ℝ) * (2 / m) = 2 := by field_simp <;> ring
        linarith only [hY, hy, e2, mul_le_mul_of_nonneg_left h2m hm0.le]
      · have e2 : (m : ℝ) * (2 / m) = 2 := by field_simp <;> ring
        linarith only [hY, hy, e2, mul_le_mul_of_nonneg_left h2m' hm0.le]
    have hmainm : Λ (n * β) / β ≤ m * K := by
      have hnK := mul_le_mul_of_nonneg_right hnR (by linarith [hK.1] : (0 : ℝ) ≤ K)
      linarith only [hmainK, hnK]
    have hT6 : 3 * ((n : ℝ) * β + 2) * (Real.log (1 / (6 * β)) + 1) ≤
        m * (3 * a5 * (Real.log (1 / (6 * β)) + 1)) := by
      have g := mul_le_mul_of_nonneg_right hY2 hℓ6pos
      linarith only [g]
    have hT3 : (2 * ((n : ℝ) * β) + 3) * Real.log 2 ≤ m * (a8 * Real.log 2) := by
      have g := mul_le_mul_of_nonneg_right hY3 hl2
      linarith only [g]
    have hT2 : (q - 1) * (2 * ((n : ℝ) * β + 2) * (1 + Real.log (1 / (2 * β)))) ≤
        m * (2 * (q - 1) * a5 * (1 + Real.log (1 / (2 * β)))) := by
      have g1 := mul_le_mul_of_nonneg_right hY2 hℓ2pos
      have g2 := mul_le_mul_of_nonneg_left g1 (show (0 : ℝ) ≤ 2 * (q - 1) by linarith)
      linarith only [g2]
    have hrem : (q - 1) * Real.log 2 + 3 * Real.log 2 ≤ m * ((q + 2) * Real.log 2 / 2000) := by
      have h0 : 0 ≤ (q + 2) * Real.log 2 := mul_nonneg (by positivity) hl2
      have g := le_mul_div_2000 h0 hM
      linarith only [g]
    have hnum' := mul_le_mul_of_nonneg_left hnum hm0.le
    have hSq : (1 / q) * S ≤ (1 / q) * (m * K + m * (3 * a5 * (Real.log (1 / (6 * β)) + 1)) +
        m * (a8 * Real.log 2) + m * (2 * (q - 1) * a5 * (1 + Real.log (1 / (2 * β))))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdist : (1 / q) * (m * K + m * (3 * a5 * (Real.log (1 / (6 * β)) + 1)) +
        m * (a8 * Real.log 2) + m * (2 * (q - 1) * a5 * (1 + Real.log (1 / (2 * β))))) =
        m * (K / q + (3 * a5 * (Real.log (1 / (6 * β)) + 1) + a8 * Real.log 2 +
          2 * (q - 1) * a5 * (1 + Real.log (1 / (2 * β)))) / q) := by
      ring
    linarith


/-- The Sudler product is even in `α`. -/
theorem sudler_neg (m : ℕ) (α : ℝ) : sudler m (-α) = sudler m α := by
  unfold sudler
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [show π * r * -α = -(π * r * α) by ring, Real.sin_neg, mul_neg, abs_neg]

/-- Proposition 5.1, large angles `0.02 ≤ α ≤ 1/2`. -/
theorem prop_5_1_large' (m : ℕ) (hm : 2000 ≤ m) (α : ℝ) (h1 : 0.02 ≤ α) (h2 : α ≤ 1 / 2) :
    sudler m α ≤ Real.exp ((K - 0.0358) * m - 3 * Real.log 2) := by
  obtain ⟨q, p, a, ha, hq2, hq400, hp, hβ0, hβ1⟩ := dirichlet_400 α h1 h2
  have hsa : sudler m α = sudler m a := by
    rcases ha with rfl | rfl
    · rfl
    · rw [sudler_neg]
  rw [hsa]
  rcases hβ0.lt_or_eq with hpos | hzero
  · rcases le_or_lt 60 q with hL | hS
    · exact caseL m hm q hL hq400 p hp a (q * a - p) hpos.le hβ1 rfl
    · exact caseS m hm q hq2 (by omega) p hp a (q * a - p) hpos hβ1 rfl
  · -- `β = 0`: the factor `r = q` vanishes
    have hzero' : (q : ℝ) * a = p := by linarith
    have : sudler m a = 0 := by
      unfold sudler
      apply Finset.prod_eq_zero (i := q) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [show π * (q : ℝ) * a = (p : ℝ) * π by rw [mul_assoc, hzero']; ring, Real.sin_int_mul_pi]
      simp
    rw [this]
    positivity

end MaxCoeff.Analytic
