import OMAStatements.S_mo_86833_c2

-- Problem: mo-86833-c2
-- Upstream: open-math-agents statements/mo-86833-c2.lean (declaration OMA.S_mo_86833_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
We prove the circle-method orthogonality identity by expanding `(genFun P k α)^s` over
`Fin s → Finset.Icc 1 P` and integrating `addChar (α * m)` on `[0, 1]`, and we prove the
major-arc approximation bound by splitting `[0, P]` into `P / q` full blocks of length `q`
plus a remainder tail of length `P % q < q`.
-/

namespace OMA.P1

open OMA.S_mo_86833_c2

private lemma addChar_add (x y : ℝ) : addChar (x + y) = addChar x * addChar y := by
  unfold addChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma addChar_zero : addChar 0 = 1 := by
  simp [addChar]

private lemma addChar_int (m : ℤ) : addChar (m : ℝ) = 1 := by
  unfold addChar
  have h : (2 : ℂ) * Real.pi * Complex.I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma norm_addChar (t : ℝ) : ‖addChar t‖ = 1 := by
  unfold addChar
  have h : (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_addChar_sub (x y : ℝ) : ‖addChar x - addChar y‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : addChar x - addChar y = addChar y * (addChar (x - y) - 1) := by
    rw [mul_sub, mul_one, ← addChar_add, add_sub_cancel]
  rw [h1, norm_mul, norm_addChar, one_mul]
  unfold addChar
  have h2 : (2 : ℂ) * Real.pi * Complex.I * ((x - y : ℝ) : ℂ) =
      ((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h2]
  set θ : ℝ := 2 * Real.pi * (x - y)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact h1.cexp
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I)
      MeasureTheory.volume 0 θ := by
    have hcont : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I) := by
      fun_prop
    exact hcont.intervalIntegrable 0 θ
  have hftc : ∫ t in (0 : ℝ)..θ, Complex.exp ((t : ℂ) * Complex.I) * Complex.I =
      Complex.exp ((θ : ℂ) * Complex.I) - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [← hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := (0 : ℝ)) (b := θ)
    (f := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I) (fun t _ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  simpa [θ, abs_mul, abs_of_nonneg hpi] using hle

private lemma continuous_addChar_mul_pow (β : ℝ) (k : ℕ) :
    Continuous (fun γ : ℝ => addChar (β * γ ^ k)) := by
  unfold addChar
  fun_prop

private lemma integral_addChar_int (m : ℤ) :
    ∫ α in (0 : ℝ)..1, addChar (α * (m : ℝ)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [addChar_zero]
  · rw [if_neg hm]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hmC
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun α : ℝ => Complex.exp (c * (α : ℂ)) / c) (addChar (x * (m : ℝ))) x := by
      intro x _
      have h1 : HasDerivAt (fun α : ℝ => c * (α : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 : HasDerivAt (fun α : ℝ => Complex.exp (c * (α : ℂ)))
          (Complex.exp (c * (x : ℂ)) * c) x := h1.cexp
      have h3 := h2.div_const c
      refine h3.congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc]
      unfold addChar
      congr 1
      dsimp [c]
      push_cast
      ring
    have hint : IntervalIntegrable (fun α : ℝ => addChar (α * (m : ℝ))) MeasureTheory.volume 0 1 :=
      (continuous_addChar_mul_pow (m : ℝ) 1 |>.comp continuous_id).congr (fun α => by simp [mul_comm])
        |>.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp (c * (1 : ℂ)) = 1 := by
      dsimp [c]
      have : (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) * 1 = (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [mul_one] at hexp1
    simp [hexp1, div_eq_mul_inv]

private lemma part1 (k s P n : ℕ) :
    ∫ α in (0 : ℝ)..1, (genFun P k α) ^ s * addChar (-α * n) = (reprCount s k P n : ℂ) := by
  have hexp : ∀ α : ℝ, (genFun P k α) ^ s * addChar (-α * n) =
      ∑ t : Fin s → Finset.Icc 1 P,
        addChar (α * (((((∑ i : Fin s, ((t i).val) ^ k : ℕ) : ℤ) - (n : ℤ)) : ℤ) : ℝ)) := by
    intro α
    have hgen : genFun P k α = ∑ x : Finset.Icc 1 P, addChar (α * (x.val : ℝ) ^ k) := by
      unfold genFun
      exact (Finset.sum_coe_sort (Finset.Icc 1 P) (fun x => addChar (α * (x : ℝ) ^ k))).symm
    rw [hgen, Fintype.sum_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hprod : (∏ i : Fin s, addChar (α * ((t i).val : ℝ) ^ k)) =
        addChar (∑ i : Fin s, α * ((t i).val : ℝ) ^ k) := by
      unfold addChar
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum]
    rw [hprod, ← addChar_add]
    congr 1
    rw [← Finset.mul_sum]
    push_cast
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_addChar_int]
    have hcard : (∑ t : Fin s → Finset.Icc 1 P,
        (if (((∑ i : Fin s, ((t i).val) ^ k : ℕ) : ℤ) - (n : ℤ)) = 0 then (1 : ℂ) else 0)) =
        ((Finset.univ.filter fun t : Fin s → Finset.Icc 1 P => ∑ i, ((t i).val) ^ k = n).card : ℂ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hiff : (((∑ i : Fin s, ((t i).val) ^ k : ℕ) : ℤ) - (n : ℤ) = 0) ↔
          (∑ i : Fin s, ((t i).val) ^ k = n) := by
        rw [sub_eq_zero, Nat.cast_inj]
      by_cases h1 : (((∑ i : Fin s, ((t i).val) ^ k : ℕ) : ℤ) - (n : ℤ) = 0)
      · rw [if_pos h1, if_pos (hiff.mp h1), Nat.cast_one]
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h)), Nat.cast_zero]
    rw [hcard]
    congr 1
    unfold reprCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro t _
    have hcont : Continuous (fun α : ℝ =>
        addChar (α * (((((∑ i : Fin s, ((t i).val) ^ k : ℕ) : ℤ) - (n : ℤ)) : ℤ) : ℝ))) := by
      unfold addChar; fun_prop
    exact hcont.intervalIntegrable 0 1

private lemma pow_sub_le_mul (k : ℕ) {a b M : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (haM : a ≤ M) (hbM : b ≤ M) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * M ^ (k - 1) * |a - b| := by
  cases k with
  | zero => simp
  | succ k =>
    have hsub : a ^ (k + 1) - b ^ (k + 1) =
        (a - b) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
      simpa [mul_comm] using (geom_sum₂_mul a b (k + 1)).symm
    rw [hsub, abs_mul, Nat.add_sub_cancel]
    have hsum : |∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)| ≤
        ((k + 1 : ℕ) : ℝ) * M ^ k := by
      calc |∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)|
          ≤ ∑ i ∈ Finset.range (k + 1), |a ^ i * b ^ (k - i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (k + 1), M ^ k := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_range] at hi
            have hnn : 0 ≤ a ^ i * b ^ (k - i) := by positivity
            rw [abs_of_nonneg hnn]
            have hM0 : 0 ≤ M := le_trans ha0 haM
            calc a ^ i * b ^ (k - i) ≤ M ^ i * M ^ (k - i) :=
                  mul_le_mul (pow_le_pow_left₀ ha0 haM i) (pow_le_pow_left₀ hb0 hbM (k - i))
                    (by positivity) (by positivity)
              _ = M ^ (i + (k - i)) := (pow_add M i (k - i)).symm
              _ = M ^ k := by congr 1; omega
        _ = ((k + 1 : ℕ) : ℝ) * M ^ k := by simp
    calc |a - b| * |∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)|
        ≤ |a - b| * (((k + 1 : ℕ) : ℝ) * M ^ k) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = ((k + 1 : ℕ) : ℝ) * M ^ k * |a - b| := by ring

private lemma addChar_arith_mod (k q : ℕ) (a : ℤ) (hq : 1 ≤ q) (x y : ℕ)
    (hmod : x % q = y % q) :
    addChar ((a : ℝ) * (x : ℝ) ^ k / q) = addChar ((a : ℝ) * (y : ℝ) ^ k / q) := by
  have hpow : x ^ k % q = y ^ k % q := by
    rw [Nat.pow_mod, hmod, ← Nat.pow_mod]
  have hdvd : (q : ℤ) ∣ ((x ^ k : ℕ) : ℤ) - ((y ^ k : ℕ) : ℤ) := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
    have hx : ((x ^ k : ℕ) : ℤ) % (q : ℤ) = ((x ^ k % q : ℕ) : ℤ) := by
      exact_mod_cast (Int.natCast_emod (x ^ k) q).symm
    have hy : ((y ^ k : ℕ) : ℤ) % (q : ℤ) = ((y ^ k % q : ℕ) : ℤ) := by
      exact_mod_cast (Int.natCast_emod (y ^ k) q).symm
    rw [hx, hy, hpow, sub_self, Int.zero_emod]
  rcases hdvd with ⟨d, hd⟩
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hdiff : (a : ℝ) * (x : ℝ) ^ k / q = (a : ℝ) * (y : ℝ) ^ k / q + ((a * d : ℤ) : ℝ) := by
    have hdR : (x : ℝ) ^ k - (y : ℝ) ^ k = (q : ℝ) * (d : ℝ) := by
      exact_mod_cast hd
    have hxR : (x : ℝ) ^ k = (y : ℝ) ^ k + (q : ℝ) * (d : ℝ) := by linarith
    push_cast
    rw [hxR]
    field_simp [hqR]
  rw [hdiff, addChar_add, addChar_int, mul_one]

private lemma arithFactor_shift (k q : ℕ) (a : ℤ) (hq : 1 ≤ q) (m : ℕ) :
    ∑ r ∈ Finset.range q, addChar ((a : ℝ) * ((m * q + r + 1 : ℕ) : ℝ) ^ k / q) =
      arithFactor k q a := by
  unfold arithFactor
  refine Finset.sum_bij (fun r _ => (m * q + r + 1) % q) ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_range] at hr₁ hr₂
    have h1 : (r₁ + 1) % q = (r₂ + 1) % q := by
      simpa [Nat.add_assoc, Nat.mul_add_mod_self_right, Nat.add_mod] using heq
    by_cases h1lt : r₁ + 1 < q <;> by_cases h2lt : r₂ + 1 < q
    · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at h1; omega
    · have : r₂ + 1 = q := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt h1lt] at h1; omega
    · have : r₁ + 1 = q := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2lt] at h1; omega
    · omega
  · intro s hs
    rw [Finset.mem_range] at hs
    by_cases hs0 : s = 0
    · refine ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have : m * q + (q - 1) + 1 = (m + 1) * q := by rw [Nat.succ_mul]; omega
      rw [this, Nat.mul_mod_left, hs0]
    · refine ⟨s - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have : m * q + (s - 1) + 1 = m * q + s := by omega
      rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs]
  · intro r _
    exact addChar_arith_mod k q a hq (m * q + r + 1) ((m * q + r + 1) % q) (Nat.mod_mod _ _).symm

private lemma part2 (k P q : ℕ) (a : ℤ) (β : ℝ) (hq : 1 ≤ q) :
    ‖genFun P k ((a : ℝ) / q + β) -
      (q : ℂ)⁻¹ * arithFactor k q a * archFactor P k β‖ ≤
      2 * (q : ℝ) + 4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ k * (q : ℝ) := by
  let M := P / q
  let R := P % q
  have hP_eq : P = M * q + R := (Nat.div_add_mod P q).symm.trans (by ring)
  have hR_lt : R < q := Nat.mod_lt P (by omega)
  have hqR : (0 : ℝ) < q := by positivity
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Split genFun into M blocks of length q plus remainder R
  have hgen_split : genFun P k ((a : ℝ) / q + β) =
      (∑ m ∈ Finset.range M, ∑ r ∈ Finset.range q,
        addChar (((a : ℝ) / q + β) * ((m * q + r + 1 : ℕ) : ℝ) ^ k)) +
      (∑ r ∈ Finset.range R,
        addChar (((a : ℝ) / q + β) * ((M * q + r + 1 : ℕ) : ℝ) ^ k)) := by
    unfold genFun
    have hIcc : Finset.Icc 1 P = (Finset.range P).image (· + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨y, hy, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
    rw [hP_eq, Finset.sum_range_add]
    congr 1
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
  -- Split archFactor into M blocks of length q plus remainder [M*q, P]
  have harch_split : archFactor P k β =
      (∑ m ∈ Finset.range M, ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ),
        addChar (β * γ ^ k)) +
      (∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)) := by
    unfold archFactor
    have hint : ∀ u v : ℝ, IntervalIntegrable (fun γ : ℝ => addChar (β * γ ^ k))
        MeasureTheory.volume u v := fun u v =>
      (continuous_addChar_mul_pow β k).intervalIntegrable u v
    have hsum : ∑ m ∈ Finset.range M, ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ),
        addChar (β * γ ^ k) = ∫ γ in (0 : ℝ)..((M * q : ℕ) : ℝ), addChar (β * γ ^ k) := by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih,
          intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    rw [hsum, intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  -- Bound each full block m < M
  have hblock : ∀ m ∈ Finset.range M,
      ‖(∑ r ∈ Finset.range q, addChar (((a : ℝ) / q + β) * ((m * q + r + 1 : ℕ) : ℝ) ^ k)) -
        (q : ℂ)⁻¹ * arithFactor k q a *
          (∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), addChar (β * γ ^ k))‖ ≤
        2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [← arithFactor_shift k q a hq m, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hterm : ∀ r ∈ Finset.range q,
        ‖addChar (((a : ℝ) / q + β) * ((m * q + r + 1 : ℕ) : ℝ) ^ k) -
          (q : ℂ)⁻¹ * addChar ((a : ℝ) * ((m * q + r + 1 : ℕ) : ℝ) ^ k / q) *
            (∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), addChar (β * γ ^ k))‖ ≤
          2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) := by
      intro r hr
      rw [Finset.mem_range] at hr
      set x : ℕ := m * q + r + 1
      have hsplit : addChar (((a : ℝ) / q + β) * (x : ℝ) ^ k) =
          addChar ((a : ℝ) * (x : ℝ) ^ k / q) * addChar (β * (x : ℝ) ^ k) := by
        rw [← addChar_add]; congr 1; ring
      rw [hsplit]
      have hfac : addChar ((a : ℝ) * (x : ℝ) ^ k / q) * addChar (β * (x : ℝ) ^ k) -
          (q : ℂ)⁻¹ * addChar ((a : ℝ) * (x : ℝ) ^ k / q) *
            (∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), addChar (β * γ ^ k)) =
          addChar ((a : ℝ) * (x : ℝ) ^ k / q) *
            ((q : ℂ)⁻¹ * ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ),
              (addChar (β * (x : ℝ) ^ k) - addChar (β * γ ^ k))) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((continuous_addChar_mul_pow β k).intervalIntegrable _ _)]
        rw [intervalIntegral.integral_const]
        have hlen : (((m + 1) * q : ℕ) : ℝ) - ((m * q : ℕ) : ℝ) = (q : ℝ) := by
          push_cast; ring
        rw [hlen, Complex.real_smul, Complex.ofReal_natCast]
        field_simp [hqC]
      rw [hfac, norm_mul, norm_addChar, one_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have hle_int : ((m * q : ℕ) : ℝ) ≤ (((m + 1) * q : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right q (Nat.le_succ m)
      have hx_ge : ((m * q : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show m * q ≤ x by omega)
      have hx_le : (x : ℝ) ≤ (((m + 1) * q : ℕ) : ℝ) := by
        exact_mod_cast (show x ≤ (m + 1) * q by rw [Nat.succ_mul]; omega)
      have hx_leP : (x : ℝ) ≤ (P : ℝ) := by
        have h1 : x ≤ (m + 1) * q := by rw [Nat.succ_mul]; omega
        have h2 : (m + 1) * q ≤ M * q := Nat.mul_le_mul_right q hm
        exact_mod_cast (show x ≤ P by omega)
      have hbound_pt : ∀ γ ∈ Set.Ioc ((m * q : ℕ) : ℝ) (((m + 1) * q : ℕ) : ℝ),
          ‖addChar (β * (x : ℝ) ^ k) - addChar (β * γ ^ k)‖ ≤
            2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) := by
        intro γ hγ
        have hγ0 : 0 ≤ γ := le_trans (Nat.cast_nonneg _) (le_of_lt hγ.1)
        have hγP : γ ≤ (P : ℝ) := le_trans hγ.2 (by
          have : (m + 1) * q ≤ M * q := Nat.mul_le_mul_right q hm
          exact_mod_cast (show (m + 1) * q ≤ P by omega))
        have hdiff_γ : |(x : ℝ) - γ| ≤ (q : ℝ) := by
          rw [abs_le]
          have hlen : (((m + 1) * q : ℕ) : ℝ) - ((m * q : ℕ) : ℝ) = (q : ℝ) := by push_cast; ring
          constructor <;> linarith [hγ.1, hγ.2]
        calc ‖addChar (β * (x : ℝ) ^ k) - addChar (β * γ ^ k)‖
            ≤ 2 * Real.pi * |β * (x : ℝ) ^ k - β * γ ^ k| := norm_addChar_sub _ _
          _ = 2 * Real.pi * (|β| * |(x : ℝ) ^ k - γ ^ k|) := by rw [← mul_sub, abs_mul]
          _ ≤ 2 * Real.pi * (|β| * ((k : ℝ) * (P : ℝ) ^ (k - 1) * |(x : ℝ) - γ|)) := by
              gcongr
              exact pow_sub_le_mul k (Nat.cast_nonneg x) hγ0 hx_leP hγP
          _ ≤ 2 * Real.pi * (|β| * ((k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ))) := by gcongr
          _ = 2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) := by ring
      have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := ((m * q : ℕ) : ℝ)) (b := (((m + 1) * q : ℕ) : ℝ))
        (C := 2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ))
        (fun γ hγ => hbound_pt γ (by rwa [Set.uIoc_of_le hle_int] at hγ))
      have hlen : |(((m + 1) * q : ℕ) : ℝ) - ((m * q : ℕ) : ℝ)| = (q : ℝ) := by
        have : (((m + 1) * q : ℕ) : ℝ) - ((m * q : ℕ) : ℝ) = (q : ℝ) := by push_cast; ring
        rw [this, abs_of_pos hqR]
      rw [hlen] at hint_bound
      calc (q : ℝ)⁻¹ * ‖∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ),
            (addChar (β * (x : ℝ) ^ k) - addChar (β * γ ^ k))‖
          ≤ (q : ℝ)⁻¹ * (2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) * (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hint_bound (by positivity)
        _ = 2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) := by
            field_simp [ne_of_gt hqR]
    calc ‖∑ r ∈ Finset.range q, _‖
        ≤ ∑ r ∈ Finset.range q, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range q, (2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2 := by
          simp [Finset.sum_const]; ring
  -- Bound the remainder tail
  have htail_disc : ‖∑ r ∈ Finset.range R,
      addChar (((a : ℝ) / q + β) * ((M * q + r + 1 : ℕ) : ℝ) ^ k)‖ ≤ (q : ℝ) := by
    calc ‖∑ r ∈ Finset.range R, addChar (((a : ℝ) / q + β) * ((M * q + r + 1 : ℕ) : ℝ) ^ k)‖
        ≤ ∑ r ∈ Finset.range R, ‖addChar (((a : ℝ) / q + β) * ((M * q + r + 1 : ℕ) : ℝ) ^ k)‖ :=
          norm_sum_le _ _
      _ = (R : ℝ) := by simp [norm_addChar]
      _ ≤ (q : ℝ) := by exact_mod_cast le_of_lt hR_lt
  have htail_cont : ‖(q : ℂ)⁻¹ * arithFactor k q a *
      (∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k))‖ ≤ (q : ℝ) := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have harith : ‖arithFactor k q a‖ ≤ (q : ℝ) := by
      unfold arithFactor
      calc ‖∑ r ∈ Finset.range q, addChar ((a : ℝ) * (r : ℝ) ^ k / q)‖
          ≤ ∑ r ∈ Finset.range q, ‖addChar ((a : ℝ) * (r : ℝ) ^ k / q)‖ := norm_sum_le _ _
        _ = (q : ℝ) := by simp [norm_addChar]
    have hint_tail : ‖∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)‖ ≤ (q : ℝ) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := ((M * q : ℕ) : ℝ)) (b := (P : ℝ)) (f := fun γ => addChar (β * γ ^ k))
        (fun γ _ => by rw [norm_addChar])
      have hlen : |(P : ℝ) - ((M * q : ℕ) : ℝ)| = (R : ℝ) := by
        have : (P : ℝ) - ((M * q : ℕ) : ℝ) = (R : ℝ) := by
          have : (P : ℝ) = ((M * q : ℕ) : ℝ) + (R : ℝ) := by exact_mod_cast hP_eq
          linarith
        rw [this, abs_of_nonneg (Nat.cast_nonneg R)]
      rw [hlen, one_mul] at h1
      exact le_trans h1 (by exact_mod_cast le_of_lt hR_lt)
    have hqinv : (q : ℝ)⁻¹ * ‖arithFactor k q a‖ ≤ 1 := by
      calc (q : ℝ)⁻¹ * ‖arithFactor k q a‖ ≤ (q : ℝ)⁻¹ * (q : ℝ) :=
            mul_le_mul_of_nonneg_left harith (by positivity)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hqR)
    calc (q : ℝ)⁻¹ * ‖arithFactor k q a‖ * ‖∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)‖
        ≤ 1 * (q : ℝ) := mul_le_mul hqinv hint_tail (norm_nonneg _) zero_le_one
      _ = (q : ℝ) := one_mul _
  -- Combine all pieces
  rw [hgen_split, harch_split, mul_add, Finset.mul_sum]
  have hrearr :
      (∑ m ∈ Finset.range M, ∑ r ∈ Finset.range q,
          addChar (((a : ℝ) / q + β) * ((m * q + r + 1 : ℕ) : ℝ) ^ k)) +
        (∑ r ∈ Finset.range R,
          addChar (((a : ℝ) / q + β) * ((M * q + r + 1 : ℕ) : ℝ) ^ k)) -
      ((∑ m ∈ Finset.range M, (q : ℂ)⁻¹ * arithFactor k q a *
          ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), addChar (β * γ ^ k)) +
        (q : ℂ)⁻¹ * arithFactor k q a *
          ∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)) =
      (∑ m ∈ Finset.range M,
        ((∑ r ∈ Finset.range q,
            addChar (((a : ℝ) / q + β) * ((m * q + r + 1 : ℕ) : ℝ) ^ k)) -
          (q : ℂ)⁻¹ * arithFactor k q a *
            ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), addChar (β * γ ^ k))) +
      ((∑ r ∈ Finset.range R,
          addChar (((a : ℝ) / q + β) * ((M * q + r + 1 : ℕ) : ℝ) ^ k)) -
        (q : ℂ)⁻¹ * arithFactor k q a *
          ∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrearr]
  have hblocks_sum : ‖∑ m ∈ Finset.range M,
      ((∑ r ∈ Finset.range q,
          addChar (((a : ℝ) / q + β) * ((m * q + r + 1 : ℕ) : ℝ) ^ k)) -
        (q : ℂ)⁻¹ * arithFactor k q a *
          ∫ γ in ((m * q : ℕ) : ℝ)..(((m + 1) * q : ℕ) : ℝ), addChar (β * γ ^ k))‖ ≤
      4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ k * (q : ℝ) := by
    calc ‖∑ m ∈ Finset.range M, _‖
        ≤ ∑ m ∈ Finset.range M, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range M, (2 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) ^ 2) :=
          Finset.sum_le_sum hblock
      _ = 2 * Real.pi * |β| * (k : ℝ) * ((M * q : ℕ) : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) := by
          simp [Finset.sum_const]; ring
      _ ≤ 4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ k * (q : ℝ) := by
          cases k with
          | zero => simp
          | succ k =>
            have hMqP : ((M * q : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show M * q ≤ P by omega)
            have hpow : (P : ℝ) * (P : ℝ) ^ k = (P : ℝ) ^ (k + 1) := by rw [pow_succ']
            have h1 : 2 * Real.pi * |β| * ((k + 1 : ℕ) : ℝ) * ((M * q : ℕ) : ℝ) * (P : ℝ) ^ k * (q : ℝ) ≤
                2 * Real.pi * |β| * ((k + 1 : ℕ) : ℝ) * (P : ℝ) * (P : ℝ) ^ k * (q : ℝ) := by gcongr
            have h2 : 0 ≤ 2 * Real.pi * |β| * ((k + 1 : ℕ) : ℝ) * (P : ℝ) ^ (k + 1) * (q : ℝ) := by positivity
            have h3 : 2 * Real.pi * |β| * ((k + 1 : ℕ) : ℝ) * (P : ℝ) * (P : ℝ) ^ k * (q : ℝ) =
                2 * Real.pi * |β| * ((k + 1 : ℕ) : ℝ) * (P : ℝ) ^ (k + 1) * (q : ℝ) := by
              rw [← hpow]; ring
            rw [Nat.add_sub_cancel]
            linarith
  have htail_both : ‖(∑ r ∈ Finset.range R,
      addChar (((a : ℝ) / q + β) * ((M * q + r + 1 : ℕ) : ℝ) ^ k)) -
      (q : ℂ)⁻¹ * arithFactor k q a *
        ∫ γ in ((M * q : ℕ) : ℝ)..(P : ℝ), addChar (β * γ ^ k)‖ ≤ 2 * (q : ℝ) := by
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ (q : ℝ) + (q : ℝ) := add_le_add htail_disc htail_cont
      _ = 2 * (q : ℝ) := by ring
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ 4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ k * (q : ℝ) + 2 * (q : ℝ) :=
        add_le_add hblocks_sum htail_both
    _ = 2 * (q : ℝ) + 4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ k * (q : ℝ) := by ring

theorem sol_aux :
    (∀ (k s P n : ℕ),
      ∫ α in (0 : ℝ)..1, (genFun P k α) ^ s * addChar (-α * n) =
        (reprCount s k P n : ℂ)) ∧
    (∀ (k P q : ℕ) (a : ℤ) (β : ℝ), 1 ≤ q →
      ‖genFun P k ((a : ℝ) / q + β) -
        (q : ℂ)⁻¹ * arithFactor k q a * archFactor P k β‖ ≤
        2 * (q : ℝ) + 4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ k * (q : ℝ)) :=
  ⟨part1, part2⟩


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_86833_c2.main := OMA.P1.sol_aux
