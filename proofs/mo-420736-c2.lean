import OMAStatements.S_mo_420736_c2

-- Problem: mo-420736-c2
-- Upstream: open-math-agents statements/mo-420736-c2.lean (declaration OMA.S_mo_420736_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
We prove the warped-product monotonicity obstruction via `monotoneOn_of_deriv_nonneg`,
verify `metricB r θ ^ 2 ≥ (r * sin θ)^2` algebraically, and compute the exact first and
second partial derivatives of `metricB` via `HasDerivAt` to sign `radialK` and evaluate
`tangentialK r (π / 2)`.
-/

namespace OMA.P1

open OMA.S_mo_420736_c2

private lemma hasDerivAt_g (r : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 3 * ((2 + t ^ 2) / (1 + t ^ 2)))
      (r ^ 2 * (6 + 7 * r ^ 2 + 3 * r ^ 4) / (1 + r ^ 2) ^ 2) r := by
  have hden : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hnum : HasDerivAt (fun t : ℝ => (2 : ℝ) + t ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_const r (2 : ℝ)).fun_add hsq
  have hden' : HasDerivAt (fun t : ℝ => (1 : ℝ) + t ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_const r (1 : ℝ)).fun_add hsq
  have hq : HasDerivAt (fun t : ℝ => (2 + t ^ 2) / (1 + t ^ 2))
      ((2 * r * (1 + r ^ 2) - (2 + r ^ 2) * (2 * r)) / (1 + r ^ 2) ^ 2) r :=
    hnum.fun_div hden' hden
  have hmul := h1.fun_mul hq
  exact hmul.congr_deriv (by field_simp [hden]; ring)

private lemma hasDerivAt_g' (r : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ 2 * (6 + 7 * s ^ 2 + 3 * s ^ 4) / (1 + s ^ 2) ^ 2)
      (2 * r * (6 + 8 * r ^ 2 + 9 * r ^ 4 + 3 * r ^ 6) / (1 + r ^ 2) ^ 3) r := by
  have hden : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
  have hden2 : ((1 : ℝ) + r ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * r ^ 3) r := by
    simpa using hasDerivAt_pow 4 r
  have h2 : HasDerivAt (fun s : ℝ => (6 : ℝ) + 7 * s ^ 2 + 3 * s ^ 4)
      (14 * r + 12 * r ^ 3) r := by
    have ha : HasDerivAt (fun s : ℝ => 7 * s ^ 2) (7 * (2 * r)) r := h1.const_mul 7
    have hb : HasDerivAt (fun s : ℝ => 3 * s ^ 4) (3 * (4 * r ^ 3)) r := h4.const_mul 3
    exact (((hasDerivAt_const r (6 : ℝ)).fun_add ha).fun_add hb).congr_deriv (by ring)
  have hnum := h1.fun_mul h2
  have h3 : HasDerivAt (fun s : ℝ => ((1 : ℝ) + s ^ 2) ^ 2)
      (2 * ((1 : ℝ) + r ^ 2) * (2 * r)) r := by
    have hbase : HasDerivAt (fun s : ℝ => (1 : ℝ) + s ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_add h1
    simpa [pow_one] using hbase.fun_pow 2
  exact (hnum.fun_div h3 hden2).congr_deriv (by field_simp [hden]; ring)

private lemma deriv_metricB_r (r θ : ℝ) :
    deriv (fun t => metricB t θ) r =
      Real.sin θ + (r ^ 2 * (6 + 7 * r ^ 2 + 3 * r ^ 4) / (1 + r ^ 2) ^ 2) * Real.sin θ ^ 3 := by
  have h1 : HasDerivAt (fun t : ℝ => t * Real.sin θ) (1 * Real.sin θ) r :=
    (hasDerivAt_id r).mul_const (Real.sin θ)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 3 * ((2 + t ^ 2) / (1 + t ^ 2)) * Real.sin θ ^ 3)
      ((r ^ 2 * (6 + 7 * r ^ 2 + 3 * r ^ 4) / (1 + r ^ 2) ^ 2) * Real.sin θ ^ 3) r :=
    (hasDerivAt_g r).mul_const (Real.sin θ ^ 3)
  simpa [metricB] using (h1.fun_add h2).deriv

private lemma deriv2_metricB_r (r θ : ℝ) :
    deriv (fun s => deriv (fun t => metricB t θ) s) r =
      (2 * r * (6 + 8 * r ^ 2 + 9 * r ^ 4 + 3 * r ^ 6) / (1 + r ^ 2) ^ 3) * Real.sin θ ^ 3 := by
  have hfun : (fun s => deriv (fun t => metricB t θ) s) =
      fun s => Real.sin θ + (s ^ 2 * (6 + 7 * s ^ 2 + 3 * s ^ 4) / (1 + s ^ 2) ^ 2) * Real.sin θ ^ 3 := by
    ext s; exact deriv_metricB_r s θ
  rw [hfun]
  have h := (hasDerivAt_const r (Real.sin θ)).fun_add ((hasDerivAt_g' r).mul_const (Real.sin θ ^ 3))
  simpa using h.deriv

private lemma deriv_metricB_theta (r θ : ℝ) :
    deriv (fun β => metricB r β) θ =
      r * Real.cos θ +
        r ^ 3 * ((2 + r ^ 2) / (1 + r ^ 2)) * (3 * Real.sin θ ^ 2 * Real.cos θ) := by
  have h1 : HasDerivAt (fun β => r * Real.sin β) (r * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul r
  have hsin3 : HasDerivAt (fun β => Real.sin β ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 3
  have h2 : HasDerivAt (fun β => r ^ 3 * ((2 + r ^ 2) / (1 + r ^ 2)) * Real.sin β ^ 3)
      (r ^ 3 * ((2 + r ^ 2) / (1 + r ^ 2)) * (3 * Real.sin θ ^ 2 * Real.cos θ)) θ :=
    hsin3.const_mul _
  simpa [metricB] using (h1.fun_add h2).deriv

private lemma deriv2_metricB_theta_pi_div_two (r : ℝ) :
    deriv (fun α => deriv (fun β => metricB r β) α) (Real.pi / 2) =
      -r - 3 * (r ^ 3 * ((2 + r ^ 2) / (1 + r ^ 2))) := by
  have hfun : (fun α => deriv (fun β => metricB r β) α) =
      fun α => r * Real.cos α +
        r ^ 3 * ((2 + r ^ 2) / (1 + r ^ 2)) * (3 * Real.sin α ^ 2 * Real.cos α) := by
    ext α; exact deriv_metricB_theta r α
  rw [hfun]
  set θ := Real.pi / 2
  have h1 : HasDerivAt (fun α => r * Real.cos α) (r * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul r
  have hsin2 : HasDerivAt (fun α => 3 * Real.sin α ^ 2)
      (3 * (2 * Real.sin θ * Real.cos θ)) θ := by
    have := (Real.hasDerivAt_sin θ).fun_pow 2
    simpa [pow_one] using this.const_mul 3
  have hprod : HasDerivAt (fun α => 3 * Real.sin α ^ 2 * Real.cos α)
      (3 * (2 * Real.sin θ * Real.cos θ) * Real.cos θ + 3 * Real.sin θ ^ 2 * (-Real.sin θ)) θ :=
    hsin2.fun_mul (Real.hasDerivAt_cos θ)
  have h2 := hprod.const_mul (r ^ 3 * ((2 + r ^ 2) / (1 + r ^ 2)))
  have hd := (h1.fun_add h2).deriv
  rw [hd]
  simp only [θ, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

theorem sol_aux :
    (∀ f : ℝ → ℝ, ContDiff ℝ 2 f → f 0 = 0 → deriv f 0 = 1 →
      (∀ r : ℝ, 0 < r → 0 < f r) →
      (∀ r : ℝ, 0 < r → -(deriv (deriv f) r) / f r ≤ 0) →
      (∀ r : ℝ, 0 ≤ r → 1 ≤ deriv f r) ∧
      (∀ r : ℝ, 0 < r → (1 - deriv f r ^ 2) / f r ^ 2 ≤ 0)) ∧
    (∀ r θ : ℝ, 0 ≤ metricB r θ ^ 2 - (r * Real.sin θ) ^ 2) ∧
    (∀ r θ u v : ℝ, 0 < r → 0 < Real.sin θ → (u ≠ 0 ∨ v ≠ 0) →
      0 < metricB r θ ∧ radialK r θ u v ≤ 0) ∧
    (∀ r : ℝ, 0 < r →
      tangentialK r (Real.pi / 2) =
        2 * r ^ 2 / ((r ^ 2 + 1) * (r ^ 4 + 3 * r ^ 2 + 1)) ∧
      0 < tangentialK r (Real.pi / 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf2 _ hf'0 hfpos hK
    have hf'1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf2).2.2
    have hmono : MonotoneOn (deriv f) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact hf'1.continuous.continuousOn
      · exact (hf'1.differentiable one_ne_zero).differentiableOn
      · intro r hr
        rw [interior_Ici] at hr
        have hfr : 0 < f r := hfpos r hr
        have hkr : -(deriv (deriv f) r) / f r ≤ 0 := hK r hr
        have hmul : -(deriv (deriv f) r) ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hkr (le_of_lt hfr)
          rwa [div_mul_cancel₀ _ (ne_of_gt hfr)] at this
        linarith
    have hge1 : ∀ r : ℝ, 0 ≤ r → 1 ≤ deriv f r := fun r hr => by
      have := hmono (Set.mem_Ici.mpr le_rfl) hr hr
      rwa [hf'0] at this
    refine ⟨hge1, fun r hr => ?_⟩
    have h1 : 1 ≤ deriv f r := hge1 r (le_of_lt hr)
    have hnum : 1 - deriv f r ^ 2 ≤ 0 := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  · intro r θ
    set c : ℝ := r ^ 2 * ((2 + r ^ 2) / (1 + r ^ 2)) * Real.sin θ ^ 2
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hB : metricB r θ ^ 2 - (r * Real.sin θ) ^ 2 = (r * Real.sin θ) ^ 2 * (2 * c + c ^ 2) := by
      unfold metricB; dsimp [c]; ring
    rw [hB]
    positivity
  · intro r θ u v hr hsin _
    have hBpos : 0 < metricB r θ := by
      unfold metricB
      positivity
    refine ⟨hBpos, ?_⟩
    unfold radialK
    rw [deriv2_metricB_r r θ]
    have hdd : 0 ≤ (2 * r * (6 + 8 * r ^ 2 + 9 * r ^ 4 + 3 * r ^ 6) / (1 + r ^ 2) ^ 3) *
        Real.sin θ ^ 3 := by positivity
    have hnum : -(v ^ 2 * metricB r θ *
        ((2 * r * (6 + 8 * r ^ 2 + 9 * r ^ 4 + 3 * r ^ 6) / (1 + r ^ 2) ^ 3) *
          Real.sin θ ^ 3)) ≤ 0 := by
      have : 0 ≤ v ^ 2 * metricB r θ *
          ((2 * r * (6 + 8 * r ^ 2 + 9 * r ^ 4 + 3 * r ^ 6) / (1 + r ^ 2) ^ 3) *
            Real.sin θ ^ 3) := by positivity
      linarith
    have hden : 0 ≤ u ^ 2 * r ^ 2 + v ^ 2 * metricB r θ ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum hden
  · intro r hr
    have hval : tangentialK r (Real.pi / 2) =
        2 * r ^ 2 / ((r ^ 2 + 1) * (r ^ 4 + 3 * r ^ 2 + 1)) := by
      unfold tangentialK
      rw [deriv2_metricB_theta_pi_div_two r, deriv_metricB_r r (Real.pi / 2)]
      unfold metricB
      simp only [Real.sin_pi_div_two, one_pow, mul_one]
      have h1 : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
      have h2 : r ^ 4 + 3 * r ^ 2 + 1 ≠ 0 := by positivity
      have h3 : r ≠ 0 := ne_of_gt hr
      have h4 : r + r ^ 3 * ((2 + r ^ 2) / (1 + r ^ 2)) ≠ 0 := by positivity
      field_simp [h1, h2, h3, h4]
      ring
    refine ⟨hval, ?_⟩
    rw [hval]
    positivity


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_420736_c2.main := OMA.P1.sol_aux
