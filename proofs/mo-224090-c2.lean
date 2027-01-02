import OMAStatements.S_mo_224090_c2

-- Problem: mo-224090-c2
-- Upstream: open-math-agents statements/mo-224090-c2.lean (declaration OMA.S_mo_224090_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
We localize `{g.symm (a t) < b t}` and `{b t < g.symm (a t)}` to bounded measurable sets `E`
(noting `g.symm 0 = 0` forces `a > 0` on the second set), test `w = a + c • 1_E ∈ L²(0, T)`
with `c → 0⁺` and `c → 0⁻`, and apply dominated convergence using continuity of `g.symm`.
-/

namespace OMA.P1

open OMA.S_mo_224090_c2

open MeasureTheory Filter Topology

private lemma compact_bound_norm (f : ℝ → ℝ) (hf : Continuous f) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc (0 : ℝ) R, ‖f x‖ ≤ K := by
  by_cases hne : (Set.Icc (0 : ℝ) R).Nonempty
  · obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hf.norm.continuousOn
    refine ⟨max 0 ‖f x₀‖, le_max_left _ _, fun x hx => le_trans (hx₀ hx) (le_max_right _ _)⟩
  · refine ⟨0, le_rfl, fun x hx => (hne ⟨x, hx⟩).elim⟩

theorem sol_aux : ∀ (T : ℝ), 0 < T → ∀ (a b : ℝ → ℝ) (g : ℝ ≃ₜ ℝ),
    let μ := volume.restrict (Set.Ioo 0 T)
    g 0 = 0 →
    MemLp a 2 μ →
    AEStronglyMeasurable b μ →
    (∀ᵐ t ∂μ, 0 ≤ a t) →
    (∀ᵐ t ∂μ, 0 ≤ b t) →
    (∀ w : ℝ → ℝ, MemLp w 2 μ →
      Integrable (fun t ↦ (a t - |w t|) * (b t - g.symm |w t|)) μ ∧
      0 ≤ ∫ t, (a t - |w t|) * (b t - g.symm |w t|) ∂μ) →
    ∀ᵐ t ∂μ, b t = g.symm (a t) := by
  intro T hT a b g μ hg0 ha hb ha0 hb0 hH
  haveI : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Measure.restrict_apply_univ, Real.volume_Ioo]
  let a' : ℝ → ℝ := ha.aestronglyMeasurable.mk a
  let b' : ℝ → ℝ := hb.mk b
  have ha'_meas : Measurable a' := ha.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hb'_meas : Measurable b' := hb.stronglyMeasurable_mk.measurable
  have ha_eq : a =ᵐ[μ] a' := ha.aestronglyMeasurable.ae_eq_mk
  have hb_eq : b =ᵐ[μ] b' := hb.ae_eq_mk
  have hgsymm0 : g.symm 0 = 0 := by
    simpa [hg0] using g.symm_apply_apply 0
  have hgsymm_cont : Continuous g.symm := g.continuous_invFun
  -- Helper: integral over E of (b' - g.symm (a' + c)) is controlled by hH
  have hPerturb : ∀ (E : Set ℝ) (hEm : MeasurableSet E) (c : ℝ),
      (∀ t ∈ E, 0 ≤ a' t + c) →
      IntegrableOn (fun t => b' t - g.symm (a' t + c)) E μ →
      0 ≤ (-c) * ∫ t in E, (b' t - g.symm (a' t + c)) ∂μ := by
    intro E hEm c hc_nn hIntOn
    let w : ℝ → ℝ := fun t => a t + E.indicator (fun _ => c) t
    have hw_mem : MemLp w 2 μ :=
      ha.add ((memLp_const c).indicator hEm)
    have hH_w := (hH w hw_mem).2
    have hae : (fun t => (a t - |w t|) * (b t - g.symm |w t|)) =ᵐ[μ]
        E.indicator (fun t => (-c) * (b' t - g.symm (a' t + c))) := by
      filter_upwards [ha_eq, hb_eq, ha0] with t hat hbt hat0
      by_cases ht : t ∈ E
      · have hnn : 0 ≤ a' t + c := hc_nn t ht
        have hwt : w t = a' t + c := by simp [w, ht, hat]
        rw [Set.indicator_of_mem ht, hwt, abs_of_nonneg hnn, hat, hbt]
        ring
      · have hwt : w t = a t := by simp [w, ht]
        rw [Set.indicator_of_notMem ht, hwt, abs_of_nonneg hat0, sub_self, zero_mul]
    rw [integral_congr_ae hae, integral_indicator hEm, integral_const_mul] at hH_w
    exact hH_w
  -- Case 1: μ {t | g.symm (a' t) < b' t ∧ 0 ≤ a' t ∧ 0 ≤ b' t} = 0
  have h_le : ∀ᵐ t ∂μ, b' t ≤ g.symm (a' t) := by
    have hnull : μ {t | g.symm (a' t) < b' t ∧ 0 ≤ a' t ∧ 0 ≤ b' t} = 0 := by
      have hsub : {t | g.symm (a' t) < b' t ∧ 0 ≤ a' t ∧ 0 ≤ b' t} ⊆
          ⋃ M : ℕ, {t | g.symm (a' t) < b' t ∧ 0 ≤ a' t ∧ a' t ≤ M ∧ 0 ≤ b' t ∧ b' t ≤ M} := by
        intro t ⟨h1, h2, h3⟩
        refine Set.mem_iUnion.mpr ⟨max ⌈a' t⌉₊ ⌈b' t⌉₊, h1, h2, ?_, h3, ?_⟩
        · exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_left ⌈a' t⌉₊ ⌈b' t⌉₊)
        · exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right ⌈a' t⌉₊ ⌈b' t⌉₊)
      refine measure_mono_null hsub (measure_iUnion_null fun M => ?_)
      let E : Set ℝ := {t | g.symm (a' t) < b' t ∧ 0 ≤ a' t ∧ a' t ≤ M ∧ 0 ≤ b' t ∧ b' t ≤ M}
      have hEm : MeasurableSet E := by
        have m1 : MeasurableSet {t | g.symm (a' t) < b' t} :=
          measurableSet_lt (hgsymm_cont.measurable.comp ha'_meas) hb'_meas
        have m2 : MeasurableSet {t | (0 : ℝ) ≤ a' t} := measurableSet_le measurable_const ha'_meas
        have m3 : MeasurableSet {t | a' t ≤ (M : ℝ)} := measurableSet_le ha'_meas measurable_const
        have m4 : MeasurableSet {t | (0 : ℝ) ≤ b' t} := measurableSet_le measurable_const hb'_meas
        have m5 : MeasurableSet {t | b' t ≤ (M : ℝ)} := measurableSet_le hb'_meas measurable_const
        exact m1.inter (m2.inter (m3.inter (m4.inter m5)))
      by_contra hEne
      obtain ⟨K, hK0, hK⟩ := compact_bound_norm g.symm hgsymm_cont ((M : ℝ) + 1)
      let F : ℕ → ℝ → ℝ := fun n t => b' t - g.symm (a' t + 1 / ((n : ℝ) + 1))
      let F0 : ℝ → ℝ := fun t => b' t - g.symm (a' t)
      have hF_bound : ∀ n : ℕ, ∀ t ∈ E, ‖F n t‖ ≤ (M : ℝ) + K := by
        intro n t ht
        have hε_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hε_le : 1 / ((n : ℝ) + 1) ≤ (1 : ℝ) := div_le_one_of_le₀ (by linarith) (by positivity)
        have hmem : a' t + 1 / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) ((M : ℝ) + 1) :=
          ⟨by linarith [ht.2.1], by linarith [ht.2.2.1]⟩
        have hb_norm : ‖b' t‖ ≤ (M : ℝ) := by
          rw [Real.norm_eq_abs, abs_of_nonneg ht.2.2.2.1]; exact ht.2.2.2.2
        calc ‖b' t - g.symm (a' t + 1 / ((n : ℝ) + 1))‖
            ≤ ‖b' t‖ + ‖g.symm (a' t + 1 / ((n : ℝ) + 1))‖ := norm_sub_le _ _
          _ ≤ (M : ℝ) + K := add_le_add hb_norm (hK _ hmem)
      have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (μ.restrict E) := fun n =>
        (hb'_meas.sub (hgsymm_cont.measurable.comp (ha'_meas.add measurable_const))).aestronglyMeasurable
      have hbound_int : Integrable (fun _ : ℝ => (M : ℝ) + K) (μ.restrict E) := integrable_const _
      have hF_int : ∀ n : ℕ, IntegrableOn (F n) E μ := fun n =>
        hbound_int.mono' (hF_meas n) ((ae_restrict_iff' hEm).mpr (Eventually.of_forall (hF_bound n)))
      have hF_lim : ∀ t ∈ E, Tendsto (fun n => F n t) atTop (𝓝 (F0 t)) := by
        intro t _
        have h1 : Tendsto (fun n : ℕ => a' t + 1 / ((n : ℝ) + 1)) atTop (𝓝 (a' t + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h1
        exact tendsto_const_nhds.sub ((hgsymm_cont.tendsto (a' t)).comp h1)
      have hInt_lim : Tendsto (fun n => ∫ t in E, F n t ∂μ) atTop (𝓝 (∫ t in E, F0 t ∂μ)) :=
        tendsto_integral_of_dominated_convergence (fun _ => (M : ℝ) + K) hF_meas hbound_int
          (fun n => (ae_restrict_iff' hEm).mpr (Eventually.of_forall (hF_bound n)))
          ((ae_restrict_iff' hEm).mpr (Eventually.of_forall hF_lim))
      have hInt_le0 : ∀ n : ℕ, ∫ t in E, F n t ∂μ ≤ 0 := by
        intro n
        have hε_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hP := hPerturb E hEm (1 / ((n : ℝ) + 1)) (fun t ht => by linarith [ht.2.1]) (hF_int n)
        nlinarith
      have hLim_le0 : ∫ t in E, F0 t ∂μ ≤ 0 :=
        le_of_tendsto hInt_lim (Eventually.of_forall hInt_le0)
      have hF0_int : IntegrableOn F0 E μ := by
        refine hbound_int.mono' (hb'_meas.sub (hgsymm_cont.measurable.comp ha'_meas)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hEm] with t ht
        have hmem : a' t ∈ Set.Icc (0 : ℝ) ((M : ℝ) + 1) := ⟨ht.2.1, by linarith [ht.2.2.1]⟩
        have hb_norm : ‖b' t‖ ≤ (M : ℝ) := by
          rw [Real.norm_eq_abs, abs_of_nonneg ht.2.2.2.1]; exact ht.2.2.2.2
        calc ‖b' t - g.symm (a' t)‖ ≤ ‖b' t‖ + ‖g.symm (a' t)‖ := norm_sub_le _ _
          _ ≤ (M : ℝ) + K := add_le_add hb_norm (hK _ hmem)
      have hLim_pos : 0 < ∫ t in E, F0 t ∂μ := by
        rw [integral_pos_iff_support_of_nonneg_ae]
        · have hsupp : E ⊆ Function.support F0 := fun t ht => ne_of_gt (sub_pos.mpr ht.1)
          rw [Measure.restrict_apply' hEm]
          have hEq : Function.support F0 ∩ E = E := Set.inter_eq_right.mpr hsupp
          rw [hEq]
          exact pos_iff_ne_zero.mpr hEne
        · filter_upwards [ae_restrict_mem hEm] with t ht
          exact le_of_lt (sub_pos.mpr ht.1)
        · exact hF0_int
      linarith
    have ha'0 : ∀ᵐ t ∂μ, 0 ≤ a' t := by filter_upwards [ha_eq, ha0] with t h1 h2; rwa [← h1]
    have hb'0 : ∀ᵐ t ∂μ, 0 ≤ b' t := by filter_upwards [hb_eq, hb0] with t h1 h2; rwa [← h1]
    have hnot : ∀ᵐ t ∂μ, ¬ (g.symm (a' t) < b' t ∧ 0 ≤ a' t ∧ 0 ≤ b' t) :=
      ae_iff.mpr (by simpa using hnull)
    filter_upwards [hnot, ha'0, hb'0] with t hnt h1 h2
    by_contra hlt
    push Not at hlt
    exact hnt ⟨hlt, h1, h2⟩
  -- Case 2: μ {t | b' t < g.symm (a' t) ∧ 0 ≤ a' t ∧ 0 ≤ b' t} = 0
  have h_ge : ∀ᵐ t ∂μ, g.symm (a' t) ≤ b' t := by
    have hnull : μ {t | b' t < g.symm (a' t) ∧ 0 ≤ a' t ∧ 0 ≤ b' t} = 0 := by
      have hsub : {t | b' t < g.symm (a' t) ∧ 0 ≤ a' t ∧ 0 ≤ b' t} ⊆
          ⋃ M : ℕ, {t | b' t < g.symm (a' t) ∧ 1 / ((M : ℝ) + 1) ≤ a' t ∧ a' t ≤ M ∧ 0 ≤ b' t ∧ b' t ≤ M} := by
        intro t ⟨h1, h2, h3⟩
        have ha_pos : 0 < a' t := by
          rcases eq_or_lt_of_le h2 with h0 | hpos
          · exfalso; rw [← h0, hgsymm0] at h1; linarith
          · exact hpos
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha_pos
        let M := max N (max ⌈a' t⌉₊ ⌈b' t⌉₊)
        refine Set.mem_iUnion.mpr ⟨M, h1, ?_, ?_, h3, ?_⟩
        · have hNM : (N : ℝ) + 1 ≤ (M : ℝ) + 1 := by
            have : N ≤ M := le_max_left _ _
            exact_mod_cast Nat.add_le_add_right this 1
          exact le_trans (one_div_le_one_div_of_le (by positivity) hNM) (le_of_lt hN)
        · exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
        · exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
      refine measure_mono_null hsub (measure_iUnion_null fun M => ?_)
      let E : Set ℝ := {t | b' t < g.symm (a' t) ∧ 1 / ((M : ℝ) + 1) ≤ a' t ∧ a' t ≤ M ∧ 0 ≤ b' t ∧ b' t ≤ M}
      have hEm : MeasurableSet E := by
        have m1 : MeasurableSet {t | b' t < g.symm (a' t)} :=
          measurableSet_lt hb'_meas (hgsymm_cont.measurable.comp ha'_meas)
        have m2 : MeasurableSet {t | 1 / ((M : ℝ) + 1) ≤ a' t} := measurableSet_le measurable_const ha'_meas
        have m3 : MeasurableSet {t | a' t ≤ (M : ℝ)} := measurableSet_le ha'_meas measurable_const
        have m4 : MeasurableSet {t | (0 : ℝ) ≤ b' t} := measurableSet_le measurable_const hb'_meas
        have m5 : MeasurableSet {t | b' t ≤ (M : ℝ)} := measurableSet_le hb'_meas measurable_const
        exact m1.inter (m2.inter (m3.inter (m4.inter m5)))
      by_contra hEne
      obtain ⟨K, hK0, hK⟩ := compact_bound_norm g.symm hgsymm_cont (M : ℝ)
      let ε : ℕ → ℝ := fun n => 1 / ((M : ℝ) + (n : ℝ) + 1)
      let F : ℕ → ℝ → ℝ := fun n t => b' t - g.symm (a' t + (-ε n))
      let F0 : ℝ → ℝ := fun t => b' t - g.symm (a' t)
      have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp [ε]; positivity
      have hε_le : ∀ n : ℕ, ε n ≤ 1 / ((M : ℝ) + 1) := fun n => by
        dsimp [ε]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hF_bound : ∀ n : ℕ, ∀ t ∈ E, ‖F n t‖ ≤ (M : ℝ) + K := by
        intro n t ht
        have hmem : a' t + (-ε n) ∈ Set.Icc (0 : ℝ) (M : ℝ) :=
          ⟨by linarith [ht.2.1, hε_le n], by linarith [ht.2.2.1, hε_pos n]⟩
        have hb_norm : ‖b' t‖ ≤ (M : ℝ) := by
          rw [Real.norm_eq_abs, abs_of_nonneg ht.2.2.2.1]; exact ht.2.2.2.2
        calc ‖b' t - g.symm (a' t + (-ε n))‖
            ≤ ‖b' t‖ + ‖g.symm (a' t + (-ε n))‖ := norm_sub_le _ _
          _ ≤ (M : ℝ) + K := add_le_add hb_norm (hK _ hmem)
      have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (μ.restrict E) := fun n =>
        (hb'_meas.sub (hgsymm_cont.measurable.comp (ha'_meas.add measurable_const))).aestronglyMeasurable
      have hbound_int : Integrable (fun _ : ℝ => (M : ℝ) + K) (μ.restrict E) := integrable_const _
      have hF_int : ∀ n : ℕ, IntegrableOn (F n) E μ := fun n =>
        hbound_int.mono' (hF_meas n) ((ae_restrict_iff' hEm).mpr (Eventually.of_forall (hF_bound n)))
      have hF_lim : ∀ t ∈ E, Tendsto (fun n => F n t) atTop (𝓝 (F0 t)) := by
        intro t _
        have hε_lim : Tendsto ε atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => ((M : ℝ) + (n : ℝ) + 1)) atTop atTop :=
            Filter.tendsto_atTop_add_const_right _ _ (Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
          exact tendsto_const_nhds.div_atTop h1
        have h1 : Tendsto (fun n : ℕ => a' t + (-ε n)) atTop (𝓝 (a' t + 0)) :=
          tendsto_const_nhds.add (by simpa using hε_lim.neg)
        rw [add_zero] at h1
        exact tendsto_const_nhds.sub ((hgsymm_cont.tendsto (a' t)).comp h1)
      have hInt_lim : Tendsto (fun n => ∫ t in E, F n t ∂μ) atTop (𝓝 (∫ t in E, F0 t ∂μ)) :=
        tendsto_integral_of_dominated_convergence (fun _ => (M : ℝ) + K) hF_meas hbound_int
          (fun n => (ae_restrict_iff' hEm).mpr (Eventually.of_forall (hF_bound n)))
          ((ae_restrict_iff' hEm).mpr (Eventually.of_forall hF_lim))
      have hInt_ge0 : ∀ n : ℕ, 0 ≤ ∫ t in E, F n t ∂μ := by
        intro n
        have hP := hPerturb E hEm (-ε n) (fun t ht => by linarith [ht.2.1, hε_le n]) (hF_int n)
        have hpos := hε_pos n
        nlinarith
      have hLim_ge0 : 0 ≤ ∫ t in E, F0 t ∂μ :=
        ge_of_tendsto hInt_lim (Eventually.of_forall hInt_ge0)
      have hF0_neg_int : IntegrableOn (fun t => -F0 t) E μ := by
        refine hbound_int.mono' (hb'_meas.sub (hgsymm_cont.measurable.comp ha'_meas)).neg.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hEm] with t ht
        have hmem : a' t ∈ Set.Icc (0 : ℝ) (M : ℝ) := ⟨by linarith [ht.2.1, hε_pos 0, hε_le 0], ht.2.2.1⟩
        have hb_norm : ‖b' t‖ ≤ (M : ℝ) := by
          rw [Real.norm_eq_abs, abs_of_nonneg ht.2.2.2.1]; exact ht.2.2.2.2
        calc ‖-(b' t - g.symm (a' t))‖ = ‖b' t - g.symm (a' t)‖ := norm_neg _
          _ ≤ ‖b' t‖ + ‖g.symm (a' t)‖ := norm_sub_le _ _
          _ ≤ (M : ℝ) + K := add_le_add hb_norm (hK _ hmem)
      have hLim_neg_pos : 0 < ∫ t in E, (-F0 t) ∂μ := by
        rw [integral_pos_iff_support_of_nonneg_ae]
        · have hsupp : E ⊆ Function.support (fun t => -F0 t) := fun t ht =>
            ne_of_gt (by dsimp [F0]; linarith [ht.1])
          rw [Measure.restrict_apply' hEm]
          have hEq : Function.support (fun t => -F0 t) ∩ E = E := Set.inter_eq_right.mpr hsupp
          rw [hEq]
          exact pos_iff_ne_zero.mpr hEne
        · filter_upwards [ae_restrict_mem hEm] with t ht
          dsimp [F0]; linarith [ht.1]
        · exact hF0_neg_int
      rw [integral_neg] at hLim_neg_pos
      linarith
    have ha'0 : ∀ᵐ t ∂μ, 0 ≤ a' t := by filter_upwards [ha_eq, ha0] with t h1 h2; rwa [← h1]
    have hb'0 : ∀ᵐ t ∂μ, 0 ≤ b' t := by filter_upwards [hb_eq, hb0] with t h1 h2; rwa [← h1]
    have hnot : ∀ᵐ t ∂μ, ¬ (b' t < g.symm (a' t) ∧ 0 ≤ a' t ∧ 0 ≤ b' t) :=
      ae_iff.mpr (by simpa using hnull)
    filter_upwards [hnot, ha'0, hb'0] with t hnt h1 h2
    by_contra hlt
    push Not at hlt
    exact hnt ⟨hlt, h1, h2⟩
  filter_upwards [ha_eq, hb_eq, h_le, h_ge] with t hat hbt h1 h2
  rw [hat, hbt]
  exact le_antisymm h1 h2


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_224090_c2.main := OMA.P1.sol_aux
