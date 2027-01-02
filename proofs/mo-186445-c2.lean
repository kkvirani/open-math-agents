import OMAStatements.S_mo_186445_c2
-- Problem: mo-186445-c2
-- Upstream: open-math-agents statements/mo-186445-c2.lean (declaration OMA.S_mo_186445_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
For any material line `w` with `HasDerivAt w (fderiv ℝ u x (w 0)) 0`, differentiating
`t ↦ ‖w t‖^2 = inner ℝ (w t) (w t)` at `0` yields `2 * strain u x (w 0) (w 0)`.
Conversely, for any nonzero vector `v`, the affine path `t ↦ v + t • fderiv ℝ u x v` is a
material line with `w 0 = v`, establishing both sign equivalences.
-/

namespace OMA.P1

open OMA.S_mo_186445_c2

theorem sol_aux : ∀ (u : Space → Space) (x : Space), DifferentiableAt ℝ u x →
    ((∀ v : Space, v ≠ 0 → 0 < -strain u x v v) ↔
      ∀ w : ℝ → Space, materialLine u x w → deriv (fun t => ‖w t‖ ^ 2) 0 < 0) ∧
    ((∀ v : Space, v ≠ 0 → 0 < strain u x v v) ↔
      ∀ w : ℝ → Space, materialLine u x w → 0 < deriv (fun t => ‖w t‖ ^ 2) 0) := by
  intro u x _
  have hderiv : ∀ w : ℝ → Space, materialLine u x w →
      deriv (fun t => ‖w t‖ ^ 2) 0 = 2 * strain u x (w 0) (w 0) := by
    intro w hw
    have hinner : (fun t => ‖w t‖ ^ 2) = fun t => inner ℝ (w t) (w t) := by
      ext t; exact (real_inner_self_eq_norm_sq (w t)).symm
    rw [hinner]
    have hd : HasDerivAt (fun t => inner ℝ (w t) (w t))
        (inner ℝ (w 0) (fderiv ℝ u x (w 0)) + inner ℝ (fderiv ℝ u x (w 0)) (w 0)) 0 :=
      hw.2.inner ℝ hw.2
    rw [hd.deriv]
    unfold strain
    ring
  have hline : ∀ v : Space, v ≠ 0 →
      materialLine u x (fun t : ℝ => v + t • fderiv ℝ u x v) := by
    intro v hv
    refine ⟨by simpa using hv, ?_⟩
    have hd : HasDerivAt (fun t : ℝ => t • fderiv ℝ u x v) (fderiv ℝ u x v) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ u x v)
    have hadd : HasDerivAt (fun t : ℝ => v + t • fderiv ℝ u x v) (0 + fderiv ℝ u x v) 0 :=
      (hasDerivAt_const (0 : ℝ) v).add hd
    simpa only [zero_add, zero_smul, add_zero] using hadd
  constructor
  · constructor
    · intro h w hw
      rw [hderiv w hw]
      have h1 := h (w 0) hw.1
      linarith
    · intro h v hv
      let w : ℝ → Space := fun t => v + t • fderiv ℝ u x v
      have hw := hline v hv
      have h1 := h w hw
      rw [hderiv w hw] at h1
      have hw0 : w 0 = v := by simp [w]
      rw [hw0] at h1
      linarith
  · constructor
    · intro h w hw
      rw [hderiv w hw]
      have h1 := h (w 0) hw.1
      linarith
    · intro h v hv
      let w : ℝ → Space := fun t => v + t • fderiv ℝ u x v
      have hw := hline v hv
      have h1 := h w hw
      rw [hderiv w hw] at h1
      have hw0 : w 0 = v := by simp [w]
      rw [hw0] at h1
      linarith

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_186445_c2.main := OMA.P1.sol_aux
