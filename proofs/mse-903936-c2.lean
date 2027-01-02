import OMAStatements.S_mse_903936_c2
-- Problem: mse-903936-c2
-- Upstream: open-math-agents statements/mse-903936-c2.lean (declaration OMA.S_mse_903936_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Earliest start times `est` satisfy every constraint and finish at 133; the chain A → C → F → H → K forces `133 ≤ t`, and every feasible schedule dominates `est` (linear arithmetic per task). Latest start times `late = est + slack` bound every schedule finishing by 133. Conversely, for `0 ≤ d ≤ slack v` the schedule `w ↦ min (est w + d) (late w)` is feasible (min preserves each precedence) and starts `v` at `est v + d`.
-/

namespace OMA.P903
open OMA.S_mse_903936_c2 OMA.S_mse_903936_c2.Task

/-- Earliest start times. -/
def est : Task → ℝ
  | A => 0 | B => 0 | C => 3 | D => 10 | E => 10 | F => 18
  | G => 25 | H => 58 | I => 25 | J => 45 | K => 118

/-- Latest start times for the finishing time 133. -/
def late : Task → ℝ
  | A => 0 | B => 8 | C => 3 | D => 38 | E => 18 | F => 18
  | G => 33 | H => 58 | I => 33 | J => 53 | K => 118

lemma lower (t : ℝ) (s : Task → ℝ) (h : feasible t s) (v : Task) : est v ≤ s v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  cases v <;> simp only [est] <;> linarith

lemma upper (s : Task → ℝ) (h : feasible 133 s) (v : Task) : s v ≤ late v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  cases v <;> simp only [late] <;> linarith

lemma late_eq (v : Task) : late v = est v + slack v := by
  cases v <;> simp only [late, est, slack] <;> norm_num

lemma edge (a b a' b' c d : ℝ) (h1 : a + c ≤ a') (h2 : b + c ≤ b') :
    min (a + d) b + c ≤ min (a' + d) b' := by
  rw [le_min_iff]
  constructor
  · have := min_le_left (a + d) b; linarith
  · have := min_le_right (a + d) b; linarith

lemma est_feasible : feasible 133 est := by
  simp only [feasible, est]; norm_num

lemma shifted (d : ℝ) (hd : 0 ≤ d) : feasible 133 (fun w => min (est w + d) (late w)) := by
  simp only [feasible]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact le_min (by simp only [est]; linarith) (by simp only [late]; norm_num)
    | (apply edge <;> simp only [est, late] <;> norm_num)
    | (have := min_le_right (est K + d) (late K); simp only [late] at this ⊢; linarith)

theorem sol_aux :
    IsLeast {t : ℝ | ∃ s, feasible t s} 133 ∧
    (∃ est : Task → ℝ, feasible 133 est ∧
      (∀ t s, feasible t s → ∀ v, est v ≤ s v) ∧
      ∀ v (d : ℝ), (∃ s, feasible 133 s ∧ s v = est v + d) ↔
        0 ≤ d ∧ d ≤ slack v) ∧
    ∀ v, v ≠ D → slack v < slack D := by
  refine ⟨⟨⟨est, est_feasible⟩, ?_⟩, ⟨est, est_feasible, lower, ?_⟩, ?_⟩
  · rintro t ⟨s, hs⟩
    have h1 := lower t s hs K
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15⟩ := hs
    simp only [est] at h1
    linarith
  · intro v d
    constructor
    · rintro ⟨s, hs, hv⟩
      have h1 := lower 133 s hs v
      have h2 := upper s hs v
      rw [late_eq] at h2
      constructor <;> linarith
    · rintro ⟨hd0, hd1⟩
      refine ⟨fun w => min (est w + d) (late w), shifted d hd0, ?_⟩
      show min (est v + d) (late v) = est v + d
      rw [late_eq]
      exact min_eq_left (by linarith)
  · intro v hv
    cases v <;> simp_all [slack] <;> norm_num

end OMA.P903

theorem OMA.solution : type_of% @OMA.S_mse_903936_c2.main := OMA.P903.sol_aux
