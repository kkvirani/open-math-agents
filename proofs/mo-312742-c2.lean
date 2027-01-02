import OMAStatements.S_mo_312742_c2
-- Problem: mo-312742-c2
-- Upstream: open-math-agents statements/mo-312742-c2.lean (declaration OMA.S_mo_312742_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Write `m = t + 2` and `P = 2^t > 0`, so `2^(m-1) = 2P`, `2^m = 4P`, `2^(2m-2) = 4P²`. The eigenvalue equation factors as `(x - (P - 1))(x + (2P + 1)) = 0`, so `r, s ∈ {P - 1, -(2P + 1)}`, and `r > s` forces `r = P - 1`, `s = -(2P + 1)`. Eliminating `g` from the two linear equations gives `P·(3f) = P·4(4P² - 1)`; cancelling `P ≠ 0` yields `3f`, and then `3g = 3(v - 1) - 3f` is the stated value (`linear_combination`).
-/

namespace OMA.P3127

theorem sol_aux :
    ∀ (m : ℕ), 2 ≤ m →
      ∀ (r s f g : ℤ),
        r > s →
        r ^ 2 + ((2 : ℤ) ^ (m - 2) + 2) * r = ((2 : ℤ) ^ (m - 2) - 1) * ((2 : ℤ) ^ (m - 1) + 1) →
        s ^ 2 + ((2 : ℤ) ^ (m - 2) + 2) * s = ((2 : ℤ) ^ (m - 2) - 1) * ((2 : ℤ) ^ (m - 1) + 1) →
        1 + f + g = ((2 : ℤ) ^ (m - 1) - 1) * ((2 : ℤ) ^ m + 1) →
        2 * ((2 : ℤ) ^ (m - 2) - 1) * ((2 : ℤ) ^ (m - 1) + 1) + r * f + s * g = 0 →
        r = (2 : ℤ) ^ (m - 2) - 1 ∧
        s = -((2 : ℤ) ^ (m - 1) + 1) ∧
        3 * f = 4 * ((2 : ℤ) ^ (2 * m - 2) - 1) ∧
        3 * g = ((2 : ℤ) ^ (m - 1) - 2) * ((2 : ℤ) ^ m + 1) := by
  intro m hm r s f g hrs hr hs hv hk
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
  have e1 : t + 2 - 2 = t := by omega
  have e2 : t + 2 - 1 = t + 1 := by omega
  have e3 : 2 * (t + 2) - 2 = 2 * t + 2 := by omega
  simp only [e1, e2, e3] at hr hs hv hk ⊢
  set P : ℤ := 2 ^ t with hP
  have hP0 : 0 < P := by positivity
  have p1 : (2 : ℤ) ^ (t + 1) = 2 * P := by rw [pow_succ]; ring
  have p2 : (2 : ℤ) ^ (t + 2) = 4 * P := by rw [pow_succ, pow_succ]; ring
  have p3 : (2 : ℤ) ^ (2 * t + 2) = 4 * P ^ 2 := by rw [pow_succ, pow_succ, pow_mul']; ring
  simp only [p1, p2, p3] at hr hs hv hk ⊢
  have root : ∀ x : ℤ, x ^ 2 + (P + 2) * x = (P - 1) * (2 * P + 1) →
      x = P - 1 ∨ x = -(2 * P + 1) := by
    intro x hx
    have : (x - (P - 1)) * (x + (2 * P + 1)) = 0 := by linear_combination hx
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have hr' : r = P - 1 := by
    rcases root r hr with h | h
    · exact h
    · rcases root s hs with h' | h' <;> linarith
  have hs' : s = -(2 * P + 1) := by
    rcases root s hs with h | h
    · linarith
    · exact h
  subst hr' hs'
  have hf : P * (3 * f) = P * (4 * (4 * P ^ 2 - 1)) := by linear_combination (2 * P + 1) * hv + hk
  have hf' : 3 * f = 4 * (4 * P ^ 2 - 1) := mul_left_cancel₀ hP0.ne' hf
  refine ⟨rfl, rfl, hf', ?_⟩
  linear_combination 3 * hv - hf'

end OMA.P3127

theorem OMA.solution : type_of% @OMA.S_mo_312742_c2.main := OMA.P3127.sol_aux
