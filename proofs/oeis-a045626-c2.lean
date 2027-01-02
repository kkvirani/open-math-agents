import OMAStatements.S_oeis_a045626_c2
-- Problem: oeis-a045626-c2
-- Upstream: open-math-agents statements/oeis-a045626-c2.lean (declaration OMA.S_oeis_a045626_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The five consecutive spheres `s n, …, s (n+4)` have Gram matrix `2I - J` (all ones off the diagonal negated), which is invertible, so they are linearly independent and span the 5-dimensional space. Writing `s (n+5) = ∑ cᵢ s (n+i)`, tangency to `s (n+1), …, s (n+4)` forces `c₁ = c₂ = c₃ = c₄ = t` and `c₀ = 1 - 2t`, and `‖s (n+5)‖ = 1` gives `t (t - 1) = 0`. `t = 0` would give `s (n+5) = s n`, so `t = 1` and `s (n+5) = -s n + s (n+1) + … + s (n+4)`. Multiplying the generating function by `1 - X - X² - X³ - X⁴ + X⁵ = (1+X)(1 - 2X + X² - 2X³ + X⁴)` kills every coefficient from degree 5 on, and the first five coefficients come from the initial values.
-/

namespace OMA.P456
open OMA.S_oeis_a045626_c2

lemma B_comm (u v : Fin 5 → ℝ) : contactForm u v = contactForm v u := by
  unfold contactForm; ring

lemma B_sum_left (c : Fin 5 → ℝ) (w : Fin 5 → Fin 5 → ℝ) (v : Fin 5 → ℝ) :
    contactForm (∑ i, c i • w i) v = ∑ i, c i * contactForm (w i) v := by
  simp only [contactForm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]
  ring

lemma B_zero_left (v : Fin 5 → ℝ) : contactForm 0 v = 0 := by
  simp [contactForm]

/-- The vector recurrence of the sphere chain. -/
lemma chain (s : ℕ → Fin 5 → ℝ)
    (unitSphere : ∀ n, contactForm (s n) (s n) = 1)
    (touch : ∀ i j : ℕ, i < j → j ≤ i + 4 → contactForm (s i) (s j) = -1)
    (other : ∀ n, s (n + 5) ≠ s n) (n : ℕ) :
    s (n + 5) 0 = -s n 0 + s (n + 1) 0 + s (n + 2) 0 + s (n + 3) 0 + s (n + 4) 0 := by
  have g : ∀ i j : ℕ, i ≤ 5 → j ≤ 5 → (i ≤ 4 ∨ j ≤ 4 ∨ i = j) → (0 < i ∨ 0 < j ∨ i = j) →
      (i = 0 → j ≤ 4) → (j = 0 → i ≤ 4) →
      contactForm (s (n + i)) (s (n + j)) = if i = j then 1 else -1 := by
    intro i j hi hj _ _ h0 h0'
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_neg (by omega)]; exact touch _ _ (by omega) (by omega)
    · rw [if_pos rfl]; exact unitSphere _
    · rw [if_neg (by omega), B_comm]; exact touch _ _ (by omega) (by omega)
  let w : Fin 5 → Fin 5 → ℝ := fun i => s (n + i.val)
  have hG : ∀ i j : Fin 5, contactForm (w i) (w j) = if i = j then 1 else -1 := by
    intro i j
    have := g i.val j.val (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [w, this, Fin.val_inj]
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have e : ∀ j, ∑ i, c i * (if i = j then (1 : ℝ) else -1) = 0 := by
      intro j
      have := congrArg (fun v => contactForm v (w j)) hc
      simp only [B_sum_left, B_zero_left, hG] at this
      exact this
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
    simp only [Fin.sum_univ_five, if_true, if_false, show ¬((0 : Fin 5) = 1) from by decide, show ¬((0 : Fin 5) = 2) from by decide, show ¬((0 : Fin 5) = 3) from by decide, show ¬((0 : Fin 5) = 4) from by decide, show ¬((1 : Fin 5) = 0) from by decide, show ¬((1 : Fin 5) = 2) from by decide, show ¬((1 : Fin 5) = 3) from by decide, show ¬((1 : Fin 5) = 4) from by decide, show ¬((2 : Fin 5) = 0) from by decide, show ¬((2 : Fin 5) = 1) from by decide, show ¬((2 : Fin 5) = 3) from by decide, show ¬((2 : Fin 5) = 4) from by decide, show ¬((3 : Fin 5) = 0) from by decide, show ¬((3 : Fin 5) = 1) from by decide, show ¬((3 : Fin 5) = 2) from by decide, show ¬((3 : Fin 5) = 4) from by decide, show ¬((4 : Fin 5) = 0) from by decide, show ¬((4 : Fin 5) = 1) from by decide, show ¬((4 : Fin 5) = 2) from by decide, show ¬((4 : Fin 5) = 3) from by decide] at e0 e1 e2 e3 e4
    ring_nf at e0 e1 e2 e3 e4
    intro i
    fin_cases i <;> simp <;> linarith
  have hspan : Submodule.span ℝ (Set.range w) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hx : s (n + 5) ∈ Submodule.span ℝ (Set.range w) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  -- inner products of the new sphere with the basis
  have hxw : ∀ j : Fin 5, contactForm (s (n + 5)) (w j) = ∑ i, c i * (if i = j then (1 : ℝ) else -1) := by
    intro j; rw [← hc, B_sum_left]; simp only [hG]
  have t : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → contactForm (s (n + 5)) (s (n + j)) = -1 := by
    intro j h1 h4
    rw [B_comm]; exact touch _ _ (by omega) (by omega)
  have q1 := hxw 1; have q2 := hxw 2; have q3 := hxw 3; have q4 := hxw 4
  rw [show w 1 = s (n + 1) from rfl, t 1 (by norm_num) (by norm_num)] at q1
  rw [show w 2 = s (n + 2) from rfl, t 2 (by norm_num) (by norm_num)] at q2
  rw [show w 3 = s (n + 3) from rfl, t 3 (by norm_num) (by norm_num)] at q3
  rw [show w 4 = s (n + 4) from rfl, t 4 (by norm_num) (by norm_num)] at q4
  simp only [Fin.sum_univ_five, if_true, if_false, show ¬((0 : Fin 5) = 1) from by decide, show ¬((0 : Fin 5) = 2) from by decide, show ¬((0 : Fin 5) = 3) from by decide, show ¬((0 : Fin 5) = 4) from by decide, show ¬((1 : Fin 5) = 0) from by decide, show ¬((1 : Fin 5) = 2) from by decide, show ¬((1 : Fin 5) = 3) from by decide, show ¬((1 : Fin 5) = 4) from by decide, show ¬((2 : Fin 5) = 0) from by decide, show ¬((2 : Fin 5) = 1) from by decide, show ¬((2 : Fin 5) = 3) from by decide, show ¬((2 : Fin 5) = 4) from by decide, show ¬((3 : Fin 5) = 0) from by decide, show ¬((3 : Fin 5) = 1) from by decide, show ¬((3 : Fin 5) = 2) from by decide, show ¬((3 : Fin 5) = 4) from by decide, show ¬((4 : Fin 5) = 0) from by decide, show ¬((4 : Fin 5) = 1) from by decide, show ¬((4 : Fin 5) = 2) from by decide, show ¬((4 : Fin 5) = 3) from by decide] at q1 q2 q3 q4
  ring_nf at q1 q2 q3 q4
  have hq : contactForm (s (n + 5)) (s (n + 5)) = 1 := unitSphere _
  have hq' : contactForm (s (n + 5)) (s (n + 5)) =
      ∑ i, c i * contactForm (s (n + 5)) (w i) := by
    have := B_sum_left c w (s (n + 5))
    rw [hc] at this
    rw [this]
    exact Finset.sum_congr rfl (fun i _ => by rw [B_comm])
  rw [hq] at hq'
  simp only [hxw, Fin.sum_univ_five, if_true, if_false, show ¬((0 : Fin 5) = 1) from by decide, show ¬((0 : Fin 5) = 2) from by decide, show ¬((0 : Fin 5) = 3) from by decide, show ¬((0 : Fin 5) = 4) from by decide, show ¬((1 : Fin 5) = 0) from by decide, show ¬((1 : Fin 5) = 2) from by decide, show ¬((1 : Fin 5) = 3) from by decide, show ¬((1 : Fin 5) = 4) from by decide, show ¬((2 : Fin 5) = 0) from by decide, show ¬((2 : Fin 5) = 1) from by decide, show ¬((2 : Fin 5) = 3) from by decide, show ¬((2 : Fin 5) = 4) from by decide, show ¬((3 : Fin 5) = 0) from by decide, show ¬((3 : Fin 5) = 1) from by decide, show ¬((3 : Fin 5) = 2) from by decide, show ¬((3 : Fin 5) = 4) from by decide, show ¬((4 : Fin 5) = 0) from by decide, show ¬((4 : Fin 5) = 1) from by decide, show ¬((4 : Fin 5) = 2) from by decide, show ¬((4 : Fin 5) = 3) from by decide] at hq'
  ring_nf at hq'
  have e2 : c 2 = c 1 := by linarith
  have e3 : c 3 = c 1 := by linarith
  have e4 : c 4 = c 1 := by linarith
  have e0 : c 0 = 1 - 2 * c 1 := by linarith
  rw [e2, e3, e4, e0] at hq'
  have key : c 1 * (c 1 - 1) = 0 := by ring_nf; ring_nf at hq'; linarith
  have hval : ∀ k, s (n + 5) k = ∑ i, c i * w i k := by
    intro k; rw [← hc]; simp [Finset.sum_apply]
  rcases mul_eq_zero.1 key with h | h
  · exfalso
    apply other n
    funext k
    rw [hval k]
    simp only [Fin.sum_univ_five, e2, e3, e4, e0, h, w]
    norm_num
  · have h1 : c 1 = 1 := by linarith
    rw [hval 0]
    simp only [Fin.sum_univ_five, e2, e3, e4, e0, h1, w]
    norm_num

theorem sol_aux : ∀ (s : ℕ → Fin 5 → ℝ)
    (_ : ∀ n, s n 0 ≠ 0)
    (_ : ∀ n, contactForm (s n) (s n) = 1)
    (_ : ∀ i j : ℕ, i < j → j ≤ i + 4 → contactForm (s i) (s j) = -1)
    (_ : ∀ n, s (n + 5) ≠ s n)
    (_ : s 0 0 = -1) (_ : s 1 0 = 2) (_ : s 2 0 = 3)
    (_ : s 3 0 = 3) (_ : s 4 0 = 5),
    PowerSeries.mk (fun n => s n 0) *
      ((1 + PowerSeries.X) * (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 -
        2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4)) =
      -(1 - 3 * PowerSeries.X - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
        2 * PowerSeries.X ^ 4) := by
  intro s _ unitSphere touch other h0 h1 h2 h3 h4
  have hrec := chain s unitSphere touch other
  set A := PowerSeries.mk (fun n => s n 0) with hA
  have hL : A * ((1 + PowerSeries.X) * (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 -
        2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4)) =
      A - PowerSeries.X ^ 1 * A - PowerSeries.X ^ 2 * A - PowerSeries.X ^ 3 * A -
        PowerSeries.X ^ 4 * A + PowerSeries.X ^ 5 * A := by ring
  have hR : -(1 - 3 * PowerSeries.X - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
        2 * PowerSeries.X ^ 4 : PowerSeries ℝ) =
      PowerSeries.C (-1) * PowerSeries.X ^ 0 + PowerSeries.C 3 * PowerSeries.X ^ 1 +
        PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C (-1) * PowerSeries.X ^ 3 +
        PowerSeries.C (-2) * PowerSeries.X ^ 4 := by
    simp only [map_neg, map_one, map_ofNat, pow_zero, pow_one]; ring
  rw [hL, hR]
  ext m
  simp only [map_sub, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul_X_pow,
    hA, PowerSeries.coeff_mk]
  match m with
  | 0 => simp [h0]
  | 1 => simp [h0, h1]; norm_num
  | 2 => simp [h0, h1, h2]; norm_num
  | 3 => simp [h0, h1, h2, h3]; norm_num
  | 4 => simp [h0, h1, h2, h3, h4]; norm_num
  | k + 5 =>
    simp only [show 1 ≤ k + 5 by omega, show 2 ≤ k + 5 by omega, show 3 ≤ k + 5 by omega,
      show 4 ≤ k + 5 by omega, show 5 ≤ k + 5 by omega, if_true,
      show k + 5 ≠ 0 by omega, show k + 5 ≠ 1 by omega, show k + 5 ≠ 2 by omega,
      show k + 5 ≠ 3 by omega, show k + 5 ≠ 4 by omega, if_false]
    have := hrec k
    rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
      show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega,
      show k + 5 - 5 = k by omega]
    linarith

end OMA.P456

theorem OMA.solution : type_of% @OMA.S_oeis_a045626_c2.main := OMA.P456.sol_aux
