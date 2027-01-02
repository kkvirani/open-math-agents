import OMAStatements.S_mo_487472_c2
-- Problem: mo-487472-c2
-- Upstream: open-math-agents statements/mo-487472-c2.lean (declaration OMA.S_mo_487472_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
When every `x0 + c i ≠ 0`, each equation reads `x_i (x0 + c_i) = c_i x0 + d`, which is linear in `x_i` with invertible coefficient, so the given formula (equal to `(c_i x0 + d)/(x0 + c_i)`) is the unique solution (`field_simp`, `linear_combination`). The values `x0` with some `x0 + c i = 0` lie in the image of `i ↦ -c i`, of size at most `n`, so at least `p - n` values `x0` are solvable (`Finset.card_compl`, `Finset.card_image_le`, `Set.ncard_le_ncard`).
-/

namespace OMA.P487b
open OMA.S_mo_487472_c2

theorem sol_aux :
    ∀ (p : ℕ) [Fact p.Prime] (d : ZMod p) (n : ℕ) (c : Fin n → ZMod p),
      (∀ x0 : ZMod p, (∀ i, x0 + c i ≠ 0) →
          Sys d c x0 (fun i => c i + (d - c i ^ 2) / (x0 + c i)) ∧
            ∀ x : Fin n → ZMod p, Sys d c x0 x →
              x = fun i => c i + (d - c i ^ 2) / (x0 + c i)) ∧
      (p - n : ℕ) ≤ {x0 : ZMod p | ∃ x, Sys d c x0 x}.ncard := by
  intro p _ d n c
  have key : ∀ x0 : ZMod p, (∀ i, x0 + c i ≠ 0) →
      Sys d c x0 (fun i => c i + (d - c i ^ 2) / (x0 + c i)) ∧
        ∀ x : Fin n → ZMod p, Sys d c x0 x →
          x = fun i => c i + (d - c i ^ 2) / (x0 + c i) := by
    intro x0 h
    constructor
    · intro i
      have hi := h i
      field_simp
      ring
    · intro x hx
      funext i
      have hi := h i
      have e := hx i
      field_simp
      linear_combination e
  refine ⟨key, ?_⟩
  classical
  let S : Finset (ZMod p) := Finset.univ.filter fun x0 => ∀ i, x0 + c i ≠ 0
  have hsub : (S : Set (ZMod p)) ⊆ {x0 : ZMod p | ∃ x, Sys d c x0 x} := by
    intro x0 hx
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    exact ⟨_, (key x0 hx).1⟩
  have hS : p - n ≤ S.card := by
    have hc : Sᶜ ⊆ Finset.univ.image fun i => -c i := by
      intro x0 hx
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_forall, not_not] at hx
      obtain ⟨i, hi⟩ := hx
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, by linear_combination -hi⟩
    have h1 := Finset.card_le_card hc
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun i => -c i)
    have h3 := Finset.card_compl S
    simp only [ZMod.card, Finset.card_univ, Fintype.card_fin] at h1 h2 h3
    omega
  calc p - n ≤ S.card := hS
    _ = (S : Set (ZMod p)).ncard := (Set.ncard_coe_finset S).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

end OMA.P487b

theorem OMA.solution : type_of% @OMA.S_mo_487472_c2.main := OMA.P487b.sol_aux
