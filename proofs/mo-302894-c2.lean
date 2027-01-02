import OMAStatements.S_mo_302894_c2
-- Problem: mo-302894-c2
-- Upstream: open-math-agents statements/mo-302894-c2.lean (declaration OMA.S_mo_302894_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
By induction, `monodromy A' m = G m * monodromy A m * Ginv 0`: the step multiplies by `G (m+1) A m Ginv m` on the left and `Ginv m * G m = 1` cancels. With `G k = G 0` the k-step monodromy is conjugate, `G 0 M Ginv 0`. Trace, determinant and characteristic polynomial are invariant under `XY ↦ YX` (`Matrix.trace_mul_comm`, `Matrix.det_mul_comm`, `Matrix.charpoly_mul_comm`), and `Ginv 0 * (G 0 * M) = M`.
-/

namespace OMA.P3028
open OMA.S_mo_302894_c2

theorem sol_aux :
    ∀ (R : Type*) [CommRing R] (n k : ℕ)
      (A G Ginv : ℕ → Matrix (Fin n) (Fin n) R),
      G k = G 0 →
      (∀ i, G i * Ginv i = 1) →
      (∀ i, Ginv i * G i = 1) →
      let A' : ℕ → Matrix (Fin n) (Fin n) R := fun i => G (i + 1) * A i * Ginv i
      monodromy A' k = G 0 * monodromy A k * Ginv 0 ∧
      (monodromy A' k).trace = (monodromy A k).trace ∧
      (monodromy A' k).det = (monodromy A k).det ∧
      (monodromy A' k).charpoly = (monodromy A k).charpoly := by
  intro R _ n k A G Ginv hk hGi hiG A'
  have hm : ∀ m, monodromy A' m = G m * monodromy A m * Ginv 0 := by
    intro m
    induction m with
    | zero => simp [monodromy, hGi]
    | succ m ih =>
      simp only [monodromy, ih, A']
      calc G (m + 1) * A m * Ginv m * (G m * monodromy A m * Ginv 0)
          = G (m + 1) * A m * (Ginv m * G m) * monodromy A m * Ginv 0 := by
            simp only [Matrix.mul_assoc]
        _ = G (m + 1) * (A m * monodromy A m) * Ginv 0 := by
            rw [hiG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h1 : monodromy A' k = G 0 * monodromy A k * Ginv 0 := by rw [hm, hk]
  have hcyc : Ginv 0 * (G 0 * monodromy A k) = monodromy A k := by
    rw [← Matrix.mul_assoc, hiG, Matrix.one_mul]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1, Matrix.trace_mul_comm, hcyc]
  · rw [h1, Matrix.det_mul_comm, hcyc]
  · rw [h1, Matrix.charpoly_mul_comm, hcyc]

end OMA.P3028

theorem OMA.solution : type_of% @OMA.S_mo_302894_c2.main := OMA.P3028.sol_aux
