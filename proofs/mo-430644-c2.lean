import OMAStatements.S_mo_430644_c2

-- Problem: mo-430644-c2
-- Upstream: open-math-agents statements/mo-430644-c2.lean (declaration OMA.S_mo_430644_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof:
1. Pad the `t` rank-one terms with a zero column/row to form `(t+1) × (t+1)` matrices `A, B` with
   `M = A * B`. Since the last column of `A` is zero, `det A = 0`, so `det M = det A * det B = 0`.
2. For `t + 1` rank-one terms, take the standard basis vectors `a k i = δ_{k, i}` and `b k j = δ_{k, j}`,
   yielding the identity matrix with determinant `1`.
-/

namespace OMA.P1

open Matrix

theorem sol_aux :
    (∀ (R : Type) [CommRing R] (t m : ℕ) (a : Fin t → Fin (t + 1) → R) (b : Fin t → Fin m → R)
      (c : Fin (t + 1) → Fin m),
      det (Matrix.of fun i j : Fin (t + 1) => ∑ k, a k i * b k (c j)) = 0) ∧
    (∀ t : ℕ, ∃ a b : Fin (t + 1) → Fin (t + 1) → ℤ,
      det (Matrix.of fun i j : Fin (t + 1) => ∑ k, a k i * b k j) = 1) := by
  constructor
  · intro R _ t m a b c
    let A : Matrix (Fin (t + 1)) (Fin (t + 1)) R :=
      Matrix.of fun i k => if h : k.val < t then a ⟨k.val, h⟩ i else 0
    let B : Matrix (Fin (t + 1)) (Fin (t + 1)) R :=
      Matrix.of fun k j => if h : k.val < t then b ⟨k.val, h⟩ (c j) else 0
    have hmul : (Matrix.of fun i j : Fin (t + 1) => ∑ k : Fin t, a k i * b k (c j)) = A * B := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, A, B]
      rw [Fin.sum_univ_castSucc]
      simp
    rw [hmul, Matrix.det_mul]
    have hdetA : A.det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last t)
      intro i
      simp [A]
    rw [hdetA, zero_mul]
  · intro t
    refine ⟨fun k i => if k = i then 1 else 0, fun k j => if k = j then 1 else 0, ?_⟩
    have h1 : (Matrix.of fun i j : Fin (t + 1) =>
        ∑ k : Fin (t + 1), (if k = i then (1 : ℤ) else 0) * (if k = j then 1 else 0)) = 1 := by
      ext i j
      simp [Matrix.one_apply, eq_comm]
    rw [h1, Matrix.det_one]

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_430644_c2.main := OMA.P1.sol_aux
