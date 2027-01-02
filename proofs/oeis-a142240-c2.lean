import OMAStatements.S_oeis_a142240_c2
-- Problem: oeis-a142240-c2
-- Upstream: open-math-agents statements/oeis-a142240-c2.lean (declaration OMA.S_oeis_a142240_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Define the triangle `T m` row by row by the recurrence, with ones on both sides and zeros outside. Splitting off the boundary terms, row `n+1` sums to `∑ₖ ((m(n-k)+1) + (mk+1)) T n k = (mn+2) · rowSum n`, and `diagonal m n = mn + 2` (both cases of `entry`), so `diagonal m (n+1) = diagonal m n + m`. Row sums are positive since `T n 0 = 1`, and `rowSum (T m) 2 = 2m + 4` gives injectivity.
-/

namespace OMA.P142
open OMA.S_oeis_a142240_c2 Finset

/-- The triangle with parameter `m`, defined row by row. -/
def T (m : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 =>
      if k < n then (m * (n - k) + 1) * T m n k + (m * (k + 1) + 1) * T m n (k + 1)
      else if k = n then 1 else 0

lemma T_zero (m n : ℕ) : T m n 0 = 1 := by cases n <;> simp [T]

lemma T_diag (m n : ℕ) : T m n n = 1 := by cases n <;> simp [T]

lemma T_above (m n k : ℕ) (h : n < k) : T m n k = 0 := by
  cases n with
  | zero => obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp [T]
  | succ n =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [T]; split_ifs <;> omega

lemma T_rec (m n k : ℕ) (h : k < n) :
    T m (n + 1) (k + 1) = (m * (n - k) + 1) * T m n k + (m * (k + 1) + 1) * T m n (k + 1) := by
  simp only [T]; rw [if_pos h]

lemma row_succ (m n : ℕ) : rowSum (T m) (n + 1) = (m * n + 2) * rowSum (T m) n := by
  simp only [rowSum]
  have hA : ∑ k ∈ range (n + 1), (m * (n - k) + 1) * T m n k =
      ∑ k ∈ range n, (m * (n - k) + 1) * T m n k + 1 := by
    rw [sum_range_succ, T_diag]; simp
  have hB : ∑ k ∈ range (n + 1), (m * k + 1) * T m n k =
      ∑ k ∈ range n, (m * (k + 1) + 1) * T m n (k + 1) + 1 := by
    rw [sum_range_succ', T_zero]; simp
  have hS : ∑ k ∈ range (n + 1), ((m * (n - k) + 1) * T m n k + (m * k + 1) * T m n k) =
      (m * n + 2) * ∑ k ∈ range (n + 1), T m n k := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have e : m * (n - k) + m * k = m * n := by rw [← mul_add, Nat.sub_add_cancel hk']
    calc (m * (n - k) + 1) * T m n k + (m * k + 1) * T m n k
        = (m * (n - k) + m * k + 2) * T m n k := by ring
      _ = (m * n + 2) * T m n k := by rw [e]
  have hR : ∑ k ∈ range (n + 2), T m (n + 1) k =
      ∑ k ∈ range n, ((m * (n - k) + 1) * T m n k + (m * (k + 1) + 1) * T m n (k + 1)) + 2 := by
    rw [sum_range_succ', sum_range_succ, T_zero, T_diag]
    have : ∑ k ∈ range n, T m (n + 1) (k + 1) =
        ∑ k ∈ range n, ((m * (n - k) + 1) * T m n k + (m * (k + 1) + 1) * T m n (k + 1)) :=
      sum_congr rfl (fun k hk => T_rec m n k (mem_range.1 hk))
    rw [this]
  rw [hR, ← hS, sum_add_distrib, sum_add_distrib, hA, hB]
  ring

lemma diag_eq (m n : ℕ) : diagonal m n = m * n + 2 := by
  unfold diagonal entry
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm, if_neg (by omega)]
    rw [show m + n - m = n by omega]
    ring

lemma row_zero (m : ℕ) : rowSum (T m) 0 = 1 := by simp [rowSum, T]

theorem sol_aux :
    ∃ T : ℕ → ℕ → ℕ → ℕ,
      Function.Injective (fun m => rowSum (T m)) ∧
      ∀ m, IsLevel m (T m) ∧ rowSum (T m) 0 = 1 ∧
        ∀ n, 0 < rowSum (T m) n ∧
          rowSum (T m) (n + 1) = diagonal m n * rowSum (T m) n ∧
          diagonal m (n + 1) = diagonal m n + m := by
  refine ⟨T, ?_, fun m => ⟨⟨fun n => ⟨T_zero m n, T_diag m n⟩, fun n k h => T_above m n k h,
    fun n k h => T_rec m n k h⟩, row_zero m, fun n => ⟨?_, ?_, ?_⟩⟩⟩
  · intro a b h
    have h2 := congrFun h 2
    simp only [row_succ, row_zero] at h2
    omega
  · have := single_le_sum (fun i _ => Nat.zero_le (T m n i))
      (mem_range.2 (Nat.succ_pos n) : 0 ∈ range (n + 1))
    simp only [rowSum]; rw [T_zero] at this; omega
  · rw [row_succ, diag_eq]
  · rw [diag_eq, diag_eq]; ring

end OMA.P142

theorem OMA.solution : type_of% @OMA.S_oeis_a142240_c2.main := OMA.P142.sol_aux
