import OMAStatements.S_mo_194510_c2
-- Problem: mo-194510-c2
-- Upstream: open-math-agents statements/mo-194510-c2.lean (declaration OMA.S_mo_194510_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof sketch. The first three parts and the counts are inductions on `n` (conjugating `swap 0 (n+1)` by
`s_{n+1}` gives `swap 0 (n+2)`). For the length bound, track `x = σ 0` and `y = σ (n+1)` for
`σ = evaluate w`: the potential `G = x + |y - (n+1)|` together with the order indicator `[y < x]` satisfies
`G ≤ length w + [y < x]`, since one simple reflection changes `G - [y < x]` by at most 1. For
`σ = swap 0 (n+1)` this gives `2n + 2 ≤ length w + 1`.
-/

namespace OMA.P194
open OMA.S_mo_194510_c2

lemma word_le : ∀ n, ∀ i ∈ word n, i ≤ n
  | 0 => by intro i hi; simp [word] at hi; omega
  | n + 1 => by
    intro i hi
    simp only [word, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h
    · omega
    · have := word_le n i h; omega
    · omega

lemma word_len : ∀ n, (word n).length = 2 * n + 1
  | 0 => rfl
  | n + 1 => by simp [word, word_len n]; omega

lemma eval_word : ∀ n, evaluate (word n) = Equiv.swap 0 (n + 1)
  | 0 => by simp [evaluate, word, simple]
  | n + 1 => by
    have ih := eval_word n
    simp only [evaluate, word, List.map_cons, List.map_append, List.prod_cons, List.prod_append,
      List.map_nil, List.prod_nil, mul_one] at ih ⊢
    rw [ih]
    ext x
    simp only [simple, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> first | omega | contradiction

lemma count0 : ∀ n, (word n).count 0 = 1
  | 0 => by simp [word]
  | n + 1 => by simp [word, List.count_append, count0 n]

lemma countn (m : ℕ) : (word (m + 1)).count (m + 1) = 2 := by
  have h0 : (word m).count (m + 1) = 0 :=
    List.count_eq_zero.2 (fun h => by have := word_le m _ h; omega)
  simp [word, List.count_append, h0]

/-- Potential: distance of the images of `0` and `n+1` from their starting points. -/
def G (n x y : ℕ) : ℕ := x + (n + 1 - y) + (y - (n + 1))

def Ind (x y : ℕ) : ℕ := if y < x then 1 else 0

lemma step (n a x y : ℕ) (hxy : x ≠ y) :
    G n (simple a x) (simple a y) + Ind x y ≤ G n x y + 1 + Ind (simple a x) (simple a y) := by
  simp only [G, Ind, simple, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma bound (n : ℕ) : ∀ w : List ℕ,
    G n (evaluate w 0) (evaluate w (n + 1)) ≤ w.length + Ind (evaluate w 0) (evaluate w (n + 1))
  | [] => by simp [evaluate, G, Ind]
  | a :: w => by
    have ih := bound n w
    have hne : evaluate w 0 ≠ evaluate w (n + 1) := fun h => by
      have := (evaluate w).injective h; omega
    have hs := step n a _ _ hne
    have e : ∀ x, evaluate (a :: w) x = simple a (evaluate w x) := fun x => by
      simp [evaluate]
    rw [e, e, List.length_cons]
    omega

theorem sol_aux : ∀ n : ℕ,
    (∀ i ∈ word n, i ≤ n) ∧
    evaluate (word n) = Equiv.swap 0 (n + 1) ∧
    (word n).length = 2 * n + 1 ∧
    (∀ w : List ℕ, evaluate w = Equiv.swap 0 (n + 1) → 2 * n + 1 ≤ w.length) ∧
    (0 < n → (word n).count 0 = 1 ∧ (word n).count n = 2) := by
  intro n
  refine ⟨word_le n, eval_word n, word_len n, ?_, ?_⟩
  · intro w hw
    have := bound n w
    rw [hw, Equiv.swap_apply_left, Equiv.swap_apply_right] at this
    simp only [G, Ind] at this
    split_ifs at this <;> omega
  · intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨count0 _, countn m⟩

end OMA.P194

theorem OMA.solution : type_of% @OMA.S_mo_194510_c2.main := OMA.P194.sol_aux
