import OMAStatements.S_mo_200744

-- Reduction mo-200744.R1 of How large do algebraic representations need to be for packing circles in squares?
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_200744_R1

open OMA.S_mo_200744

/-- **The optimal square size is attained.** For every `n ≥ 1` the set of side
lengths into which `n` unit-radius circles pack has a least element.

This step is pure analysis and needs no algebra. The set is nonempty: putting the
centres at `(2i+1, 1)` packs `n` circles into the side `L = 2n+1`, since the
horizontal separations are `2|i-j| ≥ 2`. It is bounded below by `0` by
definition. Attainment is compactness: if `L_k` decreases to the infimum `L*`,
the corresponding centre configurations all lie in the compact box
`[1, L_1]^(2n)`, so a subsequence converges, and both the containment
inequalities and the separation inequalities are closed conditions, so the limit
configuration packs `n` circles into `L*`. Nothing here is open - it is a
Bolzano-Weierstrass argument that Mathlib can express today with
`IsCompact.tendsto_subseq`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ L : ℝ, IsLeast {s : ℝ | fits n s} L

/-- **The optimum has a short algebraic certificate.** There is a constant `C`
such that for every `n` the optimal side length is isolated by an integer
polynomial on a rational interval whose total bit size is at most `2^(C n)`.

This is the whole content of the question. The feasible set is semialgebraic -
it is defined by `4n` linear inequalities and `n(n-1)/2` quadratic separation
inequalities in the `2n` centre coordinates - so by Tarski-Seidenberg the optimal
side length is algebraic, and effective quantifier elimination bounds its degree
and height. The issue is the quality of the bound: cylindrical algebraic
decomposition is DOUBLY exponential in the number of variables, which here gives
a bound of the shape `2^(2^(c n))`, while the critical point methods of
Basu-Pollack-Roy give degrees `d^(O(n))` for the existential theory but with
constants and height bounds that do not obviously deliver a bit size as small as
`2^(C n)`. So the hypothesis asserts a singly exponential certificate, which is
what the question asks and what no published bound supplies for this family;
known optimal packings for small `n` involve algebraic numbers of rapidly
growing degree, consistent with - but not proving - a singly exponential law. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ L : ℝ, IsLeast {s : ℝ | fits n s} L →
    ∃ (p : Polynomial ℤ) (a b : ℚ),
      isolates p a b L ∧ representationBits p a b ≤ 2 ^ (C * n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_200744.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨C, fun n hn => ?_⟩
  obtain ⟨L, hL⟩ := h1 n hn
  obtain ⟨p, a, b, hiso, hbits⟩ := hC n hn L hL
  exact ⟨L, p, a, b, hL, hiso, hbits⟩

end OMA.R_mo_200744_R1
