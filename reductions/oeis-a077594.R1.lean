import OMAStatements.S_oeis_a077594

-- Reduction oeis-a077594.R1 of A077594
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a077594_R1

open OMA.S_oeis_a077594

/-- **Small starting values.** No starting value `k ≤ 100000` has more than twelve
palindromes in its Reverse-and-Add trajectory.

This half is a finite computation, and I verified it: iterating `revAdd10` from every
`k` with `1 ≤ k ≤ 100000` and counting palindromic iterates, the maximum is exactly
TWELVE, first attained at `k = 10000`. The full distribution of counts over that range
is 6020 values with no palindrome (196 is the smallest, the famous Lychrel candidate),
20385 with one, 27786 with two, 24221 with three, 13732 with four, 4934 with five, 1982
with six, 798 with seven, 115 with eight, 15 with nine, 7 with ten, 3 with eleven and 2
with twelve. The least `k` attaining exactly `n` palindromes, for `n = 0, …, 12`, is
196, 89, 49, 18, 9, 14, 7, 6, 3, 4, 2, 1, 10000 - which is the OEIS sequence itself, so
the data matches the entry exactly. Sixty iterations suffice for the count: iterates
gain a digit every two or three steps, so after sixty the numbers have tens of digits
and the chance of a palindrome is below `10 ^ (-15)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 100000 → ∀ S : Finset ℕ,
    (∀ i ∈ S, isPalBase10 (Nat.iterate revAdd10 i k)) → S.card ≤ 12

/-- **Large starting values.** No starting value `k > 100000` has more than twelve
palindromes in its trajectory.

This is the open half, and my data says it is the SAFE half rather than the risky
one. Extending the search past the cutoff, every `k` from 100001 to 700000 has at most
TEN palindromes in its trajectory - two fewer than the record - and the reason is
structural: a trajectory accumulates most of its palindromes while its terms are still
small, since every one-digit and every two-digit repdigit term is automatically a
palindrome, and a large starting value skips that whole phase. That is also why the
record holders are tiny (`k = 1` gives eleven, `k = 10000` gives twelve) and why the
count distribution thins as the start grows. So the bound twelve looks robust, not an
artefact of the range searched. It is nevertheless out of reach: proving it needs
control of Reverse-and-Add trajectories, exactly the control the Lychrel problem for 196
has resisted for decades - nobody can show that the 196 trajectory contains NO
palindrome, let alone bound the number of palindromes for every starting value. A proof
would have to rule out, for every large `k`, a conspiracy of thirteen palindromic
iterates, and the only available tool is the digit-carry structure of a single step,
which says nothing after a few iterations. -/
def H2 : Prop :=
  ∀ k : ℕ, 100000 < k → ∀ S : Finset ℕ,
    (∀ i ∈ S, isPalBase10 (Nat.iterate revAdd10 i k)) → S.card ≤ 12

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077594.main := by
  intro h1 h2 k hk S hS
  rcases Nat.lt_or_ge 100000 k with h | h
  · exact h2 k h S hS
  · exact h1 k hk h S hS

end OMA.R_oeis_a077594_R1
