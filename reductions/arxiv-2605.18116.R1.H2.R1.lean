import OMAReductions.R_arxiv_2605_18116_R1
import Mathlib

-- Reduction arxiv-2605.18116.R1.H2.R1: the just-infinite non-solvable case, split by simplicity.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- Target: step arxiv-2605.18116.R1.H2 - a non-solvable Lie algebra over a characteristic-zero
-- field, all of whose proper quotients are finite-dimensional, and whose universal enveloping
-- algebra is Noetherian, is finite-dimensional. R1 reached that step by descending the universes
-- and disposing of the abelian and solvable cases, so what is left is exactly the case Sierra and
-- Walton's theorem is about. This file cuts it where the structure theory cuts it: a just-infinite
-- Lie algebra either has NO nonzero proper ideal, in which case it is simple, or it has one, and
-- then that ideal is the unique minimal one and the quotient by it is finite-dimensional.

namespace OMA.R_arxiv_2605_18116_R1_H2_R1

/-- **The simple case.** A non-solvable simple Lie algebra over a field of characteristic zero
whose universal enveloping algebra is Noetherian is finite-dimensional.

This is the heart of the Sierra-Walton circle of ideas. The motivating example is the Witt
algebra, the derivations of `K[t, t⁻¹]`, which is simple and infinite-dimensional and whose
enveloping algebra Sierra and Walton proved is not Noetherian; their argument is geometric rather
than structural, using the fact that `U` of the Witt algebra would have to contain a well-behaved
subquotient attached to the circle of its grading, and it does not extend by soft arguments.
Note what simplicity buys here: the just-infinite hypothesis becomes vacuous, since there are no
nonzero proper ideals to quotient by, so the step is precisely "simple plus Noetherian enveloping
algebra implies finite-dimensional" with no extra structure to exploit. On the other hand
simplicity rules out any abelian or solvable ideal to localise at, so every reduction that passes
through a normal subalgebra is unavailable, which is why this case and not the other carries the
difficulty. For graded simple Lie algebras this is what Theorem B of the source settles, via the
classification of perfect strictly weakly Noetherian graded Lie algebras. -/
def H1 : Prop :=
  ∀ (K : Type) (L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L],
    ¬ LieAlgebra.IsSolvable L →
    (∀ (I : LieIdeal K L), I ≠ ⊥ → I = ⊤) →
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) →
    Module.Finite K L

/-- **The non-simple case.** The same conclusion when some nonzero proper ideal exists.

Here the just-infinite hypothesis does real work. Fix a nonzero proper ideal `I`; then `L ⧸ I` is
finite-dimensional by hypothesis, so `L` is an extension of a finite-dimensional algebra by `I`
and the whole question moves to `I`. Two features make that move productive. First, `I` inherits a
Noetherian enveloping algebra - that is the companion step `H1` of the parent reduction, proved
there by faithful flatness of `U(L)` over `U(I)` from the Poincaré-Birkhoff-Witt basis - so the
hypothesis is available again one level down. Second, any two nonzero ideals of a just-infinite
algebra intersect nontrivially, since otherwise `L` would embed in the product of two
finite-dimensional quotients and be finite-dimensional already; so the nonzero ideals form a
filter and `I` may be shrunk to a minimal one, which is then either abelian - handled
unconditionally in the parent reduction - or perfect, where the classification applies. The step
as stated is therefore the inductive half of the argument, and the place where "just infinite"
is more than a convenience. -/
def H2 : Prop :=
  ∀ (K : Type) (L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L],
    ¬ LieAlgebra.IsSolvable L →
    (∃ (I : LieIdeal K L), I ≠ ⊥ ∧ I ≠ ⊤) →
    (∀ (I : LieIdeal K L), I ≠ ⊥ → Module.Finite K (L ⧸ I)) →
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) →
    Module.Finite K L

theorem main : H1 → H2 → OMA.R_arxiv_2605_18116_R1.H2 := by
  intro h1 h2 K L _ _ _ _ hsolv hji hNoeth
  by_cases hsimple : ∀ (I : LieIdeal K L), I ≠ ⊥ → I = ⊤
  · exact h1 K L hsolv hsimple hNoeth
  · push_neg at hsimple
    obtain ⟨I, hI0, hIT⟩ := hsimple
    exact h2 K L hsolv ⟨I, hI0, hIT⟩ hji hNoeth

end OMA.R_arxiv_2605_18116_R1_H2_R1
