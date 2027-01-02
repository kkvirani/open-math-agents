import OMAStatements.S_mo_384849_c2
-- Problem: mo-384849-c2
-- Upstream: open-math-agents statements/mo-384849-c2.lean (declaration OMA.S_mo_384849_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
For each odd prime `p ∈ S` pick `r_p` with `-r_p` a non-square mod `p` (`FiniteField.exists_nonsquare`, since `ringChar (ZMod p) = p ≠ 2`); then `r_p ≢ 0`. The Chinese remainder theorem (`Nat.chineseRemainderOfFinset`) gives `k ≡ r_p (mod p)` for all `p ∈ S`, so `k` is coprime to `∏ p`. Dirichlet (`Nat.forall_exists_prime_gt_and_modEq`) gives a prime `q > N` with `q ≡ k (mod ∏ p)`. Then `(-q : ZMod p) = -r_p` is a non-square, so `jacobiSym (-q) p = legendreSym p (-q) = -1` (`legendreSym.eq_neg_one_iff`).
-/

namespace OMA.P384

theorem sol_aux : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 2) → ∀ N : ℕ,
    ∃ q : ℕ, N < q ∧ q.Prime ∧ ∀ p ∈ S, jacobiSym (-(q : ℤ)) p = -1 := by
  intro S hS N
  have hex : ∀ p ∈ S, ∃ r : ℕ, ¬ IsSquare (-((r : ℕ) : ZMod p)) := by
    intro p hp
    have := Fact.mk (hS p hp).1
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by rw [ZMod.ringChar_zmod_n]; exact (hS p hp).2)
    refine ⟨(-a).val, ?_⟩
    rw [ZMod.natCast_zmod_val, neg_neg]; exact ha
  choose! r hr using hex
  have hs0 : ∀ p ∈ S, (id p) ≠ 0 := fun p hp => (hS p hp).1.ne_zero
  have hpp : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp p' hp' hne
    exact (Nat.coprime_primes (hS p hp).1 (hS p' hp').1).2 hne
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset r id S hs0 hpp
  have hcop : k.Coprime (∏ p ∈ S, p) := by
    apply Nat.coprime_prod_right_iff.2
    intro p hp
    have := Fact.mk (hS p hp).1
    apply Nat.coprime_comm.1
    apply (Nat.Prime.coprime_iff_not_dvd (hS p hp).1).2
    intro hd
    apply hr p hp
    have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (hk p hp)
    have h2 : ((k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).2 hd
    simp only [id] at h1
    rw [← h1, h2, neg_zero]
    exact ⟨0, by simp⟩
  have hM : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hS p hp).1.ne_zero
  obtain ⟨q, hqN, hq, hqk⟩ := Nat.forall_exists_prime_gt_and_modEq N hM hcop
  refine ⟨q, hqN, hq, fun p hp => ?_⟩
  have := Fact.mk (hS p hp).1
  have hqp : q ≡ r p [MOD p] :=
    (hqk.of_dvd (Finset.dvd_prod_of_mem _ hp)).trans (hk p hp)
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
  have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 hqp
  push_cast
  rw [h1]
  exact hr p hp

end OMA.P384

theorem OMA.solution : type_of% @OMA.S_mo_384849_c2.main := OMA.P384.sol_aux
