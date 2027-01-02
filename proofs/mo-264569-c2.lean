import OMAStatements.S_mo_264569_c2
-- Problem: mo-264569-c2
-- Upstream: open-math-agents statements/mo-264569-c2.lean (declaration OMA.S_mo_264569_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof sketch. `common E = B Bᵀ` for the biadjacency matrix `B`, so it is symmetric with
`rank (B Bᵀ) = rank B`. (1) `0 ∉ spectrum` iff `B Bᵀ` is a unit iff it has full rank. (2) With eigenvalues
`λ`, `edges = tr M = ∑ λ`, `walks = tr (M M) = ∑ λ²` (spectral theorem) and `rank = #{λ ≠ 0}`, so
Cauchy–Schwarz gives `edges² ≤ rank · walks`. (3) If `rank < n` then `rank ≤ n - 1`, contradicting (2).
-/

namespace OMA.P264
open Matrix OMA.S_mo_264569_c2

lemma trace_sq {L : Type} [Fintype L] [DecidableEq L] (M : Matrix L L ℝ) (hM : M.IsHermitian) :
    (M * M).trace = ∑ i, hM.eigenvalues i ^ 2 := by
  have h := hM.spectral_theorem
  conv_lhs => rw [h, ← map_mul, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
  simp [sq]

lemma isUnit_iff_rank {L : Type} [Fintype L] [DecidableEq L] (M : Matrix L L ℝ) :
    IsUnit M ↔ M.rank = Fintype.card L := by
  rw [← mulVec_injective_iff_isUnit]
  have hk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hk
  have hr : M.rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) := rfl
  rw [hr]
  constructor
  · intro hinj
    have : LinearMap.ker M.mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 hinj
    rw [this, finrank_bot] at hk; omega
  · intro h
    have h0 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by omega
    exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h0)

lemma common_eq {L R : Type} [Fintype R] (E : L → R → Prop) :
    common E = biadjacency E * (biadjacency E)ᵀ := by
  classical
  ext i k
  simp only [common, biadjacency, mul_apply, transpose_apply]
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp_all

theorem sol_aux : ∀ (L R : Type) [Fintype L] [DecidableEq L] [Fintype R]
      (_ : Fintype.card L ≤ Fintype.card R) (E : L → R → Prop),
      let n : ℝ := Fintype.card L
      let edges := ∑ i, common E i i
      let walks := ∑ i, ∑ k, (common E i k) ^ 2
      ((biadjacency E).rank = Fintype.card L ↔ (0 : ℝ) ∉ spectrum ℝ (common E)) ∧
      edges ^ 2 ≤ ((biadjacency E).rank : ℝ) * walks ∧
      ((n - 1) * walks < edges ^ 2 → (biadjacency E).rank = Fintype.card L) := by
  intro L R _ _ _ _ E n edges walks
  have hM : common E = biadjacency E * (biadjacency E)ᵀ := common_eq E
  have hrank : (common E).rank = (biadjacency E).rank := by
    rw [hM]; exact rank_self_mul_transpose _
  have hH : (common E).IsHermitian := by
    rw [hM]
    have := isHermitian_mul_conjTranspose_self (biadjacency E)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have he : edges = ∑ i, hH.eigenvalues i := by
    have := hH.trace_eq_sum_eigenvalues
    simpa [trace] using this
  have hw : walks = ∑ i, hH.eigenvalues i ^ 2 := by
    rw [← trace_sq _ hH]
    show ∑ i, ∑ k, (common E i k) ^ 2 = _
    simp only [trace, diag, mul_apply]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    have := hH.apply i k
    simp only [star_trivial] at this
    rw [sq, this]
  have hr : ((biadjacency E).rank : ℝ) = (Fintype.card {i // hH.eigenvalues i ≠ 0} : ℝ) := by
    rw [← hrank, hH.rank_eq_card_non_zero_eigs]
  have part2 : edges ^ 2 ≤ ((biadjacency E).rank : ℝ) * walks := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => if hH.eigenvalues i ≠ 0 then (1 : ℝ) else 0) hH.eigenvalues
    have h1 : ∑ i, (if hH.eigenvalues i ≠ 0 then (1 : ℝ) else 0) * hH.eigenvalues i =
        ∑ i, hH.eigenvalues i := by
      apply Finset.sum_congr rfl; intro i _; split_ifs with h <;> simp_all
    have h2 : ∑ i, (if hH.eigenvalues i ≠ 0 then (1 : ℝ) else 0) ^ 2 =
        (Fintype.card {i // hH.eigenvalues i ≠ 0} : ℝ) := by
      rw [Fintype.card_subtype, Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
    rw [h1, h2] at hcs
    rw [he, hw, hr]; exact hcs
  refine ⟨?_, part2, ?_⟩
  · rw [spectrum.zero_mem_iff, not_not, isUnit_iff_rank, hrank]
  · intro hlt
    have hle : (biadjacency E).rank ≤ Fintype.card L := by
      rw [← hrank]; exact rank_le_card_height _
    by_contra hne
    have h3 : (biadjacency E).rank + 1 ≤ Fintype.card L := by omega
    have h4 : ((biadjacency E).rank : ℝ) + 1 ≤ (Fintype.card L : ℝ) := by exact_mod_cast h3
    change (n - 1) * walks < edges ^ 2 at hlt
    have hn : n = (Fintype.card L : ℝ) := rfl
    have hw0 : 0 ≤ walks := by
      show 0 ≤ ∑ i, ∑ k, (common E i k) ^ 2
      positivity
    nlinarith

end OMA.P264

theorem OMA.solution : type_of% @OMA.S_mo_264569_c2.main := OMA.P264.sol_aux
