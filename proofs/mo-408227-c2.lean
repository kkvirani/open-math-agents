import OMAStatements.S_mo_408227_c2
-- Problem: mo-408227-c2
-- Upstream: open-math-agents statements/mo-408227-c2.lean (declaration OMA.S_mo_408227_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! The additive closure of a semigroup ideal is a two-sided ideal, hence everything in a simple
ring. In `M_n(K)`, a semigroup ideal is `{rank ≤ r}` for its largest rank `r`: if
`rank M ≤ rank A` then `M = P A Q` (an injection `range M → range A`, a left inverse of it and a
right inverse of `A` onto its range). Rank-one matrix units generate everything additively. -/

namespace OMA.P408
open OMA.S_mo_408227_c2

lemma part1 (R : Type) [Ring R] [IsSimpleRing R] (B : Set R) (hB : IsSemigroupIdeal B)
    (hne : ∃ b ∈ B, b ≠ 0) : AddSubgroup.closure B = ⊤ := by
  set C := AddSubgroup.closure B
  have hl : ∀ x y : R, y ∈ C → x * y ∈ C := by
    intro x y hy
    induction hy using AddSubgroup.closure_induction with
    | mem z hz => exact AddSubgroup.subset_closure (hB x z hz).1
    | zero => rw [mul_zero]; exact C.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact C.add_mem ha hb
    | neg a _ ha => rw [mul_neg]; exact C.neg_mem ha
  have hr : ∀ x y : R, x ∈ C → x * y ∈ C := by
    intro x y hx
    induction hx using AddSubgroup.closure_induction with
    | mem z hz => exact AddSubgroup.subset_closure (hB y z hz).2
    | zero => rw [zero_mul]; exact C.zero_mem
    | add a b _ _ ha hb => rw [add_mul]; exact C.add_mem ha hb
    | neg a _ ha => rw [neg_mul]; exact C.neg_mem ha
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' (C : Set R) C.zero_mem
    (fun hx hy => C.add_mem hx hy) (fun hx => C.neg_mem hx)
    (fun hy => hl _ _ hy) (fun hx => hr _ _ hx)
  have hmem : ∀ x, x ∈ I ↔ x ∈ C := fun x => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
  rcases eq_bot_or_eq_top I with h | h
  · obtain ⟨b, hb, hb0⟩ := hne
    have : b ∈ I := (hmem b).mpr (AddSubgroup.subset_closure hb)
    rw [h] at this
    exact absurd ((TwoSidedIdeal.mem_bot R).mp this) hb0
  · rw [eq_top_iff]
    intro x _
    have : x ∈ I := by rw [h]; trivial
    exact (hmem x).mp this

lemma part2 (D : Type) [DivisionRing D] (B : Set D) (hB : IsSemigroupIdeal B)
    (hne : ∃ b ∈ B, b ≠ 0) : B = Set.univ := by
  obtain ⟨b, hb, hb0⟩ := hne
  ext x
  simp only [Set.mem_univ, iff_true]
  have := (hB (x * b⁻¹) b hb).1
  rwa [mul_assoc, inv_mul_cancel₀ hb0, mul_one] at this

lemma part4 (K : Type) [Field K] (n r : ℕ) :
    IsSemigroupIdeal {A : Matrix (Fin n) (Fin n) K | A.rank ≤ r} := by
  intro X A hA
  exact ⟨(Matrix.rank_mul_le_right X A).trans hA, (Matrix.rank_mul_le_left A X).trans hA⟩

/-- If `rank M ≤ rank A` then `M = P * A * Q`. -/
lemma factor (K : Type) [Field K] (n : ℕ) (A M : Matrix (Fin n) (Fin n) K)
    (h : M.rank ≤ A.rank) : ∃ P Q : Matrix (Fin n) (Fin n) K, M = P * A * Q := by
  classical
  set f := A.mulVecLin
  set g := M.mulVecLin
  have hfg : Module.finrank K (LinearMap.range g) ≤ Module.finrank K (LinearMap.range f) := h
  obtain ⟨τ, hτ⟩ : ∃ τ : LinearMap.range g →ₗ[K] LinearMap.range f, Function.Injective τ := by
    apply Module.Free.exists_linearMap_injective_of_linearIndependent_of_rank_le
      (Module.finBasis K (LinearMap.range f)).linearIndependent
    rw [Cardinal.mk_fin, ← Module.finrank_eq_rank]
    exact_mod_cast hfg
  let φ : LinearMap.range g →ₗ[K] (Fin n → K) := (LinearMap.range f).subtype ∘ₗ τ
  have hφ : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact Subtype.val_injective.comp hτ
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective φ hφ
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  let P : (Fin n → K) →ₗ[K] (Fin n → K) := (LinearMap.range g).subtype ∘ₗ ψ
  let Q : (Fin n → K) →ₗ[K] (Fin n → K) := ρ ∘ₗ τ ∘ₗ g.rangeRestrict
  refine ⟨LinearMap.toMatrix' P, LinearMap.toMatrix' Q, ?_⟩
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  try simp only [LinearMap.comp_apply]
  have h1 : f (ρ (τ (g.rangeRestrict v))) = (τ (g.rangeRestrict v) : Fin n → K) := by
    have := congrArg (fun F => ((F (τ (g.rangeRestrict v)) : LinearMap.range f) : Fin n → K)) hρ
    simpa using this
  have h2 : ψ (φ (g.rangeRestrict v)) = g.rangeRestrict v := by
    have := congrArg (fun F => F (g.rangeRestrict v)) hψ
    simpa using this
  change M.mulVecLin v = P (f (Q v))
  simp only [Q, LinearMap.comp_apply]
  rw [h1]
  simp only [P, LinearMap.comp_apply]
  change M.mulVecLin v = ((ψ (φ (g.rangeRestrict v)) : LinearMap.range g) : Fin n → K)
  rw [h2]; rfl

lemma part3 (K : Type) [Field K] (n : ℕ) (B : Set (Matrix (Fin n) (Fin n) K))
    (hB : IsSemigroupIdeal B) (hne : B.Nonempty) : ∃ r ≤ n, B = {A | A.rank ≤ r} := by
  classical
  obtain ⟨b, hb⟩ := hne
  have h0 : (0 : Matrix (Fin n) (Fin n) K) ∈ B := by
    have := (hB 0 b hb).1; rwa [zero_mul] at this
  have hle : ∀ A : Matrix (Fin n) (Fin n) K, A.rank ≤ n := fun A => by
    simpa using Matrix.rank_le_card_width A
  let r := Nat.findGreatest (fun k => ∃ A ∈ B, A.rank = k) n
  have hr : ∃ A ∈ B, A.rank = r := by
    exact Nat.findGreatest_spec (P := fun k => ∃ A ∈ B, A.rank = k) (Nat.zero_le n)
      ⟨0, h0, by simp⟩
  refine ⟨r, Nat.findGreatest_le n, ?_⟩
  ext M
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hM
    exact Nat.le_findGreatest (hle M) ⟨M, hM, rfl⟩
  · intro hM
    obtain ⟨A, hA, hAr⟩ := hr
    obtain ⟨P, Q, hPQ⟩ := factor K n A M (hAr ▸ hM)
    rw [hPQ]
    exact (hB Q (P * A) (hB P A hA).1).2

lemma part5 (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) :
    IsSemigroupIdeal {A : Matrix (Fin n) (Fin n) K | A.rank ≤ n - 1} ∧
      AddSubgroup.closure {A : Matrix (Fin n) (Fin n) K | A.rank ≤ n - 1} = ⊤ ∧
      {A : Matrix (Fin n) (Fin n) K | A.rank ≤ n - 1} ≠ Set.univ := by
  classical
  refine ⟨part4 K n (n - 1), ?_, ?_⟩
  · rw [eq_top_iff]
    intro M _
    rw [Matrix.matrix_eq_sum_single M]
    refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.sum_mem _ fun j _ => ?_
    apply AddSubgroup.subset_closure
    show (Matrix.single i j (M i j)).rank ≤ n - 1
    have : Matrix.single i j (M i j) = Matrix.vecMulVec (Pi.single i (M i j)) (Pi.single j 1) := by
      ext a b
      simp [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.single_apply]
      by_cases ha : a = i <;> by_cases hb : b = j <;> aesop
    rw [this]
    exact (Matrix.rank_vecMulVec_le _ _).trans (by omega)
  · intro h
    have : (1 : Matrix (Fin n) (Fin n) K) ∈ {A : Matrix (Fin n) (Fin n) K | A.rank ≤ n - 1} := by
      rw [h]; trivial
    simp only [Set.mem_ofPred_eq, Matrix.rank_one, Fintype.card_fin] at this
    omega

theorem sol_aux : type_of% @OMA.S_mo_408227_c2.main :=
  ⟨part1, part2, part3, part4, part5⟩

end OMA.P408

theorem OMA.solution : type_of% @OMA.S_mo_408227_c2.main := OMA.P408.sol_aux
