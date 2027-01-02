import OMAStatements.S_mo_47378_c2
-- Problem: mo-47378-c2
-- Upstream: open-math-agents statements/mo-47378-c2.lean (declaration OMA.S_mo_47378_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Both zig-zag identities are checked elementwise (`LinearMap.ext`). First: `m ↦ 1 ⊗ m ↦ Σ_i (e_i ⊗ e_i*) ⊗ m ↦ Σ_i e_i ⊗ (e_i* ⊗ m) ↦ Σ_i e_i ⊗ m_i ↦ Σ_i m_i • e_i = m` (`Finset.univ_sum_single`). Second: `φ ↦ φ ⊗ 1 ↦ Σ_i φ ⊗ (e_i ⊗ e_i*) ↦ Σ_i (φ ⊗ e_i) ⊗ e_i* ↦ Σ_i φ(e_i) • e_i*`, and evaluating at `v = Σ_i v_i e_i` gives `Σ_i φ(e_i) v_i = φ v` by linearity.
-/

namespace OMA.P4737
open OMA.S_mo_47378_c2

theorem sol_aux :
    ∀ (R : Type) [CommRing R] (n : ℕ),
      let M := Fin n → R
      let D := Module.Dual R M
      (TensorProduct.rid R M).toLinearMap ∘ₗ
        LinearMap.lTensor M (ev R n) ∘ₗ
        (TensorProduct.assoc R M D M).toLinearMap ∘ₗ
        LinearMap.rTensor M (coev R n) ∘ₗ
        (TensorProduct.lid R M).symm.toLinearMap = LinearMap.id ∧
      (TensorProduct.lid R D).toLinearMap ∘ₗ
        LinearMap.rTensor D (ev R n) ∘ₗ
        (TensorProduct.assoc R D M D).symm.toLinearMap ∘ₗ
        LinearMap.lTensor D (coev R n) ∘ₗ
        (TensorProduct.rid R D).symm.toLinearMap = LinearMap.id := by
  intro R _ n M D
  constructor
  · apply LinearMap.ext
    intro m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply,
      LinearMap.rTensor_tmul, coev, LinearMap.toSpanSingleton_apply, one_smul,
      TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, ev,
      TensorProduct.lift.tmul, LinearMap.id_apply, TensorProduct.rid_tmul, LinearMap.proj_apply]
    have e : ∀ x : Fin n, m x • (Pi.single x (1 : R) : Fin n → R) = Pi.single x (m x) := by
      intro x; rw [← Pi.single_smul', smul_eq_mul, mul_one]
    simp only [e]
    exact Finset.univ_sum_single m
  · apply LinearMap.ext
    intro φ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      LinearMap.lTensor_tmul, coev, LinearMap.toSpanSingleton_apply, one_smul,
      TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, ev,
      TensorProduct.lift.tmul, LinearMap.id_apply, TensorProduct.lid_tmul]
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    have hs : ∀ i, (φ (Pi.single i 1) • (LinearMap.proj i : Module.Dual R M)) v =
        φ (Pi.single i 1) * v i := fun i => rfl
    simp only [hs]
    have hv : v = ∑ i, v i • (Pi.single i (1 : R) : Fin n → R) := by
      have e : ∀ x : Fin n, v x • (Pi.single x (1 : R) : Fin n → R) = Pi.single x (v x) := by
        intro x; rw [← Pi.single_smul', smul_eq_mul, mul_one]
      simp only [e]
      exact (Finset.univ_sum_single v).symm
    conv_rhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]

end OMA.P4737

theorem OMA.solution : type_of% @OMA.S_mo_47378_c2.main := OMA.P4737.sol_aux
