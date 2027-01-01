import OMAStatements.S_mo_172788_c2
-- Problem: mo-172788-c2
-- Upstream: open-math-agents statements/mo-172788-c2.lean (declaration OMA.S_mo_172788_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Part 1: testing the bracket condition on coordinate functions gives `M J Mᵀ = J` for the Jacobian
matrix `M` and `J = [[0, 1], [-1, 0]]`; since `J² = -1` this makes `M` invertible and yields
`Mᵀ J M = J`, i.e. the derivative preserves `omega`. Part 2: the shear is a transvection, of
determinant 1, hence preserves Lebesgue measure, but is not symplectic, so by part 1 its Koopman
operator does not preserve brackets. -/

namespace OMA.P172
open OMA.S_mo_172788_c2 MeasureTheory Matrix

noncomputable def J (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

lemma JJ (n : ℕ) : J n * J n = -1 := by
  simp [J, Matrix.fromBlocks_multiply]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]; simp

lemma omega_eq {n : ℕ} (u v : E n) : omega u v = u ⬝ᵥ (J n *ᵥ v) := by
  simp [omega, dotProduct, mulVec, Fintype.sum_sum_type, J, Matrix.one_apply,
    Finset.sum_sub_distrib]
  ring

lemma sum_e {n : ℕ} (w : E n) : w = ∑ m, w m • e m := by
  ext j; simp [e, Pi.single_apply, Finset.sum_apply]

lemma fd_proj {n : ℕ} (φ : E n → E n) (hφ : Differentiable ℝ φ) (z : E n) (k : Fin n ⊕ Fin n)
    (u : E n) : fderiv ℝ ((fun w : E n => w k) ∘ φ) z u = fderiv ℝ φ z u k := by
  have h : (fun w : E n => w k) = ⇑(ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin n ⊕ Fin n => ℝ) k) := rfl
  rw [h, fderiv_comp z (ContinuousLinearMap.differentiableAt _) (hφ z),
    ContinuousLinearMap.fderiv]
  rfl

lemma part1 (n : ℕ) (φ : E n → E n) (hφ : Differentiable ℝ φ)
    (hK : KoopmanPreservesBracket φ) : IsSymplectic φ := by
  intro z u v
  set A := fderiv ℝ φ z
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun k m => A (e m) k
  have hAv : ∀ w, A w = M *ᵥ w := by
    intro w; ext k
    conv_lhs => rw [sum_e w]
    simp [M, mulVec, dotProduct, map_sum, map_smul, Finset.sum_apply, mul_comm]
  have hdiff : ∀ k : Fin n ⊕ Fin n, Differentiable ℝ (fun w : E n => w k) :=
    fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) k).differentiable
  have hfd : ∀ (k : Fin n ⊕ Fin n) (y u : E n), fderiv ℝ (fun w : E n => w k) y u = u k := by
    intro k y u
    have h : (fun w : E n => w k) = ⇑(ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n ⊕ Fin n => ℝ) k) := rfl
    rw [h, ContinuousLinearMap.fderiv]; rfl
  have hMJ : M * J n * Mᵀ = J n := by
    ext k l
    have key := hK (fun w => w k) (fun w => w l) (hdiff k) (hdiff l) z
    simp only [poissonBracket, fd_proj φ hφ z, hfd] at key
    calc (M * J n * Mᵀ) k l
        = ∑ x, (A (e (Sum.inl x)) k * A (e (Sum.inr x)) l -
            A (e (Sum.inr x)) k * A (e (Sum.inl x)) l) := by
          simp [M, J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
            Finset.sum_sub_distrib]
          ring
      _ = _ := key
      _ = J n k l := by
          rcases k with a | a <;> rcases l with b | b <;>
            simp [J, e, Pi.single_apply, Matrix.one_apply, eq_comm]
  have hinv : M * (J n * Mᵀ * (-J n)) = 1 := by
    calc M * (J n * Mᵀ * (-J n)) = (M * J n * Mᵀ) * (-J n) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMJ, Matrix.mul_neg, JJ, neg_neg]
  have h2 : (J n * Mᵀ * (-J n)) * M = 1 := mul_eq_one_comm.mp hinv
  have hT : Mᵀ * J n * M = J n := by
    have h3 : J n * (J n * Mᵀ * (-J n) * M) = J n := by rw [h2, Matrix.mul_one]
    have h4 : J n * (J n * Mᵀ * (-J n) * M) = -(J n * J n * (Mᵀ * J n * M)) := by
      simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
    rw [h4, JJ] at h3
    simpa using h3
  rw [omega_eq, omega_eq, hAv u, hAv v]
  rw [show (M *ᵥ u) = u ᵥ* Mᵀ from (Matrix.vecMul_transpose M u).symm, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT]

noncomputable def L : E 2 →L[ℝ] E 2 :=
  ContinuousLinearMap.id ℝ (E 2) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 => ℝ) (Sum.inl 1)).smulRight
      (e (Sum.inl 0))

lemma hsh : shear = ⇑L := by
  funext z; ext k
  simp only [shear, L, e, _root_.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.add_apply,
    Pi.smul_apply, Function.update_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp_all

lemma not_symp : ¬ IsSymplectic shear := by
  intro h
  have := h 0 (e (Sum.inl 1)) (e (Sum.inr 0))
  rw [hsh, ContinuousLinearMap.fderiv] at this
  simp [omega, L, e, Fin.sum_univ_two, Pi.single_apply] at this

lemma mp : MeasurePreserving shear volume volume := by
  rw [hsh]
  refine ⟨L.continuous.measurable, ?_⟩
  have hdet : LinearMap.det (L : E 2 →ₗ[ℝ] E 2) = 1 := by
    rw [← LinearMap.det_toMatrix']
    have : LinearMap.toMatrix' (L : E 2 →ₗ[ℝ] E 2) = Matrix.transvection (Sum.inl 0) (Sum.inl 1) 1 := by
      ext i j
      rw [LinearMap.toMatrix'_apply]
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [L, e, Matrix.transvection, Matrix.one_apply, Matrix.single_apply, Pi.single_apply]
    rw [this, Matrix.det_transvection_of_ne _ _ (by simp)]
  have := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := (L : E 2 →ₗ[ℝ] E 2))
    (by rw [hdet]; norm_num)
  rw [hdet] at this
  simpa using this

theorem sol_aux : type_of% @OMA.S_mo_172788_c2.main :=
  ⟨part1, mp, fun hk => not_symp (part1 2 shear (hsh ▸ L.differentiable) hk)⟩

end OMA.P172

theorem OMA.solution : type_of% @OMA.S_mo_172788_c2.main := OMA.P172.sol_aux
