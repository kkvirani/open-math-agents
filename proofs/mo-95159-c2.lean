import OMAStatements.S_mo_95159_c2

-- Problem: mo-95159-c2
-- Upstream: open-math-agents statements/mo-95159-c2.lean (declaration OMA.S_mo_95159_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
We construct the explicit direct limit `DirLim A` of any sequential diagram `A : ℕ ⥤ CommAlgCat.{0} K`,
disprove regularity preservation using `ℝ[X]` with transition maps `X ↦ X^(2^(j-i))` (non-Noetherian
colimit), and establish reducedness and integral domain preservation/reflection via `colimit_exists_rep`
and `colimit_eq_iff`.
-/

namespace OMA.P1

open OMA.S_mo_95159_c2

open CategoryTheory CategoryTheory.Limits

section DirLim

variable {K : Type} [Field K] (A : ℕ ⥤ CommAlgCat.{0} K)

private def DRel (p q : Σ i : ℕ, A.obj i) : Prop :=
  ∃ (k : ℕ) (h1 : p.1 ≤ k) (h2 : q.1 ≤ k),
    (A.map (homOfLE h1)).hom p.2 = (A.map (homOfLE h2)).hom q.2

private lemma map_comp_apply {i j k : ℕ} (h1 : i ≤ j) (h2 : j ≤ k) (x : A.obj i) :
    (A.map (homOfLE h2)).hom ((A.map (homOfLE h1)).hom x) =
      (A.map (homOfLE (le_trans h1 h2))).hom x := by
  have hc : homOfLE h1 ≫ homOfLE h2 = homOfLE (le_trans h1 h2) := rfl
  rw [← hc, A.map_comp]
  rfl

private lemma map_id_apply {i : ℕ} (x : A.obj i) :
    (A.map (homOfLE (le_refl i))).hom x = x := by
  have hid : homOfLE (le_refl i) = 𝟙 i := rfl
  rw [hid, A.map_id]
  rfl

private def dSetoid : Setoid (Σ i : ℕ, A.obj i) where
  r := DRel A
  iseqv :=
    { refl := fun p => ⟨p.1, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨k, h1, h2, h⟩ => ⟨k, h2, h1, h.symm⟩
      trans := fun {p q r} ⟨k₁, h1, h2, e1⟩ ⟨k₂, h3, h4, e2⟩ => by
        let k := max k₁ k₂
        refine ⟨k, le_trans h1 (le_max_left _ _), le_trans h4 (le_max_right _ _), ?_⟩
        rw [← map_comp_apply A h1 (le_max_left k₁ k₂), e1, map_comp_apply A h2 (le_max_left k₁ k₂),
          ← map_comp_apply A h3 (le_max_right k₁ k₂), e2, map_comp_apply A h4 (le_max_right k₁ k₂)] }

private def DirLim : Type := Quotient (dSetoid A)

private def dlOf (i : ℕ) (x : A.obj i) : DirLim A :=
  @Quotient.mk _ (dSetoid A) ⟨i, x⟩

private lemma dlOf_eq_iff {i j : ℕ} {x : A.obj i} {y : A.obj j} :
    dlOf A i x = dlOf A j y ↔
      ∃ (k : ℕ) (h1 : i ≤ k) (h2 : j ≤ k),
        (A.map (homOfLE h1)).hom x = (A.map (homOfLE h2)).hom y :=
  @Quotient.eq _ (dSetoid A) ⟨i, x⟩ ⟨j, y⟩

private lemma dlOf_map {i j : ℕ} (h : i ≤ j) (x : A.obj i) :
    dlOf A j ((A.map (homOfLE h)).hom x) = dlOf A i x := by
  rw [dlOf_eq_iff]
  exact ⟨j, le_rfl, h, map_id_apply A _⟩

private lemma dl_exists (z : DirLim A) : ∃ i x, dlOf A i x = z :=
  Quotient.inductionOn z fun ⟨i, x⟩ => ⟨i, x, rfl⟩

private lemma dl_exists₂ (z₁ z₂ : DirLim A) :
    ∃ (i : ℕ) (x y : A.obj i), dlOf A i x = z₁ ∧ dlOf A i y = z₂ := by
  obtain ⟨i₁, x₁, rfl⟩ := dl_exists A z₁
  obtain ⟨i₂, x₂, rfl⟩ := dl_exists A z₂
  refine ⟨max i₁ i₂, (A.map (homOfLE (le_max_left i₁ i₂))).hom x₁,
    (A.map (homOfLE (le_max_right i₁ i₂))).hom x₂, dlOf_map A _ _, dlOf_map A _ _⟩

private lemma dl_exists₃ (z₁ z₂ z₃ : DirLim A) :
    ∃ (i : ℕ) (x y w : A.obj i), dlOf A i x = z₁ ∧ dlOf A i y = z₂ ∧ dlOf A i w = z₃ := by
  obtain ⟨i₁, x₁, y₁, rfl, rfl⟩ := dl_exists₂ A z₁ z₂
  obtain ⟨i₂, w₂, rfl⟩ := dl_exists A z₃
  refine ⟨max i₁ i₂, (A.map (homOfLE (le_max_left i₁ i₂))).hom x₁,
    (A.map (homOfLE (le_max_left i₁ i₂))).hom y₁,
    (A.map (homOfLE (le_max_right i₁ i₂))).hom w₂,
    dlOf_map A _ _, dlOf_map A _ _, dlOf_map A _ _⟩

private def dlAdd : DirLim A → DirLim A → DirLim A :=
  Quotient.lift₂
    (fun p q => dlOf A (max p.1 q.1)
      ((A.map (homOfLE (le_max_left p.1 q.1))).hom p.2 +
       (A.map (homOfLE (le_max_right p.1 q.1))).hom q.2))
    (fun ⟨i₁, x₁⟩ ⟨j₁, y₁⟩ ⟨i₂, x₂⟩ ⟨j₂, y₂⟩ ⟨k₁, hi1, hi2, hx⟩ ⟨k₂, hj1, hj2, hy⟩ => by
      rw [dlOf_eq_iff]
      let k := max (max k₁ k₂) (max (max i₁ j₁) (max i₂ j₂))
      have hk1 : max i₁ j₁ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
      have hk2 : max i₂ j₂ ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
      refine ⟨k, hk1, hk2, ?_⟩
      simp only [map_add, map_comp_apply]
      have hx' : (A.map (homOfLE (le_trans (le_max_left i₁ j₁) hk1))).hom x₁ =
          (A.map (homOfLE (le_trans (le_max_left i₂ j₂) hk2))).hom x₂ := by
        have hk1k : k₁ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
        rw [← map_comp_apply A hi1 hk1k, hx, map_comp_apply A hi2 hk1k]
      have hy' : (A.map (homOfLE (le_trans (le_max_right i₁ j₁) hk1))).hom y₁ =
          (A.map (homOfLE (le_trans (le_max_right i₂ j₂) hk2))).hom y₂ := by
        have hk2k : k₂ ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
        rw [← map_comp_apply A hj1 hk2k, hy, map_comp_apply A hj2 hk2k]
      rw [hx', hy'])

private def dlMul : DirLim A → DirLim A → DirLim A :=
  Quotient.lift₂
    (fun p q => dlOf A (max p.1 q.1)
      ((A.map (homOfLE (le_max_left p.1 q.1))).hom p.2 *
       (A.map (homOfLE (le_max_right p.1 q.1))).hom q.2))
    (fun ⟨i₁, x₁⟩ ⟨j₁, y₁⟩ ⟨i₂, x₂⟩ ⟨j₂, y₂⟩ ⟨k₁, hi1, hi2, hx⟩ ⟨k₂, hj1, hj2, hy⟩ => by
      rw [dlOf_eq_iff]
      let k := max (max k₁ k₂) (max (max i₁ j₁) (max i₂ j₂))
      have hk1 : max i₁ j₁ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
      have hk2 : max i₂ j₂ ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
      refine ⟨k, hk1, hk2, ?_⟩
      simp only [map_mul, map_comp_apply]
      have hx' : (A.map (homOfLE (le_trans (le_max_left i₁ j₁) hk1))).hom x₁ =
          (A.map (homOfLE (le_trans (le_max_left i₂ j₂) hk2))).hom x₂ := by
        have hk1k : k₁ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
        rw [← map_comp_apply A hi1 hk1k, hx, map_comp_apply A hi2 hk1k]
      have hy' : (A.map (homOfLE (le_trans (le_max_right i₁ j₁) hk1))).hom y₁ =
          (A.map (homOfLE (le_trans (le_max_right i₂ j₂) hk2))).hom y₂ := by
        have hk2k : k₂ ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
        rw [← map_comp_apply A hj1 hk2k, hy, map_comp_apply A hj2 hk2k]
      rw [hx', hy'])

private def dlNeg : DirLim A → DirLim A :=
  Quotient.lift (fun p => dlOf A p.1 (-p.2)) (fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ ⟨k, h1, h2, hx⟩ => by
    rw [dlOf_eq_iff]
    exact ⟨k, h1, h2, by simp only [map_neg, hx]⟩)

private lemma dlAdd_of (i : ℕ) (x y : A.obj i) :
    dlAdd A (dlOf A i x) (dlOf A i y) = dlOf A i (x + y) := by
  change dlOf A (max i i) _ = dlOf A i (x + y)
  rw [dlOf_eq_iff]
  refine ⟨i, max_le le_rfl le_rfl, le_rfl, ?_⟩
  simp only [map_add, map_comp_apply, map_id_apply]

private lemma dlMul_of (i : ℕ) (x y : A.obj i) :
    dlMul A (dlOf A i x) (dlOf A i y) = dlOf A i (x * y) := by
  change dlOf A (max i i) _ = dlOf A i (x * y)
  rw [dlOf_eq_iff]
  refine ⟨i, max_le le_rfl le_rfl, le_rfl, ?_⟩
  simp only [map_mul, map_comp_apply, map_id_apply]

private lemma dlNeg_of (i : ℕ) (x : A.obj i) :
    dlNeg A (dlOf A i x) = dlOf A i (-x) := rfl

private lemma dlOf_zero (i : ℕ) : dlOf A i 0 = dlOf A 0 0 := by
  rw [dlOf_eq_iff]
  exact ⟨i, le_rfl, Nat.zero_le i, by simp⟩

private lemma dlOf_one (i : ℕ) : dlOf A i 1 = dlOf A 0 1 := by
  rw [dlOf_eq_iff]
  exact ⟨i, le_rfl, Nat.zero_le i, by simp⟩

local instance dlAddInst : Add (DirLim A) := ⟨dlAdd A⟩
local instance dlZeroInst : Zero (DirLim A) := ⟨dlOf A 0 0⟩
local instance dlNegInst : Neg (DirLim A) := ⟨dlNeg A⟩
local instance dlMulInst : Mul (DirLim A) := ⟨dlMul A⟩
local instance dlOneInst : One (DirLim A) := ⟨dlOf A 0 1⟩

local instance dlCommRing : CommRing (DirLim A) :=
  CommRing.ofMinimalAxioms
    (add_assoc := fun a b c => by
      obtain ⟨i, x, y, z, rfl, rfl, rfl⟩ := dl_exists₃ A a b c
      change dlAdd A (dlAdd A (dlOf A i x) (dlOf A i y)) (dlOf A i z) =
        dlAdd A (dlOf A i x) (dlAdd A (dlOf A i y) (dlOf A i z))
      simp only [dlAdd_of, add_assoc])
    (zero_add := fun a => by
      obtain ⟨i, x, rfl⟩ := dl_exists A a
      change dlAdd A (dlOf A 0 0) (dlOf A i x) = dlOf A i x
      rw [← dlOf_zero A i, dlAdd_of, zero_add])
    (neg_add_cancel := fun a => by
      obtain ⟨i, x, rfl⟩ := dl_exists A a
      change dlAdd A (dlNeg A (dlOf A i x)) (dlOf A i x) = dlOf A 0 0
      rw [dlNeg_of, dlAdd_of, neg_add_cancel, dlOf_zero A i])
    (mul_assoc := fun a b c => by
      obtain ⟨i, x, y, z, rfl, rfl, rfl⟩ := dl_exists₃ A a b c
      change dlMul A (dlMul A (dlOf A i x) (dlOf A i y)) (dlOf A i z) =
        dlMul A (dlOf A i x) (dlMul A (dlOf A i y) (dlOf A i z))
      simp only [dlMul_of, mul_assoc])
    (mul_comm := fun a b => by
      obtain ⟨i, x, y, rfl, rfl⟩ := dl_exists₂ A a b
      change dlMul A (dlOf A i x) (dlOf A i y) = dlMul A (dlOf A i y) (dlOf A i x)
      simp only [dlMul_of, mul_comm])
    (one_mul := fun a => by
      obtain ⟨i, x, rfl⟩ := dl_exists A a
      change dlMul A (dlOf A 0 1) (dlOf A i x) = dlOf A i x
      rw [← dlOf_one A i, dlMul_of, one_mul])
    (left_distrib := fun a b c => by
      obtain ⟨i, x, y, z, rfl, rfl, rfl⟩ := dl_exists₃ A a b c
      change dlMul A (dlOf A i x) (dlAdd A (dlOf A i y) (dlOf A i z)) =
        dlAdd A (dlMul A (dlOf A i x) (dlOf A i y)) (dlMul A (dlOf A i x) (dlOf A i z))
      simp only [dlAdd_of, dlMul_of, left_distrib])

private def dlOfRingHom (i : ℕ) : A.obj i →+* DirLim A where
  toFun := dlOf A i
  map_one' := dlOf_one A i
  map_mul' := fun x y => (dlMul_of A i x y).symm
  map_zero' := dlOf_zero A i
  map_add' := fun x y => (dlAdd_of A i x y).symm

local instance dlAlgebra : Algebra K (DirLim A) :=
  ((dlOfRingHom A 0).comp (algebraMap K (A.obj 0))).toAlgebra

private def dlOfAlgHom (i : ℕ) : A.obj i →ₐ[K] DirLim A where
  toRingHom := dlOfRingHom A i
  commutes' := fun r => by
    change dlOf A i (algebraMap K (A.obj i) r) = dlOf A 0 (algebraMap K (A.obj 0) r)
    rw [dlOf_eq_iff]
    refine ⟨i, le_rfl, Nat.zero_le i, ?_⟩
    simp only [AlgHom.commutes]

private def dlObj : CommAlgCat.{0} K := CommAlgCat.of K (DirLim A)

private def dlCocone : Cocone A where
  pt := dlObj A
  ι :=
    { app := fun i => CommAlgCat.ofHom (dlOfAlgHom A i)
      naturality := fun {i j} f => by
        ext x
        exact dlOf_map A (leOfHom f) x }

private def dlIsColimit : IsColimit (dlCocone A) where
  desc s :=
    CommAlgCat.ofHom
      { toFun := Quotient.lift (fun p => (s.ι.app p.1).hom p.2)
          (fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ ⟨k, h1, h2, hx⟩ => by
            have w1 := congrArg (fun m => m.hom x₁) (s.w (homOfLE h1))
            have w2 := congrArg (fun m => m.hom x₂) (s.w (homOfLE h2))
            change (s.ι.app k).hom ((A.map (homOfLE h1)).hom x₁) = (s.ι.app i₁).hom x₁ at w1
            change (s.ι.app k).hom ((A.map (homOfLE h2)).hom x₂) = (s.ι.app i₂).hom x₂ at w2
            rw [← w1, ← w2, hx])
        map_one' := map_one (s.ι.app 0).hom
        map_mul' := fun a b => by
          obtain ⟨i, x, y, rfl, rfl⟩ := dl_exists₂ A a b
          change Quotient.lift _ _ (dlMul A (dlOf A i x) (dlOf A i y)) = _
          rw [dlMul_of]
          exact map_mul (s.ι.app i).hom x y
        map_zero' := map_zero (s.ι.app 0).hom
        map_add' := fun a b => by
          obtain ⟨i, x, y, rfl, rfl⟩ := dl_exists₂ A a b
          change Quotient.lift _ _ (dlAdd A (dlOf A i x) (dlOf A i y)) = _
          rw [dlAdd_of]
          exact map_add (s.ι.app i).hom x y
        commutes' := fun r => (s.ι.app 0).hom.commutes r }
  fac s i := by
    ext x
    rfl
  uniq s m hm := by
    ext z
    obtain ⟨i, x, rfl⟩ := dl_exists A z
    have hi := congrArg (fun g => g.hom x) (hm i)
    exact hi

private lemma colimit_exists_rep (c : Cocone A) (hc : IsColimit c) (x : c.pt) :
    ∃ (i : ℕ) (a : A.obj i), (c.ι.app i).hom a = x := by
  let iso := hc.coconePointUniqueUpToIso (dlIsColimit A)
  obtain ⟨i, a, ha⟩ := dl_exists A (iso.hom.hom x)
  refine ⟨i, a, ?_⟩
  have hfac := congrArg (fun m => m.hom a) (hc.comp_coconePointUniqueUpToIso_hom (dlIsColimit A) i)
  change iso.hom.hom ((c.ι.app i).hom a) = dlOf A i a at hfac
  have hinj : Function.Injective iso.hom.hom := by
    intro u v huv
    have := congrArg iso.inv.hom huv
    have h1 := congrArg (fun m => m.hom u) iso.hom_inv_id
    have h2 := congrArg (fun m => m.hom v) iso.hom_inv_id
    exact h1.symm.trans (this.trans h2)
  exact hinj (hfac.trans ha)

private lemma colimit_eq_iff (c : Cocone A) (hc : IsColimit c) {i j : ℕ}
    {a : A.obj i} {b : A.obj j} :
    (c.ι.app i).hom a = (c.ι.app j).hom b ↔
      ∃ (k : ℕ) (h1 : i ≤ k) (h2 : j ≤ k),
        (A.map (homOfLE h1)).hom a = (A.map (homOfLE h2)).hom b := by
  let iso := hc.coconePointUniqueUpToIso (dlIsColimit A)
  have hfac1 := congrArg (fun m => m.hom a) (hc.comp_coconePointUniqueUpToIso_hom (dlIsColimit A) i)
  have hfac2 := congrArg (fun m => m.hom b) (hc.comp_coconePointUniqueUpToIso_hom (dlIsColimit A) j)
  change iso.hom.hom ((c.ι.app i).hom a) = dlOf A i a at hfac1
  change iso.hom.hom ((c.ι.app j).hom b) = dlOf A j b at hfac2
  have hinj : Function.Injective iso.hom.hom := by
    intro u v huv
    have := congrArg iso.inv.hom huv
    have h1 := congrArg (fun m => m.hom u) iso.hom_inv_id
    have h2 := congrArg (fun m => m.hom v) iso.hom_inv_id
    exact h1.symm.trans (this.trans h2)
  rw [← hinj.eq_iff, hfac1, hfac2]
  exact dlOf_eq_iff A

private lemma colimit_ι_injective (c : Cocone A) (hc : IsColimit c)
    (hinj : ∀ (i j : ℕ) (f : i ⟶ j), Function.Injective (A.map f)) (i : ℕ) :
    Function.Injective (c.ι.app i).hom := by
  intro a b hab
  obtain ⟨k, h1, h2, heq⟩ := (colimit_eq_iff A c hc).mp hab
  exact hinj i k (homOfLE h1) heq

end DirLim

private noncomputable def counterDiag : ℕ ⥤ CommAlgCat.{0} ℝ where
  obj _ := CommAlgCat.of ℝ (Polynomial ℝ)
  map {i j} _ := CommAlgCat.ofHom (Polynomial.aeval (Polynomial.X ^ (2 ^ (j - i)) : Polynomial ℝ))
  map_id i := by
    ext
    simp
  map_comp {i j k} f g := by
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom g
    ext
    simp only [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, AlgHom.comp_apply,
      Polynomial.aeval_X, map_pow, ← pow_mul, ← pow_add]
    congr 3
    omega

private lemma counterDiag_map_apply {i j : ℕ} (h : i ≤ j) (p : Polynomial ℝ) :
    (counterDiag.map (homOfLE h)).hom p =
      Polynomial.aeval (Polynomial.X ^ (2 ^ (j - i)) : Polynomial ℝ) p := rfl

private lemma part1 :
    ¬ ∀ (K : Type) [Field K] [PerfectField K] [TopologicalSpace K]
        [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] [LocallyCompactSpace K],
        ¬ DiscreteTopology K →
        ∀ (A : ℕ ⥤ CommAlgCat.{0} K) (c : Cocone A),
          (∀ i : ℕ, Algebra.FiniteType K (A.obj i)) → IsColimit c →
            (IsRegularRing c.pt ↔ ∀ i : ℕ, IsRegularRing (A.obj i)) := by
  intro hAll
  have hndisc : ¬ DiscreteTopology ℝ := by
    intro hdisc
    have hopen : IsOpen ({(0 : ℝ)} : Set ℝ) := isOpen_discrete _
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen 0 rfl
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have h0 : ε / 2 = 0 := hball hmem
    linarith
  have hft : ∀ i : ℕ, Algebra.FiniteType ℝ (counterDiag.obj i) := fun _ =>
    inferInstanceAs (Algebra.FiniteType ℝ (Polynomial ℝ))
  have hreg_stages : ∀ i : ℕ, IsRegularRing (counterDiag.obj i) := fun _ =>
    inferInstanceAs (IsRegularRing (Polynomial ℝ))
  have hiff := hAll ℝ hndisc counterDiag (dlCocone counterDiag) hft (dlIsColimit counterDiag)
  have hreg_colim : IsRegularRing (dlCocone counterDiag).pt := hiff.mpr hreg_stages
  have _ : IsNoetherianRing (dlCocone counterDiag).pt := hreg_colim.toIsNoetherian
  let x : ℕ → (dlCocone counterDiag).pt := fun n =>
    ((dlCocone counterDiag).ι.app n).hom Polynomial.X
  have hx_sq : ∀ n : ℕ, x n = x (n + 1) ^ 2 := by
    intro n
    have hw := congrArg (fun m => m.hom (Polynomial.X : Polynomial ℝ))
      ((dlCocone counterDiag).w (homOfLE (Nat.le_succ n)))
    change ((dlCocone counterDiag).ι.app (n + 1)).hom
        ((counterDiag.map (homOfLE (Nat.le_succ n))).hom Polynomial.X) = x n at hw
    rw [counterDiag_map_apply, Polynomial.aeval_X] at hw
    have hsub : n + 1 - n = 1 := by omega
    rw [hsub, pow_one] at hw
    have hmp : ((dlCocone counterDiag).ι.app (n + 1)).hom ((Polynomial.X : Polynomial ℝ) ^ 2) =
        x (n + 1) ^ 2 :=
      map_pow ((dlCocone counterDiag).ι.app (n + 1)).hom (Polynomial.X : Polynomial ℝ) 2
    exact hw.symm.trans hmp
  let I : ℕ →o Ideal (dlCocone counterDiag).pt :=
    { toFun := fun n => Ideal.span {x n}
      monotone' := monotone_nat_of_le_succ fun n => by
        rw [Ideal.span_singleton_le_span_singleton, hx_sq n]
        exact dvd_pow_self _ (by decide) }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance I
  have hmem : x (N + 1) ∈ Ideal.span {x N} := by
    change x (N + 1) ∈ I N
    rw [hN (N + 1) (Nat.le_succ N)]
    exact Ideal.subset_span rfl
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨r, hr⟩
  obtain ⟨m, p, hp⟩ := colimit_exists_rep counterDiag (dlCocone counterDiag) (dlIsColimit counterDiag) r
  let s := max m (N + 1)
  have hm_s : m ≤ s := le_max_left _ _
  have hN1_s : N + 1 ≤ s := le_max_right _ _
  have hN_s : N ≤ s := le_trans (Nat.le_succ N) hN1_s
  have hxN1 : x (N + 1) = ((dlCocone counterDiag).ι.app s).hom (Polynomial.X ^ (2 ^ (s - (N + 1)))) := by
    have hw := congrArg (fun g => g.hom (Polynomial.X : Polynomial ℝ))
      ((dlCocone counterDiag).w (homOfLE hN1_s))
    change ((dlCocone counterDiag).ι.app s).hom
        ((counterDiag.map (homOfLE hN1_s)).hom Polynomial.X) = x (N + 1) at hw
    rw [counterDiag_map_apply, Polynomial.aeval_X] at hw
    exact hw.symm
  have hxN : x N = ((dlCocone counterDiag).ι.app s).hom (Polynomial.X ^ (2 ^ (s - N))) := by
    have hw := congrArg (fun g => g.hom (Polynomial.X : Polynomial ℝ))
      ((dlCocone counterDiag).w (homOfLE hN_s))
    change ((dlCocone counterDiag).ι.app s).hom
        ((counterDiag.map (homOfLE hN_s)).hom Polynomial.X) = x N at hw
    rw [counterDiag_map_apply, Polynomial.aeval_X] at hw
    exact hw.symm
  have hr_s : r = ((dlCocone counterDiag).ι.app s).hom ((counterDiag.map (homOfLE hm_s)).hom p) := by
    have hw := congrArg (fun g => g.hom p) ((dlCocone counterDiag).w (homOfLE hm_s))
    exact hp.symm.trans hw.symm
  rw [hxN1, hxN, hr_s, ← map_mul] at hr
  obtain ⟨k, h1, h2, heq⟩ := (colimit_eq_iff counterDiag (dlCocone counterDiag) (dlIsColimit counterDiag)).mp hr
  set q : Polynomial ℝ :=
    (counterDiag.map (homOfLE h2)).hom ((counterDiag.map (homOfLE hm_s)).hom p)
  have heq' : (Polynomial.X : Polynomial ℝ) ^ (2 ^ (k - (N + 1))) =
      (Polynomial.X : Polynomial ℝ) ^ (2 ^ (k - N)) * q := by
    have hL : (counterDiag.map (homOfLE h1)).hom ((Polynomial.X : Polynomial ℝ) ^ (2 ^ (s - (N + 1)))) =
        (Polynomial.X : Polynomial ℝ) ^ (2 ^ (k - (N + 1))) := by
      change Polynomial.aeval ((Polynomial.X : Polynomial ℝ) ^ (2 ^ (k - s)))
          ((Polynomial.X : Polynomial ℝ) ^ (2 ^ (s - (N + 1)))) =
        (Polynomial.X : Polynomial ℝ) ^ (2 ^ (k - (N + 1)))
      rw [map_pow, Polynomial.aeval_X, ← pow_mul, ← pow_add]
      congr 2; omega
    have hR : (counterDiag.map (homOfLE h2)).hom
        ((Polynomial.X ^ (2 ^ (s - N)) : counterDiag.obj s) * (counterDiag.map (homOfLE hm_s)).hom p) =
        (Polynomial.X : Polynomial ℝ) ^ (2 ^ (k - N)) * q := by
      let ps : Polynomial ℝ := (counterDiag.map (homOfLE hm_s)).hom p
      have h1' : Polynomial.aeval ((Polynomial.X : Polynomial ℝ) ^ (2 ^ (k - s)))
          (((Polynomial.X : Polynomial ℝ) ^ (2 ^ (s - N))) * ps) =
          Polynomial.aeval ((Polynomial.X : Polynomial ℝ) ^ (2 ^ (k - s)))
            ((Polynomial.X : Polynomial ℝ) ^ (2 ^ (s - N))) * q :=
        map_mul (Polynomial.aeval ((Polynomial.X : Polynomial ℝ) ^ (2 ^ (k - s))))
          ((Polynomial.X : Polynomial ℝ) ^ (2 ^ (s - N))) ps
      rw [map_pow, Polynomial.aeval_X, ← pow_mul, ← pow_add] at h1'
      have hexp : k - s + (s - N) = k - N := by omega
      rw [hexp] at h1'
      exact h1'
    exact hL.symm.trans (heq.trans hR)
  have hlt : k - (N + 1) < k - N := by omega
  have hpow_lt : 2 ^ (k - (N + 1)) < 2 ^ (k - N) := Nat.pow_lt_pow_right (by decide) hlt
  have hc := congrArg (fun f : Polynomial ℝ => f.coeff (2 ^ (k - (N + 1)))) heq'
  rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr hpow_lt)] at hc
  exact one_ne_zero hc

theorem sol_aux :
    (¬ ∀ (K : Type) [Field K] [PerfectField K] [TopologicalSpace K]
        [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] [LocallyCompactSpace K],
        ¬ DiscreteTopology K →
        ∀ (A : ℕ ⥤ CommAlgCat.{0} K) (c : Cocone A),
          (∀ i : ℕ, Algebra.FiniteType K (A.obj i)) → IsColimit c →
            (IsRegularRing c.pt ↔ ∀ i : ℕ, IsRegularRing (A.obj i))) ∧
    (∀ (K : Type) [Field K] (A : ℕ ⥤ CommAlgCat.{0} K) (c : Cocone A),
      IsColimit c →
      ((∀ i : ℕ, IsReduced (A.obj i)) → IsReduced c.pt) ∧
      ((∀ (i j : ℕ) (f : i ⟶ j), Function.Injective (A.map f)) →
        (IsReduced c.pt ↔ ∀ i : ℕ, IsReduced (A.obj i)))) ∧
    (∀ (K : Type) [Field K] (A : ℕ ⥤ CommAlgCat.{0} K) (c : Cocone A),
      IsColimit c →
      ((∀ i : ℕ, IsDomain (A.obj i)) → IsDomain c.pt) ∧
      ((∀ (i j : ℕ) (f : i ⟶ j), Function.Injective (A.map f)) →
        (IsDomain c.pt ↔ ∀ i : ℕ, IsDomain (A.obj i)))) := by
  refine ⟨part1, ?_, ?_⟩
  · intro K _ A c hc
    have hfwd : (∀ i : ℕ, IsReduced (A.obj i)) → IsReduced c.pt := by
      intro hred
      refine ⟨fun x ⟨n, hn⟩ => ?_⟩
      obtain ⟨i, a, rfl⟩ := colimit_exists_rep A c hc x
      have h0 : (c.ι.app i).hom (a ^ n) = (c.ι.app i).hom 0 := by
        rw [map_pow, hn, map_zero]
      obtain ⟨k, h1, h2, heq⟩ := (colimit_eq_iff A c hc).mp h0
      rw [map_pow, map_zero] at heq
      have hnil : IsNilpotent ((A.map (homOfLE h1)).hom a) := ⟨n, heq⟩
      have hzero : (A.map (homOfLE h1)).hom a = 0 := (hred k).eq_zero _ hnil
      have hw := congrArg (fun m => m.hom a) (c.w (homOfLE h1))
      change (c.ι.app k).hom ((A.map (homOfLE h1)).hom a) = (c.ι.app i).hom a at hw
      rw [← hw, hzero, map_zero]
    refine ⟨hfwd, fun hinj => ⟨fun hred i => ?_, hfwd⟩⟩
    have hι : Function.Injective (c.ι.app i).hom := colimit_ι_injective A c hc hinj i
    refine ⟨fun a ⟨n, hn⟩ => ?_⟩
    have hnil : IsNilpotent ((c.ι.app i).hom a) := ⟨n, by rw [← map_pow, hn, map_zero]⟩
    have h0 : (c.ι.app i).hom a = (c.ι.app i).hom 0 := by rw [map_zero]; exact hred.eq_zero _ hnil
    exact hι h0
  · intro K _ A c hc
    have hfwd : (∀ i : ℕ, IsDomain (A.obj i)) → IsDomain c.pt := by
      intro hdom
      have hnt : Nontrivial c.pt := by
        refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
        have h0 : (c.ι.app 0).hom 0 = (c.ι.app 0).hom 1 := by rw [map_zero, map_one, h01]
        obtain ⟨k, h1, _, heq⟩ := (colimit_eq_iff A c hc).mp h0
        rw [map_zero, map_one] at heq
        have _ : IsDomain (A.obj k) := hdom k
        exact zero_ne_one heq
      have hnz : NoZeroDivisors c.pt := by
        refine ⟨fun {x y} hxy => ?_⟩
        obtain ⟨i₁, a₁, rfl⟩ := colimit_exists_rep A c hc x
        obtain ⟨i₂, a₂, rfl⟩ := colimit_exists_rep A c hc y
        let i := max i₁ i₂
        have ha1 : (c.ι.app i₁).hom a₁ = (c.ι.app i).hom ((A.map (homOfLE (le_max_left i₁ i₂))).hom a₁) := by
          exact (congrArg (fun m => m.hom a₁) (c.w (homOfLE (le_max_left i₁ i₂)))).symm
        have ha2 : (c.ι.app i₂).hom a₂ = (c.ι.app i).hom ((A.map (homOfLE (le_max_right i₁ i₂))).hom a₂) := by
          exact (congrArg (fun m => m.hom a₂) (c.w (homOfLE (le_max_right i₁ i₂)))).symm
        set b₁ := (A.map (homOfLE (le_max_left i₁ i₂))).hom a₁
        set b₂ := (A.map (homOfLE (le_max_right i₁ i₂))).hom a₂
        rw [ha1, ha2] at hxy ⊢
        have h0 : (c.ι.app i).hom (b₁ * b₂) = (c.ι.app i).hom 0 := by
          rw [map_mul, hxy, map_zero]
        obtain ⟨k, h1, _, heq⟩ := (colimit_eq_iff A c hc).mp h0
        rw [map_mul, map_zero] at heq
        have _ : IsDomain (A.obj k) := hdom k
        rcases mul_eq_zero.mp heq with hb1 | hb2
        · left
          have hw := congrArg (fun m => m.hom b₁) (c.w (homOfLE h1))
          change (c.ι.app k).hom ((A.map (homOfLE h1)).hom b₁) = (c.ι.app i).hom b₁ at hw
          rw [← hw, hb1, map_zero]
        · right
          have hw := congrArg (fun m => m.hom b₂) (c.w (homOfLE h1))
          change (c.ι.app k).hom ((A.map (homOfLE h1)).hom b₂) = (c.ι.app i).hom b₂ at hw
          rw [← hw, hb2, map_zero]
      exact NoZeroDivisors.to_isDomain _
    refine ⟨hfwd, fun hinj => ⟨fun hdom i => ?_, hfwd⟩⟩
    have _ : IsDomain c.pt := hdom
    have hι : Function.Injective (c.ι.app i).hom := colimit_ι_injective A c hc hinj i
    let f : A.obj i →+* c.pt := (c.ι.app i).hom.toRingHom
    have _ : Nontrivial (A.obj i) :=
      ⟨⟨0, 1, fun h01 => zero_ne_one (by rw [← map_zero f, ← map_one f, h01])⟩⟩
    have _ : NoZeroDivisors (A.obj i) := ⟨fun {a b} hab => by
      have h0 : f a * f b = 0 := by rw [← map_mul, hab, map_zero]
      rcases mul_eq_zero.mp h0 with ha | hb
      · left; exact hι (ha.trans (map_zero f).symm)
      · right; exact hι (hb.trans (map_zero f).symm)⟩
    exact NoZeroDivisors.to_isDomain _


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_95159_c2.main := OMA.P1.sol_aux
