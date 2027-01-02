import OMAStatements.S_mo_421132_c2
-- Problem: mo-421132-c2
-- Upstream: open-math-agents statements/mo-421132-c2.lean (declaration OMA.S_mo_421132_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof sketch. Let `p` be the graph given by Separation: `(x, a)` with `x + (S - 1)y → a` for some `y`.
Key lemma (`no_drift`): no `u` can satisfy `u (succ i) - u i ≥ ε > 0` on a tail, since its tail supremum `s`
would give the upper bound `s - ε`. From it: the value `a` is unique (two choices give a drifting difference
`y₁ - y₂`), and `|a| ≤ M` when `|x i| ≤ M` (else `y` or `-y` drifts). Additivity and scaling are direct, so `p`
is a contraction. Hahn–Banach extends it to a total contraction `g`. Then `g` is normalized (`const 1 ↦ 1`),
positive (apply the norm bound to `x - M/2`), shift invariant (`shift x - x = (S - 1)x` is in `p` with value 0),
and extends ordinary limits (take `y = 0`).
-/

namespace OMA.P421
open OMA.S_mo_421132_c2

section
variable {I R X G : Type} [LinearOrder I] [Field R] [LinearOrder R]
  [IsOrderedRing R] [NeZero (2 : R)] (D : Sequences I R X G)

lemma adjust_val (x y : X) (i : I) :
    D.val (D.adjust x y) i = D.val x i + (D.val y (D.succ i) - D.val y i) := by
  simp only [Sequences.adjust, D.val_add, D.val_shift, D.val_scale]; ring

/-- A sequence with a tail supremum cannot increase by a fixed positive amount at every step. -/
lemma no_drift (u : X) (ε : R) (hε : 0 < ε) (n : I)
    (h : ∀ i, n ≤ i → ε ≤ D.val u (D.succ i) - D.val u i) : False := by
  obtain ⟨s, hs, hl⟩ := D.tailSup u n
  have : s ≤ s - ε := hl (s - ε) (fun i hi => by
    have h1 := hs (D.succ i) (le_trans hi (D.advance i).le)
    have h2 := h i hi
    linarith)
  linarith

lemma const_conv (c : R) : D.Converges (D.const c) c := by
  intro ε hε
  exact ⟨D.first, fun i _ => by rw [D.val_const]; simp [hε.le]⟩

end

theorem sol_aux : ∀ (I R X G : Type) [LinearOrder I] [Field R] [LinearOrder R]
    [IsOrderedRing R] [NeZero (2 : R)] (D : OMA.S_mo_421132_c2.Sequences I R X G),
    D.Separation → D.HahnBanach → ∃ g, D.BanachLimit g := by
  intro I R X G _ _ _ _ _ D hsep hhb
  obtain ⟨p, hp⟩ := hsep
  have hzero_conv : ∀ x a, D.Converges x a → D.mem p x a := by
    intro x a hx
    refine (hp x a).2 ⟨D.const 0, ?_⟩
    intro ε hε
    obtain ⟨n, hn⟩ := hx ε hε
    exact ⟨n, fun i hi => by rw [adjust_val, D.val_const, D.val_const]; simpa using hn i hi⟩
  have hC : D.Contraction p := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hzero_conv _ _ (const_conv D 0)
    · intro x y a b hx hy
      obtain ⟨y1, h1⟩ := (hp x a).1 hx
      obtain ⟨y2, h2⟩ := (hp y b).1 hy
      refine (hp _ _).2 ⟨D.add y1 y2, fun ε hε => ?_⟩
      obtain ⟨n1, hn1⟩ := h1 (ε / 2) (by linarith)
      obtain ⟨n2, hn2⟩ := h2 (ε / 2) (by linarith)
      refine ⟨max n1 n2, fun i hi => ?_⟩
      have e1 := abs_le.1 (hn1 i (le_trans (le_max_left _ _) hi))
      have e2 := abs_le.1 (hn2 i (le_trans (le_max_right _ _) hi))
      rw [adjust_val] at e1 e2
      rw [adjust_val, abs_le]
      simp only [D.val_add]
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    · intro c x a hx
      obtain ⟨y, h⟩ := (hp x a).1 hx
      refine (hp _ _).2 ⟨D.scale c y, fun ε hε => ?_⟩
      have hc : 0 < |c| + 1 := by positivity
      obtain ⟨n, hn⟩ := h (ε / (|c| + 1)) (div_pos hε hc)
      refine ⟨n, fun i hi => ?_⟩
      have e := hn i hi
      rw [adjust_val] at e
      rw [adjust_val]
      simp only [D.val_scale]
      calc |c * D.val x i + (c * D.val y (D.succ i) - c * D.val y i) - c * a|
          = |c| * |D.val x i + (D.val y (D.succ i) - D.val y i) - a| := by
            rw [← abs_mul]; congr 1; ring
        _ ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left e (abs_nonneg c)
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ hc]; nlinarith [abs_nonneg c]
    · intro x a b ha hb
      obtain ⟨y1, h1⟩ := (hp x a).1 ha
      obtain ⟨y2, h2⟩ := (hp x b).1 hb
      have key : ∀ (y1 y2 : X) (a b : R), D.Converges (D.adjust x y1) a →
          D.Converges (D.adjust x y2) b → ¬ b < a := by
        intro y1 y2 a b h1 h2 hab
        obtain ⟨n1, hn1⟩ := h1 ((a - b) / 4) (by linarith)
        obtain ⟨n2, hn2⟩ := h2 ((a - b) / 4) (by linarith)
        apply no_drift D (D.add y1 (D.scale (-1) y2)) ((a - b) / 2) (by linarith) (max n1 n2)
        intro i hi
        have e1 := abs_le.1 (hn1 i (le_trans (le_max_left _ _) hi))
        have e2 := abs_le.1 (hn2 i (le_trans (le_max_right _ _) hi))
        rw [adjust_val] at e1 e2
        simp only [D.val_add, D.val_scale]
        linarith [e1.1, e2.2]
      rcases lt_trichotomy a b with h | h | h
      · exact absurd h (key y2 y1 b a h2 h1)
      · exact h
      · exact absurd h (key y1 y2 a b h1 h2)
    · intro x a hx M hM
      obtain ⟨y, h⟩ := (hp x a).1 hx
      refine abs_le.2 ⟨le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_⟩
      · obtain ⟨n, hn⟩ := h ((-M - a) / 2) (by linarith)
        apply no_drift D (D.scale (-1) y) ((-M - a) / 2) (by linarith) n
        intro i hi
        have e := (abs_le.1 (hn i hi)).2
        have m := (abs_le.1 (hM i)).1
        rw [adjust_val] at e
        simp only [D.val_scale]
        linarith
      · obtain ⟨n, hn⟩ := h ((a - M) / 2) (by linarith)
        apply no_drift D y ((a - M) / 2) (by linarith) n
        intro i hi
        have e := (abs_le.1 (hn i hi)).1
        have m := (abs_le.1 (hM i)).2
        rw [adjust_val] at e
        linarith
  obtain ⟨g, hg, htot, hext⟩ := hhb p hC
  have hone : D.mem g (D.const 1) 1 := hext _ _ (hzero_conv _ _ (const_conv D 1))
  refine ⟨g, hg, htot, hone, ?_, ?_, ?_⟩
  · intro x a hx hpos
    obtain ⟨M, hM⟩ := D.bounded x
    have h4 := hg.add hx (hg.scale (-1) (hg.scale (M / 2) hone))
    have hb := hg.bound h4 (M / 2) (fun i => by
      simp only [D.val_add, D.val_scale, D.val_const]
      have a1 := abs_le.1 (hM i)
      have a2 := hpos i
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2])
    have := (abs_le.1 hb).1
    linarith
  · intro x a hx
    have hd : D.mem p (D.add (D.shift x) (D.scale (-1) x)) 0 := by
      refine (hp _ _).2 ⟨D.scale (-1) x, fun ε hε => ⟨D.first, fun i _ => ?_⟩⟩
      rw [adjust_val]
      simp only [D.val_add, D.val_shift, D.val_scale]
      rw [abs_le]; constructor <;> linarith
    have h5 := hg.add hx (hext _ _ hd)
    have heq : D.add x (D.add (D.shift x) (D.scale (-1) x)) = D.shift x :=
      D.ext _ _ (fun i => by simp only [D.val_add, D.val_shift, D.val_scale]; ring)
    rw [heq, add_zero] at h5
    exact h5
  · intro x a hx
    exact hext _ _ (hzero_conv x a hx)

end OMA.P421

theorem OMA.solution : type_of% @OMA.S_mo_421132_c2.main := OMA.P421.sol_aux
