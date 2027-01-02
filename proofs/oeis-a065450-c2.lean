import OMAStatements.S_oeis_a065450_c2
-- Problem: oeis-a065450-c2
-- Upstream: open-math-agents statements/oeis-a065450-c2.lean (declaration OMA.S_oeis_a065450_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-! Exact characterization of quarter-chessboard knight reachability in n >= 3 moves via finite base n = 3 and 5-case induction, plus fiber counting matching partialSum n. -/
namespace OMA.P1
open OMA.S_oeis_a065450_c2

private lemma reachableIn_bounds :
    ∀ n : ℕ, ∀ q : ℕ × ℕ, ReachableIn n q →
      q.1 ≤ 2 * n ∧ q.2 ≤ 2 * n ∧ q.1 + q.2 ≤ 3 * n ∧ (q.1 + q.2) % 2 = n % 2 := by
  intro n
  induction n with
  | zero =>
    intro q hq
    rw [ReachableIn] at hq
    subst hq
    simp
  | succ n ih =>
    rintro q ⟨p, hp, hkm⟩
    obtain ⟨h1, h2, h3, h4⟩ := ih p hp
    unfold KnightMove at hkm
    omega

private lemma mem_reachableSet_iff :
    ∀ n : ℕ, ∀ q : ℕ × ℕ, q ∈ reachableSet n ↔ ReachableIn n q := by
  intro n
  induction n with
  | zero =>
    intro q
    simp [reachableSet, ReachableIn]
  | succ n ih =>
    intro q
    simp only [reachableSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, ReachableIn, ih]
    constructor
    · rintro ⟨p, hp, ⟨_, _⟩, hkm⟩
      exact ⟨p, hp, hkm⟩
    · rintro ⟨p, hp, hkm⟩
      have hb := reachableIn_bounds (n + 1) q ⟨p, hp, hkm⟩
      exact ⟨p, hp, ⟨by omega, by omega⟩, hkm⟩

private lemma reachableSet_three_complete :
    ∀ x ∈ Finset.range 7, ∀ y ∈ Finset.range 7,
      x + y ≤ 9 → (x + y) % 2 = 1 → (x, y) ∈ reachableSet 3 := by
  decide

private lemma reachableIn_iff_of_ge_three :
    ∀ n : ℕ, 3 ≤ n → ∀ x y : ℕ,
      ReachableIn n (x, y) ↔ x ≤ 2 * n ∧ y ≤ 2 * n ∧ x + y ≤ 3 * n ∧ (x + y) % 2 = n % 2 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro x y
    constructor
    · exact reachableIn_bounds 3 (x, y)
    · rintro ⟨hx, hy, hxy, hpar⟩
      rw [← mem_reachableSet_iff]
      exact reachableSet_three_complete x (Finset.mem_range.mpr (by omega))
        y (Finset.mem_range.mpr (by omega)) hxy hpar
  | succ n hn ih =>
    intro x y
    constructor
    · exact reachableIn_bounds (n + 1) (x, y)
    · rintro ⟨hx, hy, hxy, hpar⟩
      by_cases h1 : 2 ≤ x ∧ 1 ≤ y ∧ y - 1 ≤ 2 * n
      · refine ⟨(x - 2, y - 1), (ih (x - 2) (y - 1)).mpr ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        unfold KnightMove; omega
      · by_cases h2 : 1 ≤ x ∧ 2 ≤ y ∧ x - 1 ≤ 2 * n
        · refine ⟨(x - 1, y - 2), (ih (x - 1) (y - 2)).mpr ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
          unfold KnightMove; omega
        · by_cases h3 : 2 ≤ x ∧ y = 0
          · refine ⟨(x - 2, 1), (ih (x - 2) 1).mpr ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
            unfold KnightMove; omega
          · by_cases h4 : x = 0 ∧ 2 ≤ y
            · refine ⟨(1, y - 2), (ih 1 (y - 2)).mpr ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
              unfold KnightMove; omega
            · refine ⟨(x + 2, y + 1), (ih (x + 2) (y + 1)).mpr ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
              unfold KnightMove; omega

private lemma card_parity_range (m p : ℕ) :
    ((Finset.range (m + 1)).filter (fun y => y % 2 = p % 2)).card =
      if p % 2 = 0 then m / 2 + 1 else (m + 1) / 2 := by
  induction m with
  | zero =>
    by_cases hp : p % 2 = 0
    · simp [hp]
      decide
    · have hp1 : p % 2 = 1 := by omega
      simp [hp, hp1]
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h1 : (m + 1) % 2 = p % 2
    · rw [if_pos h1, Finset.card_insert_of_notMem (by simp), ih]
      split_ifs <;> omega
    · rw [if_neg h1, ih]
      split_ifs <;> omega

private lemma reachable_formula (n : ℕ) (hn : 3 ≤ n) :
    reachable n = 7 * (n / 2) ^ 2 + (if n % 2 = 0 then 4 * (n / 2) + 1 else 11 * (n / 2) + 4) := by
  have hset : reachableSet n =
      ((Finset.range (2 * n + 1)) ×ˢ (Finset.range (2 * n + 1))).filter
        (fun q => q.1 + q.2 ≤ 3 * n ∧ (q.1 + q.2) % 2 = n % 2) := by
    ext ⟨x, y⟩
    rw [mem_reachableSet_iff, reachableIn_iff_of_ge_three n hn]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  unfold reachable
  rw [hset]
  -- Count by summing over x ∈ Finset.range (2 * n + 1)
  have hcard :
      (((Finset.range (2 * n + 1)) ×ˢ (Finset.range (2 * n + 1))).filter
        (fun q => q.1 + q.2 ≤ 3 * n ∧ (q.1 + q.2) % 2 = n % 2)).card =
      ∑ x ∈ Finset.range (2 * n + 1),
        ((Finset.range (min (2 * n) (3 * n - x) + 1)).filter
          (fun y => y % 2 = (n + x) % 2)).card := by
    have hbi :
        (((Finset.range (2 * n + 1)) ×ˢ (Finset.range (2 * n + 1))).filter
          (fun q => q.1 + q.2 ≤ 3 * n ∧ (q.1 + q.2) % 2 = n % 2)) =
        (Finset.range (2 * n + 1)).biUnion (fun x =>
          ((Finset.range (min (2 * n) (3 * n - x) + 1)).filter
            (fun y => y % 2 = (n + x) % 2)).map
            ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy, hpar⟩
        exact ⟨x, hx, y, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨x', hx', y', ⟨hy', hpar'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨hx', by omega⟩, by omega, by omega⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hq1 hq2
      rcases hq1 with ⟨_, _, rfl⟩
      rcases hq2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hcard]
  simp_rw [card_parity_range]
  -- Split range (2 * n + 1) = range (n + 1) ∪ Ico (n + 1) (2 * n + 1)
  have hsplit : ∑ x ∈ Finset.range (2 * n + 1),
        (if (n + x) % 2 = 0 then min (2 * n) (3 * n - x) / 2 + 1
         else (min (2 * n) (3 * n - x) + 1) / 2) =
      (∑ x ∈ Finset.range (n + 1), if (n + x) % 2 = 0 then n + 1 else n) +
      (∑ k ∈ Finset.range n, if (2 * n + 1 + k) % 2 = 0 then (2 * n - 1 - k) / 2 + 1
         else (2 * n - k) / 2) := by
    have hr : Finset.range (2 * n + 1) = Finset.range ((n + 1) + n) := by congr 1; omega
    rw [hr, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hmin : min (2 * n) (3 * n - x) = 2 * n := Nat.min_eq_left (by omega)
      rw [hmin]
      split_ifs <;> omega
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      have hmin : min (2 * n) (3 * n - (n + 1 + k)) = 2 * n - 1 - k := by omega
      rw [hmin]
      have h1 : n + (n + 1 + k) = 2 * n + 1 + k := by omega
      have h2 : 2 * n - 1 - k + 1 = 2 * n - k := by omega
      rw [h1, h2]
  rw [hsplit]
  -- Evaluate the two simple sums by induction on m
  have hsum1 : ∀ m : ℕ,
      (∑ x ∈ Finset.range (m + 1), if (m + x) % 2 = 0 then m + 1 else m) =
        m * (m + 1) + (m / 2 + 1) := by
    intro m
    have haux : ∀ t : ℕ,
        (∑ x ∈ Finset.range (t + 1), if (m + x) % 2 = 0 then (1 : ℕ) else 0) =
          if m % 2 = 0 then t / 2 + 1 else (t + 1) / 2 := by
      intro t
      induction t with
      | zero =>
        rw [Finset.sum_range_one]
        by_cases hm : m % 2 = 0 <;> simp [hm]
      | succ t ih =>
        rw [Finset.sum_range_succ, ih]
        split_ifs <;> omega
    have hsplit1 : (∑ x ∈ Finset.range (m + 1), if (m + x) % 2 = 0 then m + 1 else m) =
        (∑ _x ∈ Finset.range (m + 1), m) +
        (∑ x ∈ Finset.range (m + 1), if (m + x) % 2 = 0 then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> omega
    rw [hsplit1, Finset.sum_const, Finset.card_range, smul_eq_mul, haux m]
    split_ifs <;> (have := mul_comm (m + 1) m; omega)
  have hsum2 : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, if (2 * m + 1 + k) % 2 = 0 then (2 * m - 1 - k) / 2 + 1
         else (2 * m - k) / 2) + (m / 2) * ((m - 1) / 2) = m * m := by
    intro m
    have hgen : ∀ t : ℕ, t ≤ m →
        (∑ k ∈ Finset.range t, if (2 * m + 1 + k) % 2 = 0 then (2 * m - 1 - k) / 2 + 1
           else (2 * m - k) / 2) + (t / 2) * ((t - 1) / 2) = m * t := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [Finset.sum_range_succ]
        have ih' := ih (by omega)
        by_cases ht2 : t % 2 = 0
        · have hodd : (2 * m + 1 + t) % 2 ≠ 0 := by omega
          simp only [hodd, if_false]
          have hd1 : (t + 1) / 2 = t / 2 := by omega
          have hd2 : t / 2 = (t + 1 - 1) / 2 := by omega
          have hd3 : (2 * m - t) / 2 = m - t / 2 := by omega
          rw [hd1, ← hd2, hd3]
          by_cases ht0 : t = 0
          · subst ht0; simp at ih' ⊢
          · have hpred : t / 2 = (t - 1) / 2 + 1 := by omega
            have hmul : t / 2 * (t / 2) = t / 2 * ((t - 1) / 2) + t / 2 := by
              conv_lhs => arg 2; rw [hpred]
              ring
            have hle : t / 2 ≤ m := by omega
            rw [hmul]
            have hmt : m * (t + 1) = m * t + m := by ring
            omega
        · have heven : (2 * m + 1 + t) % 2 = 0 := by omega
          simp only [heven, if_true]
          have hd1 : (t + 1) / 2 = t / 2 + 1 := by omega
          have hd2 : (t + 1 - 1) / 2 = t / 2 := by omega
          have hd3 : (t - 1) / 2 = t / 2 := by omega
          have hd4 : (2 * m - 1 - t) / 2 = m - t / 2 - 1 := by omega
          rw [hd1, hd2, hd4]
          rw [hd3] at ih'
          have hle1 : t / 2 ≤ m := by omega
          have hle2 : 1 ≤ m - t / 2 := by omega
          zify [hle1, hle2] at ih' ⊢
          linarith
    exact hgen m le_rfl
  have h1 := hsum1 n
  have h2 := hsum2 n
  rw [h1]
  by_cases hn2 : n % 2 = 0
  · have hneq : n = 2 * (n / 2) := by omega
    have hpred : (n - 1) / 2 + 1 = n / 2 := by omega
    simp only [hn2, if_true]
    generalize n / 2 = q at hneq hpred h2 ⊢
    have hpred' : (n - 1) / 2 = q - 1 := by omega
    rw [hpred'] at h2
    subst hneq
    have hq1 : 1 ≤ q := by omega
    zify [hq1] at h2 ⊢
    linarith
  · have hneq : n = 2 * (n / 2) + 1 := by omega
    have hpred : (n - 1) / 2 = n / 2 := by omega
    simp only [hn2, if_false]
    rw [hpred] at h2
    generalize n / 2 = q at hneq h2 ⊢
    subst hneq
    zify at h2 ⊢
    linarith

private lemma partialSum_formula (n : ℕ) :
    partialSum n = 7 * (n / 2) ^ 2 + (if n % 2 = 0 then 4 * (n / 2) + 1 else 11 * (n / 2) + 4) := by
  induction n with
  | zero => simp [partialSum, residue]
  | succ n ih =>
    unfold partialSum at ih ⊢
    rw [Finset.sum_range_succ, ih]
    unfold residue
    by_cases hn2 : n % 2 = 0
    · have hsucc : (n + 1) % 2 ≠ 0 := by omega
      have hd : (n + 1) / 2 = n / 2 := by omega
      simp only [hn2, hsucc, hd, if_true, if_false]
      ring
    · have hsucc : (n + 1) % 2 = 0 := by omega
      have hd : (n + 1) / 2 = n / 2 + 1 := by omega
      simp only [hn2, hsucc, hd, if_true, if_false]
      ring

theorem sol_aux :
    (∀ n : ℕ, ∀ q : ℕ × ℕ, q ∈ reachableSet n ↔ ReachableIn n q) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ x y : ℕ,
      ReachableIn n (x, y) ↔ x ≤ 2 * n ∧ y ≤ 2 * n ∧ x + y ≤ 3 * n ∧ (x + y) % 2 = n % 2) ∧
    (∀ n : ℕ, 3 ≤ n → reachable n = partialSum n) :=
  ⟨mem_reachableSet_iff, reachableIn_iff_of_ge_three, fun n hn => by
    rw [reachable_formula n hn, partialSum_formula n]⟩


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_oeis_a065450_c2.main := OMA.P1.sol_aux
