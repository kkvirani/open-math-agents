import OMAStatements.S_oeis_a138904_c2

-- Problem: A138904 (edition with both conjectures): rotational symmetries of binary expansions
-- Upstream: open-math-agents statements/oeis-a138904-c2.lean (declaration OMA.S_oeis_a138904_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
With P(m) the minimal rotation period of the binary digit list of m (length n), a(m) = n / P(m)
and P(m) ∣ n (`aP`, as in the proof of the earlier edition). For e ∣ n, rotating by e fixes the
list exactly when m = rep(n, e) · b with 2^(e-1) ≤ b < 2^e: forward by comparing ofDigits of the
list and of its rotation (`fwd`), backward because the digits of rep · b are those of b repeated
(`bwd`). With e = 1 this is m = 2^n - 1. Under the coprimality hypothesis every proper divisor
d > 1 of n is prime, so P(m) = d iff rotating by d fixes the list but rotating by 1 does not,
i.e. iff b ≠ 2^d - 1. If m has neither form, P(m) = n and a(m) = 1.
-/

namespace P138904
open OMA.S_oeis_a138904_c2 Finset

-- Source: the first conjunct is the statement of the earlier edition oeis-a138904; its proof
-- below follows proofs/oeis-a138904.lean on upstream main.
-- Credit: @caa1982 (pull request 22641), shortened by @coulterj (pull request 154246).
lemma count_of_iff {l : List ℕ} {p : ℕ} (hp : 0 < p) (hpl : p ∣ l.length)
    (h : ∀ r, l.rotate r = l ↔ p ∣ r) :
    ((Finset.range l.length).filter (fun r => l.rotate r = l)).card = l.length / p := by
  simp_rw [h, ← Nat.modEq_zero_iff_dvd, ← Nat.count_eq_card_filter_range]
  simp [Nat.count_modEq_card _ hp, Nat.mod_eq_zero_of_dvd hpl]

noncomputable def P (m : ℕ) : ℕ := Function.minimalPeriod (fun w : List ℕ => w.rotate 1) (Nat.digits 2 m)

lemma iter (l : List ℕ) (r : ℕ) : (fun w : List ℕ => w.rotate 1)^[r] l = l.rotate r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', ih]; exact List.rotate_rotate l r 1

lemma fixed (m r : ℕ) : (Nat.digits 2 m).rotate r = Nat.digits 2 m ↔ P m ∣ r := by
  rw [P, ← Function.isPeriodicPt_iff_minimalPeriod_dvd, ← iter]; rfl

lemma aP (m : ℕ) (hl : 1 ≤ (Nat.digits 2 m).length) :
    0 < P m ∧ P m ∣ (Nat.digits 2 m).length ∧ a m = (Nat.digits 2 m).length / P m := by
  have full : Function.IsPeriodicPt (fun w : List ℕ => w.rotate 1) (Nat.digits 2 m).length
      (Nat.digits 2 m) := (iter _ _).trans (List.rotate_length _)
  have hpos : 0 < P m := full.minimalPeriod_pos (by omega)
  have hpl : P m ∣ (Nat.digits 2 m).length := (fixed _ _).mp (List.rotate_length _)
  exact ⟨hpos, hpl, count_of_iff hpos hpl (fixed m)⟩

theorem part1 : ∀ n : ℕ, 1 ≤ n →
    {s : ℕ | ∃ m : ℕ, (Nat.digits 2 m).length = n ∧ a m = s} = {d : ℕ | d ∣ n} := fun n hn => by
  ext d; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨_, hpl, ha⟩ := aP m (by omega)
    rw [ha, hm]; rw [hm] at hpl; exact Nat.div_dvd_of_dvd hpl
  · rintro ⟨p, hp⟩
    have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hp; omega)
    have hpn : p ∣ n := ⟨d, by rw [hp, Nat.mul_comm]⟩
    have hpn' : p ≤ n := Nat.le_of_dvd (by omega) hpn
    let w : List ℕ := (List.range n).map fun i => if p ∣ i + 1 then 1 else 0
    have hwlen : w.length = n := by simp [w]
    have hwg (k : ℕ) (hk : k < w.length) : w[k] = if p ∣ k + 1 then 1 else 0 := by simp [w]
    have hdig : Nat.digits 2 (Nat.ofDigits 2 w) = w := by
      refine Nat.digits_ofDigits 2 (by norm_num) w (fun x hx => by simp only [w, List.mem_map] at hx; obtain ⟨_, -, rfl⟩ := hx; split_ifs <;> norm_num) ?_
      intro _; rw [List.getLast_eq_getElem, hwg, hwlen]; simp [show n - 1 + 1 = n by omega, hpn]
    have hrot (r : ℕ) : w.rotate r = w ↔ p ∣ r := by
      have wrap (k : ℕ) : p ∣ (k + r) % n + 1 ↔ p ∣ (k + 1) + r := by
        have h : (k + r) % n ≡ k + r [MOD p] := Nat.mod_mod_of_dvd _ hpn
        simpa only [Nat.add_right_comm k r 1] using (h.add_right 1).dvd_iff dvd_rfl
      constructor
      · intro heq
        have e := List.getElem_of_eq heq (by rw [List.length_rotate, hwlen]; omega : p - 1 < (w.rotate r).length)
        rw [List.getElem_rotate, hwg, hwg, hwlen] at e
        simp only [wrap, show p - 1 + 1 = p by omega, dvd_rfl, if_true] at e
        by_contra hr; simp [hr] at e
      · intro hr; refine List.ext_getElem (by simp) fun k _ _ => ?_
        rw [List.getElem_rotate, hwg, hwg, hwlen]
        exact if_congr ((wrap k).trans (Nat.dvd_add_iff_left hr).symm) rfl rfl
    refine ⟨Nat.ofDigits 2 w, by rw [hdig, hwlen], ?_⟩
    unfold a; rw [hdig, count_of_iff hp0 (hwlen.symm ▸ hpn) hrot, hwlen, hp, Nat.mul_div_cancel _ hp0]

/-! The second conjecture. -/

lemma rep_mul (d k : ℕ) (hd : 0 < d) : rep (d * k) d * (2 ^ d - 1) = 2 ^ (d * k) - 1 := by
  unfold rep
  rw [Nat.mul_div_cancel_left _ hd]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_mul, ih]
    have h1 := Nat.one_le_two_pow (n := d * k)
    have h2 := Nat.one_le_two_pow (n := d)
    zify [h1, h2, Nat.one_le_two_pow (n := d * (k + 1))]
    rw [show d * (k + 1) = d * k + d by ring, pow_add]; ring

lemma rep_succ (d k : ℕ) (hd : 0 < d) : rep (d * (k + 1)) d = 1 + 2 ^ d * rep (d * k) d := by
  unfold rep
  rw [Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd, sum_range_succ', mul_sum]
  simp only [mul_zero, pow_zero]
  rw [add_comm]; congr 1
  apply sum_congr rfl; intro i _
  rw [← pow_add]; congr 1; ring

lemma fwd (m d : ℕ) (hd : 0 < d) (hdn : d ∣ (Nat.digits 2 m).length)
    (hl : 1 ≤ (Nat.digits 2 m).length)
    (hrot : (Nat.digits 2 m).rotate d = Nat.digits 2 m) :
    ∃ b, 2 ^ (d - 1) ≤ b ∧ b < 2 ^ d ∧ m = rep (Nat.digits 2 m).length d * b := by
  set l := Nat.digits 2 m with hldef
  set n := l.length with hn
  have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
  set B := Nat.ofDigits 2 (l.take d)
  set D := Nat.ofDigits 2 (l.drop d)
  have htl : (l.take d).length = d := by simp; omega
  have hdl : (l.drop d).length = n - d := by rw [List.length_drop]
  have hm : m = B + 2 ^ d * D := by
    have := Nat.ofDigits_digits 2 m
    rw [← hldef, ← List.take_append_drop d l, Nat.ofDigits_append, htl] at this
    exact this.symm
  have hr : m = D + 2 ^ (n - d) * B := by
    have := Nat.ofDigits_digits 2 m
    rw [← hldef, ← hrot, List.rotate_eq_drop_append_take hdle, Nat.ofDigits_append, hdl] at this
    exact this.symm
  obtain ⟨k, hk⟩ := hdn
  have hrep := rep_mul d k hd
  rw [← hk] at hrep
  have hpd : 2 ^ d * 2 ^ (n - d) = 2 ^ n := by rw [← pow_add]; congr 1; omega
  have h1 := Nat.one_le_two_pow (n := d)
  have h2 : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hmB : m * (2 ^ d - 1) = rep n d * B * (2 ^ d - 1) := by
    rw [mul_assoc, mul_comm B, ← mul_assoc, hrep]
    zify [h1, Nat.one_le_two_pow (n := n)]
    have hm' : (m : ℤ) = B + 2 ^ d * D := by exact_mod_cast hm
    have hr' : (m : ℤ) = D + 2 ^ (n - d) * B := by exact_mod_cast hr
    have hpd' : (2 : ℤ) ^ d * 2 ^ (n - d) = 2 ^ n := by exact_mod_cast hpd
    linear_combination -hm' + 2 ^ d * hr' + (B : ℤ) * hpd'
  have hm2 : m = rep n d * B := Nat.eq_of_mul_eq_mul_right (by omega) hmB
  have hBlt : B < 2 ^ d := by
    have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := l.take d) (by norm_num)
      (fun x hx => Nat.digits_lt_base (by norm_num) (List.mem_of_mem_take hx))
    rwa [htl] at this
  refine ⟨B, ?_, hBlt, hm2⟩
  by_contra hB
  push_neg at hB
  have hm0 : m ≠ 0 := by rintro rfl; rw [hn, hldef] at hl; simp at hl
  have hlow := Nat.base_pow_length_digits_le 2 m (by norm_num) hm0
  rw [← hldef, ← hn] at hlow
  have hd1 : 2 * 2 ^ (d - 1) = 2 ^ d := by rw [← pow_succ']; congr 1; omega
  have hR : 0 < rep n d := by
    rcases Nat.eq_zero_or_pos (rep n d) with h | h
    · rw [h, zero_mul] at hrep
      have := Nat.one_lt_two_pow (n := n) (by omega); omega
    · exact h
  have : 2 * B + 2 ≤ 2 ^ d := by omega
  have h3 : 2 * m + rep n d ≤ rep n d * (2 ^ d - 1) := by
    rw [hm2]
    have : rep n d * (2 * B + 1) ≤ rep n d * (2 ^ d - 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  omega

lemma bwd (d k b : ℕ) (hd : 0 < d) (hb1 : 2 ^ (d - 1) ≤ b) (hb2 : b < 2 ^ d) :
    Nat.digits 2 (rep (d * (k + 1)) d * b) = (List.replicate (k + 1) (Nat.digits 2 b)).flatten := by
  have hbd : (Nat.digits 2 b).length = d := by
    have hb0 : b ≠ 0 := by have := Nat.one_le_two_pow (n := d - 1); omega
    rw [Nat.digits_len 2 b (by norm_num) hb0]
    have : Nat.log 2 b = d - 1 := by
      rw [Nat.log_eq_iff (by simp [hb0])]
      exact ⟨hb1, by rw [show d - 1 + 1 = d by omega]; exact hb2⟩
    omega
  induction k with
  | zero =>
    rw [rep_succ d 0 hd]
    simp [rep]
  | succ k ih =>
    rw [rep_succ d (k + 1) hd, add_mul, one_mul, mul_assoc]
    conv_lhs => rw [show (2 : ℕ) ^ d = 2 ^ (Nat.digits 2 b).length by rw [hbd]]
    rw [← Nat.digits_append_digits (by norm_num), ih, List.replicate_succ (n := k + 1),
      List.flatten_cons]

theorem part2 : ∀ n : ℕ, 1 ≤ n →
      (∀ d e : ℕ, d ∣ n → e ∣ n → d < n → e < n → d ≠ e → Nat.Coprime d e) →
      (∀ m : ℕ, (Nat.digits 2 m).length = n → (a m = n ↔ m = 2 ^ n - 1)) ∧
      (∀ d : ℕ, d ∣ n → 1 < d → d < n → ∀ m : ℕ, (Nat.digits 2 m).length = n →
        (a m = n / d ↔ ∃ b : ℕ, 2 ^ (d - 1) ≤ b ∧ b < 2 ^ d - 1 ∧ m = rep n d * b)) ∧
      (∀ m : ℕ, (Nat.digits 2 m).length = n → m ≠ 2 ^ n - 1 →
        (¬ ∃ d b : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧ 2 ^ (d - 1) ≤ b ∧ b < 2 ^ d - 1 ∧
          m = rep n d * b) → a m = 1) := by
  intro n hn hcop
  have charact : ∀ m, (Nat.digits 2 m).length = n → ∀ e, e ∣ n → 0 < e →
      ((Nat.digits 2 m).rotate e = Nat.digits 2 m ↔
        ∃ b, 2 ^ (e - 1) ≤ b ∧ b < 2 ^ e ∧ m = rep n e * b) := by
    intro m hm e he he0
    constructor
    · intro h
      have := fwd m e he0 (hm ▸ he) (by omega) h
      rwa [hm] at this
    · rintro ⟨b, hb1, hb2, rfl⟩
      obtain ⟨k', hk'⟩ := he
      obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by
        rcases Nat.eq_zero_or_pos k' with h | h
        · rw [h] at hk'; omega
        · omega⟩
      rw [hk', bwd e k b he0 hb1 hb2, List.replicate_succ, List.flatten_cons]
      have hbd : (Nat.digits 2 b).length = e := by
        have hb0 : b ≠ 0 := by have := Nat.one_le_two_pow (n := e - 1); omega
        rw [Nat.digits_len 2 b (by norm_num) hb0]
        have : Nat.log 2 b = e - 1 := by
          rw [Nat.log_eq_iff (by simp [hb0])]
          exact ⟨hb1, by rw [show e - 1 + 1 = e by omega]; exact hb2⟩
        omega
      conv_lhs => rw [← hbd]
      rw [List.rotate_append_length_eq]
      have : (List.replicate k (Nat.digits 2 b)).flatten ++ Nat.digits 2 b =
          (List.replicate (k + 1) (Nat.digits 2 b)).flatten := by
        rw [List.replicate_succ', List.flatten_append]; simp
      rw [this, List.replicate_succ, List.flatten_cons]
  have hrep1 : rep n 1 = 2 ^ n - 1 := by
    have := rep_mul 1 n (by norm_num); simpa using this
  have one : ∀ m, (Nat.digits 2 m).length = n →
      ((Nat.digits 2 m).rotate 1 = Nat.digits 2 m ↔ m = 2 ^ n - 1) := by
    intro m hm
    rw [charact m hm 1 (one_dvd n) (by norm_num), hrep1]
    constructor
    · rintro ⟨b, hb1, hb2, rfl⟩; simp at hb1 hb2; have : b = 1 := by omega
      subst this; simp
    · intro h; exact ⟨1, by simp, by simp, by simp [h]⟩
  have eqd : ∀ e, e ∣ n → 0 < e → ∀ b, (rep n e * b = 2 ^ n - 1 ↔ b = 2 ^ e - 1) := by
    intro e he he0 b
    obtain ⟨k, hk⟩ := he
    have hr := rep_mul e k he0
    rw [← hk] at hr
    have hR : 0 < rep n e := by
      rcases Nat.eq_zero_or_pos (rep n e) with h | h
      · rw [h, zero_mul] at hr
        have := Nat.one_lt_two_pow (n := n) (by omega); omega
      · exact h
    rw [← hr]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hR h, fun h => by rw [h]⟩
  have Pone : ∀ m, (Nat.digits 2 m).length = n → (P m = 1 ↔ m = 2 ^ n - 1) := by
    intro m hm
    rw [← one m hm, fixed, Nat.dvd_one]
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hP0, hPn, ha⟩ := aP m (by omega)
    rw [hm] at hPn ha
    rw [ha, ← Pone m hm]
    constructor
    · intro h; by_contra h1
      have : n / P m < n := Nat.div_lt_self (by omega) (by omega)
      omega
    · intro h; rw [h, Nat.div_one]
  · intro d hdn hd1 hdlt m hm
    have hprime : d.Prime := by
      by_contra hnp
      have hmin := Nat.minFac_prime (show d ≠ 1 by omega)
      have hlt : d.minFac < d := (Nat.not_prime_iff_minFac_lt (by omega)).1 hnp
      have hdvd : d.minFac ∣ n := dvd_trans (Nat.minFac_dvd d) hdn
      have hc := hcop d.minFac d hdvd hdn (by omega) hdlt (by omega)
      have : d.minFac ∣ Nat.gcd d.minFac d := Nat.dvd_gcd dvd_rfl (Nat.minFac_dvd d)
      rw [hc] at this; exact hmin.one_lt.ne' (Nat.dvd_one.1 this)
    obtain ⟨hP0, hPn, ha⟩ := aP m (by omega)
    rw [hm] at hPn ha
    have hPd : a m = n / d ↔ P m = d := by
      rw [ha]
      constructor
      · intro h
        rw [← Nat.div_div_self hPn (by omega), h, Nat.div_div_self hdn (by omega)]
      · intro h; rw [h]
    rw [hPd]
    have hPd' : P m = d ↔ (P m ∣ d ∧ ¬ P m = 1) := by
      constructor
      · intro h; rw [h]; exact ⟨dvd_rfl, by omega⟩
      · rintro ⟨h1, h2⟩
        rcases hprime.eq_one_or_self_of_dvd _ h1 with h | h
        · exact absurd h h2
        · exact h
    rw [hPd', ← fixed, charact m hm d hdn (by omega), Pone m hm]
    constructor
    · rintro ⟨⟨b, hb1, hb2, rfl⟩, hne⟩
      refine ⟨b, hb1, ?_, rfl⟩
      have : b ≠ 2 ^ d - 1 := fun h => hne ((eqd d hdn (by omega) b).2 h)
      omega
    · rintro ⟨b, hb1, hb2, rfl⟩
      refine ⟨⟨b, hb1, by omega, rfl⟩, fun h => ?_⟩
      have := (eqd d hdn (by omega) b).1 h
      omega
  · intro m hm hne hno
    obtain ⟨hP0, hPn, ha⟩ := aP m (by omega)
    rw [hm] at hPn ha
    rw [ha]
    suffices h : P m = n by rw [h, Nat.div_self (by omega)]
    by_contra hPn'
    have hlt : P m < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hPn) hPn'
    have h1 : P m ≠ 1 := fun h => hne ((Pone m hm).1 h)
    obtain ⟨b, hb1, hb2, hmb⟩ := (charact m hm (P m) hPn hP0).1 ((fixed m _).2 dvd_rfl)
    apply hno
    refine ⟨P m, b, hPn, by omega, hlt, hb1, ?_, hmb⟩
    have : b ≠ 2 ^ P m - 1 := fun h => hne (hmb ▸ (eqd (P m) hPn hP0 b).2 h)
    omega

end P138904

open OMA.S_oeis_a138904_c2 P138904 in
theorem OMA.solution : type_of% @OMA.S_oeis_a138904_c2.main := ⟨part1, part2⟩

