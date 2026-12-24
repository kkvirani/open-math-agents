import OMAReductions.R_Erdos711_erdos_711_parts_i_R3_H2_R1
import Mathlib.Combinatorics.Hall.Basic

-- Step Erdos711.erdos_711.parts.i.R3.H2.R1.H1: hypothesis H1 of reduction Erdos711.erdos_711.parts.i.R3.H2.R1
-- Credit: @kkvirani
-- H1 := ∀ n b : ℕ, 0 < b →   ∀ (N : Fin n → Finset ℕ) (J : Fin b → Finset ℕ),     (∀ u v : Fin b, u ≠ v → Disjoint (J u) (J v)) →     (∀ D : Finset (Fin n), ∀ v : Fin b, D.card ≤ b * ((D.biUnion N) ∩ J v).card) →     ∃ f : Fin n → ℕ, Function.Injective f ∧ ∀ i, f i ∈ N i
-- Proof: summing the hypothesis over the b disjoint blocks gives Hall's condition
-- |D| ≤ |D.biUnion N|; Hall's marriage theorem then gives the injective choice.

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1.H1 := by
  intro n b hb N J hdisj hJ
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
  intro D
  have hunion : (∑ v : Fin b, ((D.biUnion N) ∩ J v).card) ≤ (D.biUnion N).card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card
        (Finset.biUnion_subset.2 fun v _ => Finset.inter_subset_left)
    · intro u _ v _ huv
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj u v huv)
  have hsum : b * D.card ≤ b * (D.biUnion N).card := by
    calc b * D.card = ∑ _v : Fin b, D.card := by simp
      _ ≤ ∑ v : Fin b, b * ((D.biUnion N) ∩ J v).card :=
          Finset.sum_le_sum fun v _ => hJ D v
      _ = b * ∑ v : Fin b, ((D.biUnion N) ∩ J v).card := by rw [Finset.mul_sum]
      _ ≤ b * (D.biUnion N).card := Nat.mul_le_mul_left _ hunion
  exact Nat.le_of_mul_le_mul_left hsum hb
