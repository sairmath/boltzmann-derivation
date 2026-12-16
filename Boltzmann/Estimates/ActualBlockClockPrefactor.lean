module

public import Boltzmann.Estimates.ActualForestCommonClockPrefactor

/-!
# The same forest clock prefactor with local block counts

Locked arXiv:2408.07818v3, printed92--94, equations(9.97)--(9.108).
This generalizes the existing common clock-prefactor consumer by using
a scalar size bound for EACH entry of the SAME pieces, rather than a
bound for the total original atom count. The coefficient and B are
literally the existing formulas, fixed before L, K and omitted atoms.

The clockBound premise is exactly the existing actual forest projected
clock-product conclusion, not a newly supplied volume law. Cover and
disjointness retain their original meanings and prove the exact sums
of all block atom counts and all block omitted counts. Literal
self-reachability gives each coefficient at least one, so its Gaussian
5/6 power cancels against the reciprocal clock coefficient.

No partition, source identity or local scalar size bound is fabricated.
In particular, the per-block count premise is not derived here from
Definition3.20(1a), and no full Proposition9.8 conclusion is claimed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBlockClockPrefactor

open Classical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- The unchanged explicit prefactor satisfies the original clock bound
using only a common scalar count bound on the individual retained blocks. -/
theorem same_prefactor_projected_volume_le_real_power_loss_of_block_counts
    (data : MoleculeData) (tau : PositiveLayerWidth)
    (pieces : Finset (Bool × Finset data.incidence.Atom))
    (cover : pieces.biUnion Prod.snd = Finset.univ)
    (disjoint : Set.PairwiseDisjoint
      (↑pieces : Set (Bool × Finset data.incidence.Atom)) Prod.snd)
    (clockBound : ∀ omitted : Finset data.incidence.Atom,
      volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
        ∏ entry ∈ pieces, ENNReal.ofReal
          ((tau.1 : ℝ) ^ (entry.2.card - (entry.2 ∩ omitted).card) /
            (∏ atom ∈ entry.2,
              ((if entry.1 then data.incidence.ancestorsIn entry.2 atom
                else data.incidence.descendantsIn entry.2 atom).card : ℝ)) *
            (entry.2.card.factorial : ℝ) /
            ((entry.2.card - (entry.2 ∩ omitted).card).factorial : ℝ)))
    (scale : ℝ) (scaleOne : 1 ≤ scale) :
    let coefficient := fun entry : Bool × Finset data.incidence.Atom =>
      ∏ atom ∈ entry.2,
        ((if entry.1 then data.incidence.ancestorsIn entry.2 atom
          else data.incidence.descendantsIn entry.2 atom).card : ℝ)
    let B := ∏ entry ∈ pieces, coefficient entry ^ (5 / 6 : ℝ) * scale ^ entry.2.card
    1 ≤ B ∧
      ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
        (∀ entry ∈ pieces, (entry.2.card : ℝ) ≤ L ^ K) →
        (tau.1 : ℝ)⁻¹ ≤ L →
        ∀ omitted : Finset data.incidence.Atom,
          ENNReal.ofReal B *
              volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
            ENNReal.ofReal ((scale * (tau.1 : ℝ)) ^ data.incidence.atomCount *
              L ^ ((K + 1) * (omitted.card : ℝ))) := by
  let M := data.incidence
  let coefficient := fun entry : Bool × Finset M.Atom =>
    ∏ atom ∈ entry.2,
      ((if entry.1 then M.ancestorsIn entry.2 atom
        else M.descendantsIn entry.2 atom).card : ℝ)
  let B := ∏ entry ∈ pieces, coefficient entry ^ (5 / 6 : ℝ) * scale ^ entry.2.card
  have coefficientOne (entry : Bool × Finset M.Atom) : 1 ≤ coefficient entry := by
    apply Finset.one_le_prod₀
    intro atom member
    have selfMember : atom ∈ (if entry.1 then M.ancestorsIn entry.2 atom
        else M.descendantsIn entry.2 atom) := by
      split_ifs
      · exact M.mem_ancestorsIn_self member
      · exact M.mem_descendantsIn_self member
    have positive := Finset.card_pos.mpr ⟨atom, selfMember⟩
    exact_mod_cast Nat.succ_le_of_lt positive
  have atomCard : Fintype.card M.Atom = M.atomCount := by
    simpa only [RawIncidence.atomFinset, Finset.card_univ] using M.card_atomFinset
  have totalAtoms : (∑ entry ∈ pieces, entry.2.card) = M.atomCount := by
    rw [← Finset.card_biUnion disjoint, cover, Finset.card_univ, atomCard]
  have scaleNonnegative : 0 ≤ scale := zero_le_one.trans scaleOne
  have tauPositive : 0 < (tau.1 : ℝ) := by exact_mod_cast tau.2
  change 1 ≤ B ∧ _
  refine ⟨?_, ?_⟩
  · apply Finset.one_le_prod₀
    intro entry _member
    have coefficientPowerOne : 1 ≤ coefficient entry ^ (5 / 6 : ℝ) :=
      Real.one_le_rpow (coefficientOne entry) (by norm_num)
    have scalePowerOne : 1 ≤ scale ^ entry.2.card := one_le_pow₀ scaleOne
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul coefficientPowerOne scalePowerOne zero_le_one
        (zero_le_one.trans coefficientPowerOne)
  · intro L K oneLeL exponentNonnegative blockCount inverseWidthBound omitted
    have omittedDisjoint : Set.PairwiseDisjoint
        (↑pieces : Set (Bool × Finset M.Atom)) (fun entry => entry.2 ∩ omitted) :=
      disjoint.mono (fun _ => Finset.inter_subset_left)
    have omittedCover : pieces.biUnion (fun entry => entry.2 ∩ omitted) = omitted := by
      rw [← Finset.biUnion_inter, cover, Finset.univ_inter]
    have totalOmitted : (∑ entry ∈ pieces, (entry.2 ∩ omitted).card) = omitted.card := by
      rw [← Finset.card_biUnion omittedDisjoint, omittedCover]
    have bounded (entry : Bool × Finset M.Atom) (_member : entry ∈ pieces) :
        (entry.2 ∩ omitted).card ≤ entry.2.card :=
      Finset.card_le_card Finset.inter_subset_left
    have cancellation := ForestClockPrefactorCancellation.scaled_factorial_product_le_real_power_loss
      pieces (fun entry => entry.2.card) (fun entry => (entry.2 ∩ omitted).card) coefficient
      bounded (fun entry _ => coefficientOne entry) scale (tau.1 : ℝ) L K scaleNonnegative
      tauPositive oneLeL exponentNonnegative blockCount inverseWidthBound
    change ENNReal.ofReal B *
      volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤ _
    calc
      _ ≤ ENNReal.ofReal B * (∏ entry ∈ pieces, ENNReal.ofReal
          ((tau.1 : ℝ) ^ (entry.2.card - (entry.2 ∩ omitted).card) / coefficient entry *
            (entry.2.card.factorial : ℝ) /
            ((entry.2.card - (entry.2 ∩ omitted).card).factorial : ℝ))) :=
        mul_le_mul_right (clockBound omitted) (ENNReal.ofReal B)
      _ ≤ _ := by
        simpa only [totalAtoms, ← Nat.cast_sum, totalOmitted] using cancellation

end

end Boltzmann.Molecule.ActualBlockClockPrefactor
