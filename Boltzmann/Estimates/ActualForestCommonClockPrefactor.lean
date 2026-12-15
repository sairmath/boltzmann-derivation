module

public import Boltzmann.Molecule.ActualForestProjectedClockProduct
public import Boltzmann.Estimates.ForestClockPrefactorCancellation

/-!
# The same forest Gaussian prefactor in the original clock estimate

Locked arXiv:2408.07818v3, printed92--93, equation(9.97).
This is the scalar consumer of the actual partition and native projected
clock bound supplied by C1692. It keeps those SAME pieces; it does not
choose another partition or assume a new factorization of volume.

Each block's original surviving descendant or ancestor count product is
at least one because each atom is its own relative. Its Gaussian power
5/6 therefore cancels against the reciprocal clock factor. Disjoint cover
gives exactly the original atom count and, after intersection, exactly
the number of omitted original atoms, including empty carriers and empty
omitted sets. The already proved scalar factorial estimate retains the
real exponent K and the original positive layer width.

The explicit B is fixed before L, K and omitted coordinates. The only
analytic premise is precisely C1692's proved all-omitted clock-product
conclusion on these pieces. Root assembly can supply that conclusion
and the Gaussian estimate on the same pieces without any count or
prefactor alignment premise. No velocity, momentum, source measure,
recollision removal, multilayer estimate or full Proposition9.8 is claimed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestCommonClockPrefactor

open Classical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- Apply the actual native clock-product conclusion to the SAME explicit
Gaussian block prefactor. Cover and disjointness prove both count sums;
the coefficients are derived from literal self-reachability. -/
theorem same_prefactor_projected_volume_le_real_power_loss
    (data : MoleculeData) (tau : PositiveLayerWidth)
    (pieces : Finset (Bool × Finset data.incidence.Atom))
    (cover : pieces.biUnion Prod.snd = Finset.univ)
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset data.incidence.Atom)) Prod.snd)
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
        (data.incidence.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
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
  · intro L K oneLeL exponentNonnegative countBound inverseWidthBound omitted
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
    have blockCount (entry : Bool × Finset M.Atom) (_member : entry ∈ pieces) :
        (entry.2.card : ℝ) ≤ L ^ K := by
      have cardinal : entry.2.card ≤ M.atomCount := by
        simpa only [atomCard] using Finset.card_le_univ entry.2
      have realCardinal : (entry.2.card : ℝ) ≤ (M.atomCount : ℝ) := by exact_mod_cast cardinal
      exact realCardinal.trans countBound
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

end Boltzmann.Molecule.ActualForestCommonClockPrefactor
