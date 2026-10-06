module

public import Boltzmann.Molecule.Section10.PhysicalNoTwoMeasure
public import Boltzmann.Molecule.Definition73Equation78PlusInput
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral
public import Boltzmann.Molecule.InitialGainWeight

/-!
# NoTwo eligibility for the original complete PLUS contribution

The actual regular collision measure vanishes on the physical whole time
domain when the original molecule violates NoTwo. The approved PLUS input
is pointwise zero outside that same domain. Consequently its complete NN
functional, with the original epsilon prefactor and one original initial
gain scalar, is zero. Regular and error classes use this same collision
measure, so no new class qualification or fixed-fiber null premise occurs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92OriginalPlusNoTwo

open Classical MeasureTheory Boltzmann.Molecule
open scoped ENNReal

noncomputable section

/-- A NoTwo violation has zero contribution for the exact original PLUS
whole Q, with all bottom factors and the original gain paid once. -/
theorem original_plus_gain_lintegral_eq_zero_of_not_noTwo
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (dimension : 2 ≤ d) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) (epsilon : ℝ) (positive : 0 < epsilon)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (gain : InitialGainSet data)
    (failure : ¬ data.incidence.NoTwoOvSegments) :
    schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
      presentations epsilon
      (fun input => ENNReal.ofReal (gain.factor d epsilon) *
        ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput full lowest labels tau fA initialLinks)
          input)) = 0 := by
  let domain := definition73RealAssociatedTimeDomain data.layers tau
  let lifted : Set (Definition73RealAssociatedVariables d data.incidence) :=
    Prod.snd ⁻¹' domain
  let Q := fun input : Definition73RealAssociatedVariables d data.incidence =>
    ENNReal.ofReal (gain.factor d epsilon) *
      ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput full lowest labels tau fA initialLinks)
        input)
  have measurableDomain : MeasurableSet domain :=
    measurableSet_definition73RealAssociatedTimeDomain data.layers tau
  have measurableLifted : MeasurableSet lifted := measurableDomain.preimage measurable_snd
  have supported : lifted.indicator Q = Q := by
    funext input
    by_cases inside : input ∈ lifted
    · exact Set.indicator_of_mem inside Q
    · rw [Set.indicator_of_notMem inside Q]
      have outside : input.2 ∉ definition73RealAssociatedTimeDomain data.layers tau := inside
      dsimp only [Q]
      rw [definition73RealTimeZeroExtension_equation78Plus_eq_bottomWeight,
        ite_eq_right outside, ENNReal.ofReal_zero, mul_zero]
  have zero := wf.setLIntegral_definition73FullRegularAssociatedMeasure_eq_zero_of_not_noTwoOvSegments
    dimension lowest labels presentations tau positive domain (fun _ member => member)
    schedule measurableDomain full failure Q
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
    (∫⁻ input, Q input
      ∂schedule.definition73FullRegularAssociatedMeasure full wf.linePathWellFormed
        presentations epsilon) = 0
  rw [← supported, lintegral_indicator measurableLifted, zero, mul_zero]

end

end Boltzmann.Estimates.Section92OriginalPlusNoTwo
