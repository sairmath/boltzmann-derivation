module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalRegularConcreteNormMajorant

/-!
# Measurable-coordinate reduction for the regular signed tail

The selected normalized chart and fixed-root assembly used by the concrete
regular equation-(5.38) tail summand are measurable finite-coordinate maps.
Hence measurability of the literal full-configuration signed Penrose output
implies almost-everywhere strong measurability of its selected non-root
slice.

This module does not assert that the full Penrose output is measurable.  The
current factorized realization has no measurability fields for the modified
flow or either finite factor family.  Full-volume almost-everywhere
measurability would also be insufficient here: fixing the root variables
gives a lower-dimensional slice, so an ambient null set need not pull back to
a null set on that slice.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem measurable_configurationEquivOfFinEquiv_symm
    (d : ℕ) {sourceCount targetCount : ℕ}
    (coordinate : Fin sourceCount ≃ Fin targetCount) :
    Measurable (configurationEquivOfFinEquiv d coordinate).symm := by
  change Measurable (configurationEquivOfFinEquiv d coordinate.symm)
  apply measurable_pi_lambda
  intro index
  exact measurable_pi_apply (coordinate.symm index)

private theorem measurable_assembleMoleculeConfiguration_fixedRoot
    {d : ℕ} {moleculeData : MoleculeData}
    (labels : NormalizedLineLabeling moleculeData.incidence)
    (root : MoleculeRootConfiguration d moleculeData) :
    Measurable (fun nonroot : MoleculeNonrootConfiguration d moleculeData ↦
      assembleMoleculeConfiguration labels (root, nonroot)) := by
  classical
  apply measurable_pi_lambda
  intro label
  let line := labels.symm label
  by_cases hroot : moleculeData.layers.IsRootLine line
  · simp [assembleMoleculeConfiguration, line, hroot]
  · let nonrootLine : NonrootLine moleculeData.layers := ⟨line, hroot⟩
    have heq :
        (fun nonroot : MoleculeNonrootConfiguration d moleculeData ↦
          assembleMoleculeConfiguration labels (root, nonroot) label) =
        (fun nonroot : MoleculeNonrootConfiguration d moleculeData ↦
          nonroot nonrootLine) := by
      funext nonroot
      simp [assembleMoleculeConfiguration, line, hroot, nonrootLine]
    rw [heq]
    exact measurable_pi_apply nonrootLine

/-- Literal full-configuration measurability of the concrete signed Penrose
output suffices for almost-everywhere strong measurability of the selected
regular equation-(5.38) tail summand.  The dependency order remains class,
permutation, tail size, non-root configuration. -/
theorem
    definition539RegularPostL1OrbitTailSummand_aestronglyMeasurable_of_full_measurable
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (z : PaperConfiguration d s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ)
    (full_measurable :
      let index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s :=
        ⟨definition511Class, permutation⟩
      let representative := definition539RegularOrbitExactRepresentative index
      let normalized :=
        definition539RegularOrbitExactRepresentative_normalized index
      let molecule := definition57ExactFToOneLayerMolecule
        (parameters.definition57ParametersAt i) (i.1 + 1) s representative
      let labels := remark513PhysicalNormalizedLineLabeling
        representative.1 normalized
      let chart :=
        (MoleculeDataIso.refl molecule.molecule.data).normalizedLineConfigurationEquiv
          d labels
          (MoleculeDataIso.canonicalNormalizedLineLabeling molecule.molecule.data)
      Measurable (fun canonicalOutput : Boltzmann.Configuration d
          molecule.molecule.data.incidence.lineCount ↦
        realization.toPresentation.artificialPenroseOperator molecule
          (definition57PullbackFunction chart
            (fun configuration ↦
              definition48TruncatedSignedCorrelationSummand data
                (definition48PreviousLayerOfFin i)
                molecule.molecule.data.incidence.lineCount configuration k))
          canonicalOutput)) :
    AEStronglyMeasurable
      (fun nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class ↦
        definition539RegularPostL1OrbitTailSummand data i
          realization.toPresentation.artificialPenroseOperator
            definition511Class z permutation k nonroot)
      volume := by
  let index : Definition511FRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨definition511Class, permutation⟩
  let representative := definition539RegularOrbitExactRepresentative index
  let normalized :=
    definition539RegularOrbitExactRepresentative_normalized index
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  let labels := remark513PhysicalNormalizedLineLabeling
    representative.1 normalized
  let root := remark513PaperConfigurationToMoleculeRoot representative.1 s
    (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
      (parameters.definition57ParametersAt i) (i.1 + 1) s representative) z
  let chart :=
    (MoleculeDataIso.refl molecule.molecule.data).normalizedLineConfigurationEquiv
      d labels
      (MoleculeDataIso.canonicalNormalizedLineLabeling molecule.molecule.data)
  have hchart : Measurable chart.symm := by
    exact measurable_configurationEquivOfFinEquiv_symm d
      ((MoleculeDataIso.refl molecule.molecule.data).normalizedLineFinEquiv
        labels
        (MoleculeDataIso.canonicalNormalizedLineLabeling molecule.molecule.data))
  have hassemble : Measurable
      (fun nonroot : MoleculeNonrootConfiguration d representative.1.data ↦
        assembleMoleculeConfiguration labels (root, nonroot)) :=
    measurable_assembleMoleculeConfiguration_fixedRoot labels root
  have hfull : Measurable (fun canonicalOutput : Boltzmann.Configuration d
      molecule.molecule.data.incidence.lineCount ↦
    realization.toPresentation.artificialPenroseOperator molecule
      (definition57PullbackFunction chart
        (fun configuration ↦
          definition48TruncatedSignedCorrelationSummand data
            (definition48PreviousLayerOfFin i)
            molecule.molecule.data.incidence.lineCount configuration k))
      canonicalOutput) := by
    simpa [index, representative, normalized, molecule, labels, chart] using
      full_measurable
  have houtput : Measurable
      (fun nonroot : MoleculeNonrootConfiguration d representative.1.data ↦
        chart.symm (assembleMoleculeConfiguration labels (root, nonroot))) :=
    hchart.comp hassemble
  have hcomposed := hfull.comp houtput
  change AEStronglyMeasurable
    (fun nonroot : MoleculeNonrootConfiguration d representative.1.data ↦
      definition57ConjugateLinearOperator chart
        (realization.toPresentation.artificialPenroseOperator molecule)
        (fun configuration ↦
          definition48TruncatedSignedCorrelationSummand data
            (definition48PreviousLayerOfFin i)
            molecule.molecule.data.incidence.lineCount configuration k)
        (assembleMoleculeConfiguration labels (root, nonroot))) volume
  exact hcomposed.aestronglyMeasurable

end

end Boltzmann.HardSphere
