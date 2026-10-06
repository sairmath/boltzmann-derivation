module

public import Boltzmann.Molecule.ActualMixedNormalAngularPrefix
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# Literal original input under finite actual mixed normal extraction

The whole equation-(7.8) input, measurable event, original signed clock
domain and associated epsilon factor are retained. The finite mixed C/O
producer supplies every geometric choice and the actual remaining native
source. Measurability and source-chart matching are proved here for the
literal input, not assumed by the caller. The same choices work before
dimension, radius, labels, density and event are specified.

This is the actual mixed normal-prefix application, not extraction of
arbitrarily separated normal terminals or full equation (9.66).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralMixedNormalAngular

open Classical MeasureTheory
open ActualProfileCutTree ActualMixedNormalAngularPrefix
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- The actual original indicator integral equals the finite angular
pairing of the existing native remainder. The first equality retains
all original surface factors; the second telescopes them using the
proved normal-three cut counts, without cancelling an integral. -/
theorem exists_literal_indicator_eq_mixed_native_angular
    (chain : Prefix tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ choices : Choices chain, ∀ (d : ℕ), 0 < d →
      ∀ (lowest : 1 ≤ data.layers.bounds.ellLo)
      (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
      (fA : ApproximateOneParticleDensity d) (epsilon : ℝ), 0 < epsilon →
      ∀ (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
      (event : Set (Definition73RealAssociatedVariables d data.incidence)),
      MeasurableSet event →
      let originalQ := event.indicator (fun input => ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
      let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state)
      (schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
          presentations epsilon originalQ =
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          ENNReal.ofReal (epsilon ^ (d - 1)) ^ length chain) *
          nativeAngularPairing chain choices full d epsilon allEdgeQ) ∧
      (schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
          presentations epsilon originalQ =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (remainderData chain).incidence epsilon) *
          nativeAngularPairing chain choices full d epsilon allEdgeQ) := by
  obtain ⟨choices, angular⟩ :=
    exists_lintegral_original_eq_native_angular chain full schedule presentations
  refine ⟨choices, ?_⟩
  intro d hd lowest labels tau fA epsilon he initialLinks event hevent originalQ allEdgeQ
  let sourceChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) full
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          full lowest labels tau fA initialLinks))).indicator hevent
  have allEdgeMeasurable : Measurable allEdgeQ :=
    originalMeasurable.comp sourceChart.symm.measurable
  have sourcePairing :
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure full
          wf.linePathWellFormed presentations epsilon) =
      ∫⁻ state, allEdgeQ state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge full
      wf.linePathWellFormed presentations epsilon,
      lintegral_map allEdgeMeasurable sourceChart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (sourceChart.symm_apply_apply input).symm
  have accumulated :
      schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
          presentations epsilon originalQ =
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          ENNReal.ofReal (epsilon ^ (d - 1)) ^ length chain) *
          nativeAngularPairing chain choices full d epsilon allEdgeQ := by
    change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ input, originalQ input
          ∂schedule.definition73FullRegularAssociatedMeasure full
            wf.linePathWellFormed presentations epsilon) = _
    rw [sourcePairing, angular d hd epsilon he allEdgeQ allEdgeMeasurable, ← mul_assoc]
  refine ⟨accumulated, ?_⟩
  rw [accumulated, ofReal_original_mul_prefix_surfaceScalar chain d he]

end

end Boltzmann.Molecule.ActualLiteralMixedNormalAngular
