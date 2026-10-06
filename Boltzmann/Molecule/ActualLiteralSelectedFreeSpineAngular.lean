module

public import Boltzmann.Molecule.ActualSelectedFreeSpineAngular
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# Literal original input under interleaved selected normal extraction

The selected mask follows the existing actual O free spine. Unselected
normal-three, same-side-two and mixed-two native operators remain at
their original positions with their current copied parameters. The
whole equation-(7.8) input, event and real-time zero extension are used.
The original epsilon prefactor multiplies precisely one surface factor
per selected node. It is not replaced by a leaf-only factor: unselected
operators still retain their own normalization factors.

This is the literal-input consumer of the proved integrated source law,
not a pointwise identification of individual angular fibers. Arbitrary
C/fixed-subtree coverage and final-state trace-flux readback are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralSelectedFreeSpineAngular

open Classical MeasureTheory
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

/-- The actual indicator integral consumes selected-node extraction on
the existing native spine, including genuine kept operators between
selected nodes. Geometry is chosen before every analytic input, and
the complete source-chart correspondence is proved inside the consumer. -/
theorem exists_literal_indicator_eq_selected_native_angular_with_incoming
    (mask : Mask spine) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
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
      schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
          presentations epsilon originalQ =
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask) *
          angularPairing mask choices full d epsilon allEdgeQ := by
  obtain ⟨choices, orientations, incoming, angular⟩ :=
    exists_lintegral_original_eq_selected_angular_with_incoming mask full schedule presentations
  refine ⟨choices, orientations, incoming, ?_⟩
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
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure full
          wf.linePathWellFormed presentations epsilon) = _
  rw [sourcePairing, angular d hd epsilon he allEdgeQ allEdgeMeasurable, ← mul_assoc]

/-- The original literal endpoint is preserved as the exact projection of
the strengthened SAME-edge/incoming-order actual input consumer. -/
theorem exists_literal_indicator_eq_selected_native_angular
    (mask : Mask spine) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ choices : Choices mask, ∀ (d : ℕ), 0 < d →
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
      schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
          presentations epsilon originalQ =
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask) *
          angularPairing mask choices full d epsilon allEdgeQ := by
  obtain ⟨choices, _, _, law⟩ :=
    exists_literal_indicator_eq_selected_native_angular_with_incoming mask full schedule presentations
  exact ⟨choices, law⟩

end

end Boltzmann.Molecule.ActualLiteralSelectedFreeSpineAngular
