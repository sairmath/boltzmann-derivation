module

public import Boltzmann.Molecule.ActualNoDownEndpointAnchor
public import Boltzmann.Molecule.Definition814SingletonRegularEndpoint

/-!
# Actual no-down cut parameters in the genuine regular endpoint law

The existing independently constructed regular endpoint/pinned-chain kernel
is used with the actual affected original bond and its proved original TOP
slot. Its full output retains time, both phases and every original bond.
The SAME joint test also sees the complete phase/time reader update, the
unchanged supplied original fixed tuple, and the actual general-cut fixed
parameters derived from the updated free-output chart.

Each new fixed copy in this no-down class is proved to read the outgoing
TOP slot. Inherited fixed parameters remain the supplied tuple verbatim.
That parameter statement does NOT say the all-edge update preserves the
original fixed-end fiber: the reader update and supplied tuple are kept
separate throughout. No new measure, prescribed graph law, normalization,
branch-alignment, L1 or unrestricted Delta hypothesis is introduced.

The radial identity keeps the original radial-time measure and one incoming
flux, for arbitrary dimension, epsilon and source. This is a local source
consumer for the endpoint-completed general-cut parameters, not complete
P8.14 composition or an identification of C TOP with raw BOTTOM phases.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNoDownRegularCutParameters

open Classical MeasureTheory
open RawIncidence.OvSegment
open RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutAnchors
open RawIncidence.OvSegment.GeneralCutFixedData
open RawIncidence.OvSegment.EndpointRegularPinnedChain
open RawIncidence.OvSegment.SingletonRegularEndpoint
open MoleculeData.GeneralCutData
open MoleculeData.GeneralCutAnchorFree
open MoleculeData.GeneralCutOutputVolume
open ActualNoDownEndpointAnchor
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
variable (selection : Finset data.incidence.Atom)
variable (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)
variable (presentation : data.incidence.Definition73AtomBranchPresentation
  (lowestAtom data wf selection edgeClass)) (d : ℕ)
variable (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
variable (source : Definition73AllEdgeRealAssociatedVariables d data.incidence)

/-- These are the existing actual cut parameters, evaluated on the free
chart of the complete endpoint reader update. No fixed tuple is inferred
from, or overwritten by, that all-edge update. -/
def updatedFixedParameters (output : ℝ × (PhasePoint d × PhasePoint d)) :
    Definition73FixedPhaseConfiguration d
      (MoleculeData.incidence (generalCutData data wf selection)) :=
  generalCutFixedPhaseFromFree data wf selection d originalFixed
    ((generalCutOutputPhaseMeasurableEquiv data wf selection d
      (definition73RestrictStarPhase d data.incidence
        (singletonEndpointUpdate (lowestAtom data wf selection edgeClass)
          presentation d source output).1)).1)

/-- Measurability is derived from the actual update and chart, not supplied
as an extra condition on an abstract parameter reader. -/
theorem measurable_updatedFixedParameters :
    Measurable (updatedFixedParameters data wf selection edgeClass presentation d
      originalFixed source) :=
  (measurable_generalCutFixedPhaseFromFree data wf selection d originalFixed).comp
    (((generalCutOutputPhaseMeasurableEquiv data wf selection d).measurable.comp
      ((measurable_definition73RestrictStarPhase d data.incidence).comp
        (measurable_singletonEndpointUpdate
          (lowestAtom data wf selection edgeClass) presentation d source).fst)).fst)

/-- Every inherited original fixed parameter remains exactly supplied. -/
theorem updatedFixedParameters_original
    (output : ℝ × (PhasePoint d × PhasePoint d))
    (edge : Definition73FixedEdge data.incidence) :
    updatedFixedParameters data wf selection edgeClass presentation d originalFixed source output
      ((generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection).symm
        (Sum.inl edge)) = originalFixed edge := by
  exact generalCutFixedPhaseFromFree_original data wf selection d originalFixed _ edge

private theorem freeAnchor_endpointUpdate
    (noDown : ¬ (affectedHighestSelected wf.linePathWellFormed wf.parentAcyclic
      selection edgeClass).val <
        (bondEdgesHighToLow (canonicalOriginalSegment
          wf.linePathWellFormed edgeClass.val)).length)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    (generalCutOutputPhaseMeasurableEquiv data wf selection d
      (definition73RestrictStarPhase d data.incidence
        (singletonEndpointUpdate (lowestAtom data wf selection edgeClass)
          presentation d source output).1)).1
      (generalCutAnchorFreeStar data wf selection edgeClass) =
        definition73PhasePairAtSlot output.2
          (anchorSlot data wf selection edgeClass presentation) := by
  exact freeAnchor_update_phase data wf selection edgeClass noDown presentation d
    source.1 output.2

/-- Every new fixed copy in the actual no-down class reads the same genuine
outgoing TOP branch. Original fixed parameters stay independently supplied. -/
theorem updatedFixedParameters_new
    (noDown : ¬ (affectedHighestSelected wf.linePathWellFormed wf.parentAcyclic
      selection edgeClass).val <
        (bondEdgesHighToLow (canonicalOriginalSegment
          wf.linePathWellFormed edgeClass.val)).length)
    (output : ℝ × (PhasePoint d × PhasePoint d))
    (copy : AffectedFixedCopy wf.linePathWellFormed wf.parentAcyclic selection edgeClass) :
    updatedFixedParameters data wf selection edgeClass presentation d originalFixed source output
      ((generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection).symm
        (Sum.inr ⟨edgeClass, copy⟩)) =
      definition73PhasePairAtSlot output.2
        (anchorSlot data wf selection edgeClass presentation) := by
  unfold updatedFixedParameters
  rw [generalCutFixedPhaseFromFree_new]
  exact freeAnchor_endpointUpdate data wf selection edgeClass presentation d source noDown output

/-- The genuine joint test reader retains the original fixed tuple, time,
both outputs, full updated source, all actual cut parameters and all original
bonds. This is a reader on the existing kernel, not a definition of its law. -/
def jointReader
    (pair : (ℝ × (PhasePoint d × PhasePoint d)) ×
      (OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) →
        PhasePoint d)) :
    Definition73FixedPhaseConfiguration d data.incidence ×
      ((ℝ × (PhasePoint d × PhasePoint d)) ×
        (Definition73AllEdgeRealAssociatedVariables d data.incidence ×
          (Definition73FixedPhaseConfiguration d
            (MoleculeData.incidence (generalCutData data wf selection)) ×
              (OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) →
                PhasePoint d)))) :=
  (originalFixed, (pair.1,
    (singletonEndpointUpdate (lowestAtom data wf selection edgeClass) presentation d source pair.1,
      (updatedFixedParameters data wf selection edgeClass presentation d originalFixed source pair.1,
        pair.2))))

/-- Joint measurability follows internally for this actual complete reader. -/
theorem measurable_jointReader :
    Measurable (jointReader data wf selection edgeClass presentation d originalFixed source) :=
  measurable_const.prodMk (measurable_fst.prodMk
    (((measurable_singletonEndpointUpdate
      (lowestAtom data wf selection edgeClass) presentation d source).comp measurable_fst).prodMk
      (((measurable_updatedFixedParameters data wf selection edgeClass presentation d
        originalFixed source).comp measurable_fst).prodMk measurable_snd)))

/-- SAME-Q genuine regular-contact source identity with the actual new fixed
parameters and actual free-anchor root. The two-sided original pinned fiber
has its actual affected-bond pivot. The count/length equality is derived;
the original radial-time measure and one incoming flux are retained exactly. -/
theorem lintegral_jointReader_regularEndpoint_radial
    (noDown : ¬ (affectedHighestSelected wf.linePathWellFormed wf.parentAcyclic
      selection edgeClass).val <
        (bondEdgesHighToLow (canonicalOriginalSegment
          wf.linePathWellFormed edgeClass.val)).length)
    (epsilon : ℝ)
    (Q : Definition73FixedPhaseConfiguration d data.incidence ×
      ((ℝ × (PhasePoint d × PhasePoint d)) ×
        (Definition73AllEdgeRealAssociatedVariables d data.incidence ×
          (Definition73FixedPhaseConfiguration d
            (MoleculeData.incidence (generalCutData data wf selection)) ×
              (OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) →
                PhasePoint d)))) → ℝ≥0∞)
    (hQ : Measurable Q) :
    let n := (bondEdgesHighToLow (canonicalOriginalSegment
      wf.linePathWellFormed edgeClass.val)).length - 1
    let lengthEq : (bondEdgesHighToLow (canonicalOriginalSegment
      wf.linePathWellFormed edgeClass.val)).length = n + 1 := by
      have positive := affectedOriginalBondCount_positive
        wf.linePathWellFormed wf.parentAcyclic selection edgeClass
      dsimp only [n]
      omega
    let incoming := presentation.incomingPhasePair source.1
    (∫⁻ pair, Q (jointReader data wf selection edgeClass presentation d originalFixed source pair)
      ∂regularEndpointPinnedChainKernel
        (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) d n lengthEq
        (affectedAnchorBond wf.linePathWellFormed wf.parentAcyclic selection edgeClass)
        (anchorSlot data wf selection edgeClass presentation)
        (data.incidence.atomKind (lowestAtom data wf selection edgeClass)) (epsilon, incoming)) =
      ∫⁻ time, definition73IncomingFlux epsilon (time, incoming) *
        Q (jointReader data wf selection edgeClass presentation d originalFixed source
          ((time, definition73SerialOutput
            (data.incidence.atomKind (lowestAtom data wf selection edgeClass)) epsilon
            (time, incoming)),
            fun _ => (generalCutOutputPhaseMeasurableEquiv data wf selection d
              (definition73RestrictStarPhase d data.incidence
                (singletonEndpointUpdate (lowestAtom data wf selection edgeClass) presentation d
                  source (time, definition73SerialOutput
                    (data.incidence.atomKind (lowestAtom data wf selection edgeClass)) epsilon
                    (time, incoming))).1)).1
                (generalCutAnchorFreeStar data wf selection edgeClass)))
        ∂definition73RadialTimeMeasure
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) epsilon := by
  dsimp only
  simp_rw [freeAnchor_endpointUpdate data wf selection edgeClass presentation d source noDown]
  exact lintegral_regularEndpointPinnedChainKernel_radial
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) d _ _
    (affectedAnchorBond wf.linePathWellFormed wf.parentAcyclic selection edgeClass)
    (anchorSlot data wf selection edgeClass presentation)
    (data.incidence.atomKind (lowestAtom data wf selection edgeClass)) epsilon
    (presentation.incomingPhasePair source.1)
    (fun pair => Q (jointReader data wf selection edgeClass presentation d originalFixed source pair))
    (hQ.comp (measurable_jointReader data wf selection edgeClass presentation d originalFixed source))

end
end Boltzmann.Molecule.ActualNoDownRegularCutParameters
