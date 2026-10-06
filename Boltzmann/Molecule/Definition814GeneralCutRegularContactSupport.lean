module

public import Boltzmann.Molecule.Definition812GeneralCutPhaseReader
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases
public import Boltzmann.Molecule.Definition73ScheduledContactSupport
public import Boltzmann.Molecule.Definition73ScheduledJointSupport
public import Boltzmann.Molecule.Definition73FullRegularAssociatedMeasure

/-!
# Actual regular-contact support supplies original affected-bond diagonals

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 8.14,
printed pages 64 and 72--74. The actual composed regular-contact kernel is
already supported on all original atoms' literal contact equations. The
proved original O-serial phase identity therefore makes every original
maximal ov-segment constant, hence supplies the precise affected-bond
diagonal needed by the actual general-cut phase reader.

This deduction is made FIRST pointwise on actual regular-contact states,
then under each genuine raw bottom-boundary kernel, and finally under its
original-volume assembly. No vector-only or ambient-volume null set is
transferred to a new singular measure. The existing full-real chart also
gives the same conclusion under the independently defined simultaneous
residual-Dirac measure, with its established normalization unchanged.

These are support and original-port phase results for the existing
strict-incoming REGULAR measures. They do not identify the unrestricted
paper Delta, assert arbitrary fixed-end disintegration, equate the whole
cut measure with the source measure, or prove Proposition 8.14. The
singleton-lowest-C printed bottom-edge prescription is not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutRegularContactSupport

open Classical MeasureTheory ProbabilityTheory
open AffectedSegmentPorts GeneralCutLinePath GeneralCutPhaseReader
open scoped ProbabilityTheory

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (selection : Finset M.Atom) (d : ℕ)

/-- The required original bond diagonal follows from the actual all-atom
regular-contact equations, using original segment membership. Neither an
acyclicity certificate nor maximality nor a chosen anchor is needed here. -/
theorem originalAffectedBondDiagonal_of_regularContact
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    OriginalAffectedBondDiagonal hpath selection d state.1 := by
  intro edgeClass first second
  let segment := canonicalOriginalSegment hpath edgeClass.val
  have firstMember : first.val.val ∈ segment.edges :=
    (mem_bondsInSegment segment first.val).mp first.property
  have secondMember : second.val.val ∈ segment.edges :=
    (mem_bondsInSegment segment second.val).mp second.property
  have same : M.SameMaximalOvSegment first.val.val second.val.val :=
    M.sameMaximalOvSegment_trans
      (M.sameMaximalOvSegment_symm
        (segment.sameMaximalOvSegment_firstEdge_of_mem firstMember))
      (segment.sameMaximalOvSegment_firstEdge_of_mem secondMember)
  exact hpath.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    presentations epsilon state regular same

/-- Measurability is on the SAME original all-edge and signed-time carrier;
the affected classes and their bond subtypes are the actual finite ones. -/
theorem measurableSet_regularOriginalAffectedBondDiagonal :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      OriginalAffectedBondDiagonal hpath selection d state.1} := by
  unfold OriginalAffectedBondDiagonal
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun edgeClass => MeasurableSet.iInter fun first =>
    MeasurableSet.iInter fun second => measurableSet_eq_fun
      ((measurable_pi_apply first.val.val).comp measurable_fst)
      ((measurable_pi_apply second.val.val).comp measurable_fst)

/-- Every actual regular bottom-boundary fiber supplies the diagonal,
including zero fibers. All literal bottom phases remain fixed as supplied. -/
theorem ae_rawBottomBoundaryKernel_originalAffectedBondDiagonal
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    ∀ᵐ state ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom,
      OriginalAffectedBondDiagonal hpath selection d state.1 := by
  filter_upwards [schedule.ae_definition73RawBottomBoundaryKernel_contact
    hpath presentations epsilon bottom] with state regular
  exact originalAffectedBondDiagonal_of_regularContact
    hpath selection d presentations epsilon state regular

/-- Integrating the actual boundary kernels against original bottom
volume preserves their derived diagonal support; no contact measure is
obtained by restricting the vector-only chain measure. -/
theorem ae_scheduledRegularJointMeasure_originalAffectedBondDiagonal
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon,
      OriginalAffectedBondDiagonal hpath selection d state.1 := by
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    hpath presentations epsilon] with state regular
  exact originalAffectedBondDiagonal_of_regularContact
    hpath selection d presentations epsilon state regular

/-- The independently constructed full-real regular associated measure
has the same exact diagonal support through its established source chart.
Fullness is used only to access that already defined original carrier. -/
theorem ae_fullRegularAssociatedMeasure_originalAffectedBondDiagonal
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ input ∂schedule.definition73FullRegularAssociatedMeasure
        hfull hpath presentations epsilon,
      OriginalAffectedBondDiagonal hpath selection d
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull) input).1 := by
  have mapped : ∀ᵐ state ∂(schedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull hpath presentations epsilon).map
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull),
      OriginalAffectedBondDiagonal hpath selection d state.1 := by
    rw [schedule.definition73FullRegularAssociatedMeasure_map_allEdge
      hfull hpath presentations epsilon]
    exact ae_scheduledRegularJointMeasure_originalAffectedBondDiagonal
      hpath selection d schedule presentations epsilon
  exact (ae_map_iff
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable.aemeasurable
    (measurableSet_regularOriginalAffectedBondDiagonal hpath selection d)).mp mapped

/-- The actual whole cut reads each original port's phase on every genuine
regular-contact state. This is a pointwise implication, independent of AE
support statements for any unrelated measure. -/
theorem generalCutPhaseReader_port_function_of_regularContact
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    (fun port : M.Port => generalCutPhaseReader hpath hacyclic selection d state.1
      ((generalCutIncidence hpath hacyclic selection).portEdge port)) =
        fun port : M.Port => state.1 (M.portEdge port) :=
  generalCutPhaseReader_port_function hpath hacyclic selection d state.1
    (originalAffectedBondDiagonal_of_regularContact
      hpath selection d presentations epsilon state regular)

/-- One common actual raw-kernel null set suffices for ALL original ports;
the actual radial/contact constraints are already in this same measure. -/
theorem ae_rawBottomBoundaryKernel_generalCutPortPhase
    (hacyclic : M.ParentAcyclic) (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    ∀ᵐ state ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom,
      (fun port : M.Port => generalCutPhaseReader hpath hacyclic selection d state.1
        ((generalCutIncidence hpath hacyclic selection).portEdge port)) =
          fun port : M.Port => state.1 (M.portEdge port) := by
  filter_upwards [ae_rawBottomBoundaryKernel_originalAffectedBondDiagonal
    hpath selection d schedule presentations epsilon bottom] with state diagonal
  exact generalCutPhaseReader_port_function hpath hacyclic selection d state.1 diagonal

/-- Exact simultaneous original-port phase preservation under the actual
regular joint contact measure, not merely its vector-chain skeleton. -/
theorem ae_scheduledRegularJointMeasure_generalCutPortPhase
    (hacyclic : M.ParentAcyclic) (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon,
      (fun port : M.Port => generalCutPhaseReader hpath hacyclic selection d state.1
        ((generalCutIncidence hpath hacyclic selection).portEdge port)) =
          fun port : M.Port => state.1 (M.portEdge port) := by
  filter_upwards [ae_scheduledRegularJointMeasure_originalAffectedBondDiagonal
    hpath selection d schedule presentations epsilon] with state diagonal
  exact generalCutPhaseReader_port_function hpath hacyclic selection d state.1 diagonal

/-- The same original-port statement on the original full-real associated
carrier, using only the exact measured chart already proved for that carrier. -/
theorem ae_fullRegularAssociatedMeasure_generalCutPortPhase
    (hacyclic : M.ParentAcyclic) (schedule : M.Definition73AtomLinearization)
    (hfull : M.IsFull)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ input ∂schedule.definition73FullRegularAssociatedMeasure
        hfull hpath presentations epsilon,
      let state := (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull) input
      (fun port : M.Port => generalCutPhaseReader hpath hacyclic selection d state.1
        ((generalCutIncidence hpath hacyclic selection).portEdge port)) =
          fun port : M.Port => state.1 (M.portEdge port) := by
  filter_upwards [ae_fullRegularAssociatedMeasure_originalAffectedBondDiagonal
    hpath selection d schedule hfull presentations epsilon] with input diagonal
  exact generalCutPhaseReader_port_function hpath hacyclic selection d
    ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull) input).1 diagonal

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutRegularContactSupport
