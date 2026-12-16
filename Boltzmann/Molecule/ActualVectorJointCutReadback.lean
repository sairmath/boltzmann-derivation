module

public import Boltzmann.Molecule.ActualVectorCutRoute
public import Boltzmann.Molecule.FixedClockVectorJointSource

/-!
# Exact O-copy and cut-route readback under the original vector joint source


The source is the literal bottom-phase and signed-clock volume image
under the actual finite vector execution. Its original O copies follow
from that execution pointwise and the proved measurable source map.
They are not borrowed from a regular-contact or ambient-volume measure.

The SAME final original phases are split into their genuine star and fixed
blocks. C771's actual terminal route then holds on one common source-AE
set for every terminal free edge. No supplied copy locus, radial equation,
unit normal, source positivity or fixed-top conditional law is assumed.

This identifies readers for THIS finite vector source. Flux/radial weights,
original clock-domain restrictions, mixed-fixed operator composition and
the full physical Q_M application remain separate. No unconditioned raw
source is relabeled as an arbitrary fixed-end fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualVectorJointCutReadback

open Classical MeasureTheory ProbabilityTheory
open FixedClockVectorJointSource ActualVectorCutRoute
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalStarOrigin
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualCreatedEventOrigin ActualGlobalFreeFixedRoute ActualCutTreeRegularContact
open scoped ProbabilityTheory

noncomputable section

/-- On its OWN joint source, every original O atom satisfies both ordered
phase-copy equations simultaneously, without an input support premise. -/
theorem ae_vectorJointSource_overlapCopies
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂vectorJointSource (d := d) schedule presentations epsilon,
      ∀ atom : M.Atom, M.atomKind atom = .O →
        (presentations atom).outgoingPhasePair state.1 =
          (presentations atom).incomingPhasePair state.1 := by
  have locus : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ∀ atom : M.Atom, M.atomKind atom = .O →
        (presentations atom).outgoingPhasePair state.1 =
          (presentations atom).incomingPhasePair state.1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun
        ((presentations atom).measurable_outgoingPhasePair.comp measurable_fst)
        ((presentations atom).measurable_incomingPhasePair.comp measurable_fst)
  unfold vectorJointSource
  apply (ae_map_iff
    (measurable_vectorBottomClockState schedule presentations epsilon).aemeasurable locus).mpr
  exact Filter.Eventually.of_forall fun input =>
    vectorForwardState_overlapCopies schedule hpath presentations epsilon input.2
      (definition73BottomSeed input.1)

/-- One common almost-everywhere set gives literal phase readback along
ALL terminal free-origin routes of the SAME actual cut tree and source. -/
theorem ae_vectorJointSource_terminal_phase_eq_decoded_origin
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    ∀ᵐ state ∂vectorJointSource (d := d) schedule presentations epsilon,
      let coordinates := (definition73StarFixedPhaseMeasurableEquiv d data.incidence).symm state.1
      let originalFixed := coordinates.2
      let input : Definition73RealAssociatedVariables d data.incidence := (coordinates.1, state.2)
      ∀ edge : TerminalNonemptyFree tree,
        (terminalState tree d originalFixed input edge.1).1 edge.2.val.val =
          match freeOriginDecode tree edge with
          | Sum.inl original => state.1 original.val.val
          | Sum.inr event => terminalFixedParameters tree d originalFixed
              (terminalMeasurableEquiv tree d input)
              (createdFixedLocation tree event).1 (createdFixedLocation tree event).2 := by
  filter_upwards [ae_vectorJointSource_overlapCopies
    schedule wellFormed.linePathWellFormed presentations epsilon] with state sourceCopies
  dsimp only
  intro edge
  let coordinates := (definition73StarFixedPhaseMeasurableEquiv d data.incidence).symm state.1
  let originalFixed := coordinates.2
  let input : Definition73RealAssociatedVariables d data.incidence := (coordinates.1, state.2)
  have recovered : definition73GlueFixedPhase d data.incidence originalFixed input.1 = state.1 := by
    exact (definition73StarFixedPhaseMeasurableEquiv d data.incidence).apply_symm_apply state.1
  have copies : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O →
      (presentations atom).outgoingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1) =
        (presentations atom).incomingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1) := by
    rw [recovered]
    exact sourceCopies
  have readback := ActualOverlapFreeRouteReadback.terminal_phase_eq_decoded_origin_of_overlapCopies
    tree d presentations originalFixed input copies edge
  rw [recovered] at readback
  exact readback

end

end Boltzmann.Molecule.ActualVectorJointCutReadback
