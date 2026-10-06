module

public import Boltzmann.Molecule.FixedClockVectorScheduleSupport
public import Boltzmann.Molecule.FixedClockVectorExecution
public import Boltzmann.Molecule.ActualOverlapFreeRouteReadback

/-!
# Actual vector execution supplies its own cut-route copy equations


The finite vector-only kernel is a Dirac at its literal shared-edge
execution. Its proved original O support therefore yields pointwise O
copying at that execution, not a new supplied compatibility hypothesis.
Splitting its final phases by the EXISTING star/fixed measurable
equivalence recovers the identical original source for C771's actual
cut tree. Every created free end then reads the specified fixed anchor.

The fixed tuple here is read from this final state: this is NOT a
conditional law at arbitrary preassigned fixed top phases. All signed
clocks and every original edge, including empty ends, remain. No radial
contact, flux, independent terminal product, physical Q or full Delta
identification is supplied, and selected C equations are not inferred
for a separately fixed normal family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualVectorCutRoute

open Classical MeasureTheory ProbabilityTheory
open FixedClockVectorAtomKernel FixedClockVectorScheduleSupport FixedClockVectorExecution
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalStarOrigin
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualCreatedEventOrigin ActualGlobalFreeFixedRoute ActualCutTreeRegularContact
open scoped ProbabilityTheory

noncomputable section

/-- The actual finite vector execution satisfies original O copies
pointwise, by its OWN Dirac normalization and its OWN scheduled support. -/
theorem vectorForwardState_overlapCopies
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (times : M.Atom → ℝ)
    (initial : Definition73AllEdgeRealAssociatedVariables d M) :
    ∀ atom : M.Atom, M.atomKind atom = .O →
      (presentations atom).outgoingPhasePair
          (vectorForwardState presentations epsilon times
            (List.ofFn schedule.atomAt) initial).1 =
        (presentations atom).incomingPhasePair
          (vectorForwardState presentations epsilon times
            (List.ofFn schedule.atomAt) initial).1 := by
  have support := ae_fixedClockVectorSchedule_overlapCopies
    schedule hpath presentations epsilon times initial
  rw [forwardVectorKernel_eq_deterministic, Kernel.deterministic_apply,
    ae_dirac_eq] at support
  exact support

/-- Every terminal free phase of the SAME actual cut chart reads its
original end or created fixed anchor, with no supplied O-copy hypothesis. -/
theorem terminal_phase_eq_decoded_origin_of_vectorExecution
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : data.incidence.Atom → ℝ)
    (initial : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : TerminalNonemptyFree tree) :
    let state := vectorForwardState presentations epsilon times
      (List.ofFn schedule.atomAt) initial
    let coordinates := (definition73StarFixedPhaseMeasurableEquiv d data.incidence).symm state.1
    let originalFixed := coordinates.2
    let input : Definition73RealAssociatedVariables d data.incidence := (coordinates.1, state.2)
    (terminalState tree d originalFixed input edge.1).1 edge.2.val.val =
      match freeOriginDecode tree edge with
      | Sum.inl original => state.1 original.val.val
      | Sum.inr event => terminalFixedParameters tree d originalFixed
          (terminalMeasurableEquiv tree d input)
          (createdFixedLocation tree event).1 (createdFixedLocation tree event).2 := by
  dsimp only
  let state := vectorForwardState presentations epsilon times
    (List.ofFn schedule.atomAt) initial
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
    exact vectorForwardState_overlapCopies schedule wellFormed.linePathWellFormed
      presentations epsilon times initial
  have readback := ActualOverlapFreeRouteReadback.terminal_phase_eq_decoded_origin_of_overlapCopies
    tree d presentations originalFixed input copies edge
  rw [recovered] at readback
  exact readback

end

end Boltzmann.Molecule.ActualVectorCutRoute
