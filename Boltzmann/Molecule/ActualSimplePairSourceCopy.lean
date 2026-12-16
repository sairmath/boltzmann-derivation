module

public import Boltzmann.Molecule.ActualVectorJointCutReadback
public import Boltzmann.Molecule.Definition73ScheduledJointSupport
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases
public import Boltzmann.Molecule.Cutting.Regular

/-!
# Actual source copies for an arbitrary original O simple pair

Locked paper: equation (7.4), Remark 7.7 and Definition 8.2, printed
pages 64--68. A simple pair is not assumed to occupy the first ordered
branch, nor to have its fixed member on the bottom. The literal serial
ports identify it with one of the two ordered presentation branches.

The vector-only joint source and the actual scheduled regular joint source
each supply their OWN ordered O-copy equations. Their resulting AE pair
equality keeps the original all-edge state and signed clocks unchanged.
There is no ambient AE transfer, arbitrary source-law premise, radial
assumption on the vector source, or conditional claim for every fixed tuple.
In a fixed/star chart application the fixed tuple must be the one split
from the SAME current source state, not an independently prescribed fiber.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSimplePairSourceCopy

open Classical MeasureTheory FixedClockVectorJointSource

noncomputable section

private theorem serialAt_of_presentation_pair
    {M : RawIncidence} {atom : M.Atom} {lower upper : M.Port}
    (serial : M.Definition73SerialPairAt atom lower upper) :
    M.SerialAt atom (M.portEdge lower) (M.portEdge upper) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge serial.1, ?_, serial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨upper, ((M.mem_topPortsAt atom upper).mp serial.2.1).1,
    ((M.mem_topPortsAt atom upper).mp serial.2.1).2, rfl⟩

private theorem phase_eq_of_ordered_copy_serialAt
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (copies : presentation.outgoingPhasePair phases = presentation.incomingPhasePair phases)
    {lower upper : M.Edge} (serial : M.SerialAt atom lower upper) :
    phases lower = phases upper := by
  rcases (M.edgeAtAtomOnSide_iff atom .bottom lower).mp serial.1 with
    ⟨port, atomEq, sideEq, edgeEq⟩
  have member := (M.mem_bottomPortsAt atom port).mpr ⟨atomEq, sideEq⟩
  rcases presentation.bottom_exhaustive port member with first | second
  · have lowerEq : lower = M.portEdge presentation.bottomFirst := by
      rw [← edgeEq, first]
    have edgesEq := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge lower) rfl (by rw [lowerEq]) serial
      (serialAt_of_presentation_pair presentation.first_serial)
    rw [edgesEq.1, edgesEq.2]
    exact congrArg Prod.fst copies.symm
  · have lowerEq : lower = M.portEdge presentation.bottomSecond := by
      rw [← edgeEq, second]
    have edgesEq := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge lower) rfl (by rw [lowerEq]) serial
      (serialAt_of_presentation_pair presentation.second_serial)
    rw [edgesEq.1, edgesEq.2]
    exact congrArg Prod.snd copies.symm

/-- Ordered presentation copies identify the two original simple-pair
phases in either orientation. The pointwise implication needs no extra
kind premise: the actual O kind supplies its copy hypothesis below. -/
theorem phase_eq_of_simplePair_overlapCopies
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (copies : presentation.outgoingPhasePair phases = presentation.incomingPhasePair phases)
    {fixedEdge freeEdge : M.Edge} (pair : M.SimplePairAt atom fixedEdge freeEdge) :
    phases fixedEdge = phases freeEdge := by
  rcases pair.2.2 with serial | serial
  · exact phase_eq_of_ordered_copy_serialAt hpath presentation phases copies serial
  · exact (phase_eq_of_ordered_copy_serialAt hpath presentation phases copies serial).symm

/-- The literal vector-only joint source itself supplies the simple-pair
copy, for every real diameter and natural dimension, without contact support. -/
theorem ae_vectorJointSource_simplePair_copy
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {atom : M.Atom} {fixedEdge freeEdge : M.Edge}
    (overlap : M.atomKind atom = .O) (pair : M.SimplePairAt atom fixedEdge freeEdge) :
    ∀ᵐ state ∂vectorJointSource (d := d) schedule presentations epsilon,
      state.1 fixedEdge = state.1 freeEdge := by
  filter_upwards [ActualVectorJointCutReadback.ae_vectorJointSource_overlapCopies
    (d := d) schedule hpath presentations epsilon] with state copies
  exact phase_eq_of_simplePair_overlapCopies hpath (presentations atom) state.1
    (copies atom overlap) pair

/-- Independently, the genuine regular scheduled JOINT source supplies
the same literal pair copy. This neither conditions the vector source nor
asserts the conclusion under arbitrary fixed-end conditional measures. -/
theorem ae_scheduledRegularJointMeasure_simplePair_copy
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {atom : M.Atom} {fixedEdge freeEdge : M.Edge}
    (overlap : M.atomKind atom = .O) (pair : M.SimplePairAt atom fixedEdge freeEdge) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      state.1 fixedEdge = state.1 freeEdge := by
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    (d := d) hpath presentations epsilon] with state regular
  have copies : (presentations atom).outgoingPhasePair state.1 =
      (presentations atom).incomingPhasePair state.1 := by
    simpa only [overlap, definition73SerialOutput] using (regular atom).2.2
  exact phase_eq_of_simplePair_overlapCopies hpath (presentations atom) state.1 copies pair

end

end Boltzmann.Molecule.ActualSimplePairSourceCopy
