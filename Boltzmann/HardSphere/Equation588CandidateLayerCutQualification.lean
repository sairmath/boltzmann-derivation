module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutIsomorphism
public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport

/-!
# Exact selected-piece qualification after conditional cut recovery

The arbitrary literal root set in Definition 5.11 is preserved without
replacing it by an initial segment or its cardinality. Every component,
cluster, recollision and auxiliary-forest clause is transported using the
existing complete physical-isomorphism bridges. Only then is the actual
selected cut placed in the source piece's exact representative carrier.

The concrete qualification and class equality retain BOTH displayed
premises: every consumed source edge at the selected piece is free, and the
candidate has its explicit inherited-label kernel. Neither is asserted for
arbitrary sequences. The final equality concerns this selected piece and
this actual conditional cut, not representative-independent gluing or a
quotient/summation inverse for (5.88).

Source: Definitions 3.1--3.3, pages 25--27; the complete Definition 5.7(3)
conditions, pages 40--42; Definition 5.11 and the arbitrary-root substitution
in (5.87)--(5.88), pages 47--48 and 57--58 of the locked paper.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.PhysicalLabeledMoleculeIso

open Boltzmann.HardSphere

/-- Every common exact Definition-5.7 clause is invariant at an arbitrary
literal root set, with complete component and cluster quantifiers. -/
theorem exactCommonRepresentativeConditionsAtRoot_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ) :
    Definition57ExactCommonRepresentativeConditionsAtRoot parameters ell H target ↔
      Definition57ExactCommonRepresentativeConditionsAtRoot parameters ell H source := by
  constructor
  · rintro ⟨positive, single, labels, roots, bounds, forest⟩
    exact ⟨positive, (iso.singleLayerAt_iff ell).mp single,
      iso.rootLabelSet_eq.symm.trans labels,
      iso.allExactComponentsContainRoot_iff.mp roots,
      (iso.exactEveryClusterWithinBounds_iff parameters).mp bounds,
      iso.exactClusterGraphIsForest_iff.mp forest⟩
  · rintro ⟨positive, single, labels, roots, bounds, forest⟩
    exact ⟨positive, (iso.singleLayerAt_iff ell).mpr single,
      iso.rootLabelSet_eq.trans labels,
      iso.allExactComponentsContainRoot_iff.mpr roots,
      (iso.exactEveryClusterWithinBounds_iff parameters).mpr bounds,
      iso.exactClusterGraphIsForest_iff.mpr forest⟩

/-- The complete arbitrary-root regular predicate additionally transports
the strict cluster bound for EVERY complete component. -/
theorem exactIsFRepresentativeAtRoot_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ) :
    Definition57ExactIsFRepresentativeAtRoot parameters ell H target ↔
      Definition57ExactIsFRepresentativeAtRoot parameters ell H source := by
  unfold Definition57ExactIsFRepresentativeAtRoot
  rw [iso.exactCommonRepresentativeConditionsAtRoot_iff,
    iso.allExactComponentClusterNumber_lt_iff]

end Boltzmann.Molecule.PhysicalLabeledMoleculeIso

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)
variable (hfree : ∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
  Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
    (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free)
variable (hkernel : Equation588InheritedLabelKernelExact sequence)

include hfree hkernel

/-- The actual conditional cut satisfies the FULL selected-piece regular
predicate; its qualification is proved, not taken as a typing premise. -/
theorem equation588CandidateLayerCut_exactIsFRepresentative_of_consumedFree :
    Definition57ExactIsFRepresentativeAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (sequence.roots (equation587CurrentRootIndex piece))
      ((equation588CandidateLabeledMolecule sequence hkernel).layerCut
        (equation588CandidatePieceLayer piece)) :=
  ((equation588CandidateLayerCutPhysicalLabeledMoleculeIsoOfConsumedFree
    sequence piece hfree hkernel).exactIsFRepresentativeAtRoot_iff
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (sequence.roots (equation587CurrentRootIndex piece))).mp
    (sequence.pieces piece).2

/-- The actual cut belongs to the precise displayed root carrier, after
all qualification clauses have been transported from its source piece. -/
def equation588CandidateLayerCutExactFAtRootOfConsumedFree :
    Definition57ExactFAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (sequence.roots (equation587CurrentRootIndex piece)) :=
  ⟨(equation588CandidateLabeledMolecule sequence hkernel).layerCut
      (equation588CandidatePieceLayer piece),
    equation588CandidateLayerCut_exactIsFRepresentative_of_consumedFree
      sequence piece hfree hkernel⟩

/-- This conditional qualified cut represents the SAME actual selected
Definition-5.11 class, with every literal root label and structural field. -/
theorem equation588CandidateLayerCut_pieceClass_of_consumedFree :
    definition511FAtRootClass
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (sequence.roots (equation587CurrentRootIndex piece))
      (equation588CandidateLayerCutExactFAtRootOfConsumedFree
        sequence piece hfree hkernel) =
      sequence.pieceClass piece :=
  Quotient.sound
    ⟨equation588CandidateLayerCutLabeledMoleculeIsoOfConsumedFree
      sequence piece hfree hkernel⟩

end

end Boltzmann.HardSphere
