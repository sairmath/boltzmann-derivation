module

public import Boltzmann.HardSphere.Section5StructuralSpliceAllOExistence
public import Boltzmann.HardSphere.Section5Equation588LiteralInitialForestIndex

/-!
# Exact complete-O-deletion condition on the original literal-forest domain

The original consumed-free clause ensures that any fixed original edge
incident to an O-atom survives the actual splice. Its literal port, atom
kind and edge form then witness the same obstruction in the candidate.
Combined with forward preservation, this identifies exactly the deletion
condition on the original input. It does not infer that condition from
static forest, root descent or exact-F membership, and adds no restriction
to the LiteralInitialForestIndex carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
noncomputable section

namespace Section15StructuralEngine

private theorem noFixed_reflects
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell H)
    (consumedFree : ∀ piece (edge : (sequence.pieces piece).1.data.incidence.Edge),
      Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
        (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free)
    (admissible : NoFixedEndIncidentToOAtom (equation588CandidateMoleculeData sequence)) :
    ∀ piece, NoFixedEndIncidentToOAtom (sequence.pieces piece).1.data := by
  intro piece atom side edge incident fixed
  obtain ⟨port, atomEq, sideEq, edgeEq⟩ :=
    ((sequence.pieces piece).1.data.incidence.edgeAtAtomOnSide_iff atom.1 side edge).mp incident
  let tagged : Equation588TaggedPort sequence := ⟨piece, port⟩
  have survives : Equation588TaggedEdgeSurvives (equation588TaggedPortEdge sequence tagged) := by
    refine ⟨equation588TaggedPortOccurrence_nonempty tagged, ?_⟩
    intro consumed
    have free := consumedFree piece ((sequence.pieces piece).1.data.incidence.portEdge port) consumed
    rw [edgeEq, fixed] at free
    cases free
  let globalPort := equation588TaggedPortEquivIdentity sequence tagged
  have globalKind : (equation588CandidateRawIncidence sequence).atomKind
      ((equation588CandidateRawIncidence sequence).portAtom globalPort) = .O := by
    rw [equation588CandidateRawIncidence_portAtom_naming,
      equation588CandidateRawIncidence_atomKind_naming]
    change (sequence.pieces piece).1.data.incidence.atomKind
      ((sequence.pieces piece).1.data.incidence.portAtom port) = .O
    rw [atomEq]
    exact atom.2
  have globalFixed : (equation588CandidateRawIncidence sequence).edgeForm
      ((equation588CandidateRawIncidence sequence).portEdge globalPort) = .nonemptyEnd .fixed := by
    rw [equation588CandidateRawIncidence_portEdge_naming,
      equation588GlobalPortEdge_of_survives tagged survives,
      equation588CandidateRawIncidence_edgeForm_naming,
      equation588GlobalEdgeSlotForm_source]
    change (sequence.pieces piece).1.data.incidence.edgeForm
      ((sequence.pieces piece).1.data.incidence.portEdge port) = .nonemptyEnd .fixed
    rw [edgeEq]
    exact fixed
  apply admissible ⟨_, globalKind⟩ side
    ((equation588CandidateRawIncidence sequence).portEdge globalPort) _ globalFixed
  apply ((equation588CandidateRawIncidence sequence).edgeAtAtomOnSide_iff _ _ _).mpr
  refine ⟨globalPort, rfl, ?_, rfl⟩
  rw [equation588CandidateRawIncidence_portSide_naming]
  exact sideEq

end Section15StructuralEngine

namespace Section5Equation588
variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- On the ORIGINAL domain, the candidate's exact local deletion condition
is equivalent to the same condition on every original piece. Reflection
uses the existing consumed-free field, not an added Full hypothesis. -/
theorem literalInitialForest_noFixedEndIncidentToOAtom_iff
    (input : LiteralInitialForestIndex parameters ell H) :
    NoFixedEndIncidentToOAtom
        (equation588CandidateMoleculeData input.toEquation587ExactRegularRepresentativeSequence) ↔
      ∀ piece, NoFixedEndIncidentToOAtom (input.pieces piece).1.data := by
  constructor
  · exact Section15StructuralEngine.noFixed_reflects
      (Section15StructuralSequence.ofRegular input.toEquation587ExactRegularRepresentativeSequence) input.consumedFree
  · exact Section15StructuralEngine.structuralSplice_noFixedEndIncidentToOAtom
      (Section15StructuralSequence.ofRegular input.toEquation587ExactRegularRepresentativeSequence)

/-- A family of actual original piece deletions exists exactly under the
pointwise local condition shown here. This is an equivalence on the whole
original index type; it does not assert automatic existence from static
index membership or replace that type by an admissible subtype. -/
theorem literalInitialForest_pieceAllODeletedCMolecule_iff
    (input : LiteralInitialForestIndex parameters ell H) :
    Nonempty (∀ piece, AllODeletedCMolecule (input.pieces piece).1.data) ↔
      ∀ piece, NoFixedEndIncidentToOAtom (input.pieces piece).1.data := by
  constructor
  · rintro ⟨deleted⟩ piece
    exact (deleted piece).deletion.source_noFixedEndIncidentToOAtom
  · intro admissible
    exact ⟨fun piece => Classical.choice
      (allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom _
        (input.pieces piece).1.wellFormed (admissible piece))⟩

/-- Whole actual deletion existence and existence of the original piece
family are equivalent, on the unchanged literal-forest index. Thus one
may supply genuine physical normalization on either side of the splice;
it is not necessary to postulate both independent families. -/
theorem literalInitialForest_wholeAllODeletedCMolecule_iff_pieceFamily
    (input : LiteralInitialForestIndex parameters ell H) :
    Nonempty (AllODeletedCMolecule
        (equation588CandidateMoleculeData input.toEquation587ExactRegularRepresentativeSequence)) ↔
      Nonempty (∀ piece, AllODeletedCMolecule (input.pieces piece).1.data) := by
  exact (allODeletedCMolecule_nonempty_iff_noFixedEndIncidentToOAtom _
    (equation588CandidateMoleculeData_wellFormed input.toEquation587ExactRegularRepresentativeSequence)).trans
      ((literalInitialForest_noFixedEndIncidentToOAtom_iff input).trans
        (literalInitialForest_pieceAllODeletedCMolecule_iff input).symm)

end Section5Equation588
end
end Boltzmann.HardSphere
