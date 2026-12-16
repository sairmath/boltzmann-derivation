module

public import Boltzmann.HardSphere.Equation588CandidateMoleculeData
public import Boltzmann.Molecule.ODeletionAdmissibleNormalization

/-!
# Actual complete O-deletion of the structural splice

A fixed end in the assembled candidate is necessarily a surviving original
edge: compression edges are bonds and all-empty edges are empty. Its
incident port keeps the actual original atom, kind and side. Consequently
absence of fixed ends at O-atoms passes from the selected pieces to the
candidate. The already proved exact local normalization theorem then
constructs a genuine complete O-deletion of the whole candidate from the
pieces' actual deletions. No Full premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine
open Classical Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The true port redirection preserves the exact local O-deletion domain.
Fixed ends on C portions remain allowed throughout the structural splice. -/
theorem structuralSplice_noFixedEndIncidentToOAtom
    (sequence : Section15StructuralSequence parameters ell H)
    (admissible : ∀ piece, NoFixedEndIncidentToOAtom (sequence.pieces piece).1.data) :
    NoFixedEndIncidentToOAtom (equation588CandidateMoleculeData sequence) := by
  intro atom side edge incident fixed
  obtain ⟨port, atomEq, sideEq, edgeEq⟩ :=
    ((equation588CandidateRawIncidence sequence).edgeAtAtomOnSide_iff atom.1 side edge).mp incident
  obtain ⟨tagged, rfl⟩ := (equation588TaggedPortEquivIdentity sequence).surjective port
  have isO := atom.2
  rw [← atomEq] at isO
  change (equation588CandidateRawIncidence sequence).atomKind
    ((equation588CandidateRawIncidence sequence).portAtom
      (equation588TaggedPortEquivIdentity sequence tagged)) = .O at isO
  rw [equation588CandidateRawIncidence_portAtom_naming,
    equation588CandidateRawIncidence_atomKind_naming] at isO
  change (sequence.pieces tagged.1).1.data.incidence.atomKind
    ((sequence.pieces tagged.1).1.data.incidence.portAtom tagged.2) = .O at isO
  have portFixed : (equation588CandidateRawIncidence sequence).edgeForm
      ((equation588CandidateRawIncidence sequence).portEdge
        (equation588TaggedPortEquivIdentity sequence tagged)) = .nonemptyEnd .fixed := by
    rw [edgeEq]
    exact fixed
  rw [equation588CandidateRawIncidence_portEdge_naming,
    equation588CandidateRawIncidence_edgeForm_naming] at portFixed
  cases slotEq : equation588GlobalPortEdge tagged with
  | inl surviving =>
      rw [slotEq, equation588GlobalEdgeSlotForm_source] at portFixed
      have originalEdge := (equation588GlobalPortEdge_eq_source_iff tagged surviving).mp slotEq
      have originalFixed : (sequence.pieces tagged.1).1.data.incidence.edgeForm
          ((sequence.pieces tagged.1).1.data.incidence.portEdge tagged.2) = .nonemptyEnd .fixed := by
        change equation588TaggedEdgeForm sequence (equation588TaggedPortEdge sequence tagged) = _
        rw [originalEdge]
        exact portFixed
      apply admissible tagged.1 ⟨_, isO⟩ side
        ((sequence.pieces tagged.1).1.data.incidence.portEdge tagged.2) _ originalFixed
      apply ((sequence.pieces tagged.1).1.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      refine ⟨tagged.2, rfl, ?_, rfl⟩
      rw [equation588CandidateRawIncidence_portSide_naming] at sideEq
      exact sideEq
  | inr other =>
      cases other with
      | inl bond =>
          simp only [slotEq, equation588GlobalEdgeSlotForm_bond] at portFixed
          cases portFixed
      | inr empty =>
          simp only [slotEq, equation588GlobalEdgeSlotForm_allEmpty] at portFixed
          cases portFixed

/-- Actual complete deletion choices on the original pieces construct
existence of a genuine complete deletion of their whole structural splice.
No global deletion or additional admissibility premise is supplied. -/
theorem structuralSplice_allODeletedCMolecule_nonempty
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data) :
    Nonempty (AllODeletedCMolecule (equation588CandidateMoleculeData sequence)) :=
  allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom _
    (equation588CandidateMoleculeData_wellFormed sequence)
    (structuralSplice_noFixedEndIncidentToOAtom sequence
      (fun piece => (deleted piece).deletion.source_noFixedEndIncidentToOAtom))

end
end Boltzmann.HardSphere.Section15StructuralEngine
