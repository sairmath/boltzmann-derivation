module

public import Boltzmann.Molecule.Section10.ExactConnectionAlternative
public import Boltzmann.Molecule.Cutting.ToyLayerSourcePredicates
public import Boltzmann.Molecule.Equation588AdjacentInterface

/-!
# Closed-prefix connection counts with the actual initial-link remainder

Locked source: arXiv:2408.07818v3, Proposition 10.4(9), Definition 11.23(2)
and Proposition 11.24. The existing Section 11 connected-crossing carrier is
used unchanged. For arbitrary initial support, all crossings are covered by
that carrier and the literal initial-link alternative. Empty support removes
the latter and gives the exact closed-prefix count, including the regular
top. The error class is used only strictly below its top. No fictitious
successor layer or common empty-support assumption is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

noncomputable section

variable (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}

/-- The initial-link alternative among actual upper crossings of a closed
prefix, retaining the existing Definition 3.19 predicate. -/
def section11ClosedPrefixInitialRemainder (upper : AtomLayer M.data.layers.bounds) :
    Finset M.data.incidence.Line := by
  classical
  exact (M.data.layers.linesCrossingAt upper).filter
    (M.data.FormsInitialLinkWithin M.wellFormed (M.data.layers.regularClosedPrefixAtoms upper))

/-- Exact carrier coverage, using the proved distinct-root/cycle/link
alternative on each individual crossing. -/
theorem section11_closedPrefix_crossings_eq_union
    (upper : AtomLayer M.data.layers.bounds)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      (MoleculeData.ExactIsFErrorRepresentative parameters M ∧ upper.1 < parameters.ell)) :
    M.data.layers.linesCrossingAt upper =
      M.data.layers.toyConnectedCrossings M.wellFormed.bondOrientation
        (M.data.layers.regularClosedPrefixAtoms upper) (M.data.layers.linesCrossingAt upper) ∪
      M.section11ClosedPrefixInitialRemainder upper := by
  classical
  ext line
  constructor
  · intro crossing
    have alternative := member.elim
      (fun regular => M.exactF_closedPrefix_connection_alternative regular upper line crossing)
      (fun error => M.exactFError_closedPrefix_connection_alternative
        error.1 upper error.2 line crossing)
    rcases alternative with connected | cyclic | linked
    · exact Finset.mem_union_left _
        ((M.data.layers.mem_toyConnectedCrossings_iff_definition319
          M.wellFormed.bondOrientation _ _ line).mpr ⟨crossing, Or.inl connected⟩)
    · exact Finset.mem_union_left _
        ((M.data.layers.mem_toyConnectedCrossings_iff_definition319
          M.wellFormed.bondOrientation _ _ line).mpr ⟨crossing, Or.inr cyclic⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨crossing, linked⟩)
  · intro belongs
    rcases Finset.mem_union.mp belongs with counted | linked
    · exact ((M.data.layers.mem_toyConnectedCrossings_iff_definition319
        M.wellFormed.bondOrientation _ _ line).mp counted).1
    · exact (Finset.mem_filter.mp linked).1

/-- The resulting Section 11 count bound with arbitrary initial support.
The two terms can overlap; no unjustified disjointness is asserted. -/
theorem section11_closedPrefix_crossing_count_le
    (upper : AtomLayer M.data.layers.bounds)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      (MoleculeData.ExactIsFErrorRepresentative parameters M ∧ upper.1 < parameters.ell)) :
    (M.data.layers.linesCrossingAt upper).card ≤
      (M.data.layers.toyConnectedCrossings M.wellFormed.bondOrientation
        (M.data.layers.regularClosedPrefixAtoms upper) (M.data.layers.linesCrossingAt upper)).card +
      (M.section11ClosedPrefixInitialRemainder upper).card := by
  calc
    (M.data.layers.linesCrossingAt upper).card =
        (M.data.layers.toyConnectedCrossings M.wellFormed.bondOrientation
          (M.data.layers.regularClosedPrefixAtoms upper) (M.data.layers.linesCrossingAt upper) ∪
          M.section11ClosedPrefixInitialRemainder upper).card :=
      congrArg Finset.card (M.section11_closedPrefix_crossings_eq_union upper member)
    _ ≤ _ := Finset.card_union_le _ _

/-- Empty actual H0 removes the initial-link remainder pointwise. -/
theorem section11ClosedPrefixInitialRemainder_eq_empty
    (emptySupport : initialLinkLabelSet M = ∅)
    (upper : AtomLayer M.data.layers.bounds) :
    M.section11ClosedPrefixInitialRemainder upper = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro line belongs
  obtain ⟨linked, _, incident⟩ := (Finset.mem_filter.mp belongs).2
  have supported := (mem_initialLinkLabelSet M (M.labels linked)).mpr
    ⟨linked, incident, rfl⟩
  rw [emptySupport] at supported
  exact Finset.notMem_empty _ supported

/-- The closed-prefix version of the Section 11 bottom identity. For
regular F it includes the top layer, where a successor need not exist. -/
theorem section11_closedPrefix_connectedCrossings_eq_of_empty
    (upper : AtomLayer M.data.layers.bounds)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      (MoleculeData.ExactIsFErrorRepresentative parameters M ∧ upper.1 < parameters.ell))
    (emptySupport : initialLinkLabelSet M = ∅) :
    M.data.layers.toyConnectedCrossings M.wellFormed.bondOrientation
      (M.data.layers.regularClosedPrefixAtoms upper) (M.data.layers.linesCrossingAt upper) =
        M.data.layers.linesCrossingAt upper := by
  have coverage := M.section11_closedPrefix_crossings_eq_union upper member
  rw [M.section11ClosedPrefixInitialRemainder_eq_empty emptySupport upper,
    Finset.union_empty] at coverage
  exact coverage.symm

end
end Boltzmann.Molecule.LabeledMolecule
