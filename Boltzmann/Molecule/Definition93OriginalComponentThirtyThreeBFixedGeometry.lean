module

public import Boltzmann.Molecule.Definition93OriginalThirtyThreeBFixedOrientation
public import Boltzmann.Molecule.AtomBearingComponentNoEmpty
public import Boltzmann.Molecule.Definition93OrientedTwoAtomSchedule

/-!
# Original fixed geometry of an actual complete {33B} component


Locked arXiv:2408.07818v3, Definition8.11, printed71, and the higher-top /
lower-bottom geometry in Proposition9.3(2), printed78--82. This theorem
uses the existing canonical restriction to ONE COMPLETE atom-bearing
component of the original well-formed source. Its whole {33B} predicate,
C-only kinds and literal seven-edge count derive the actual unique parent
bond and the exact original fixed carrier in parent-top / child-bottom order.

There is no supplied atom-bearing, two-atom, unique-bond, no-empty, regularity,
fixed-shape or branch-presentation premise. A target atom transports back to
the SAME source component. No atom-only cut replaces the canonical component,
and no source, covariance or physical-operator assertion is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentThirtyThreeBFixedGeometry

/-- An actual atom-bearing complete {33B} C-component with seven original
edges has a unique oriented parent bond and exactly the parent-top and
child-bottom original fixed ends. All labels belong to the SAME canonical
complete-component target, whose well-formedness is inherited. -/
theorem exists_original_parent_bond_and_fixed_carrier
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (shape : (componentRestrictionData
      source wellFormed {component}).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
    (allC : (componentRestrictionData
      source wellFormed {component}).IsCMolecule)
    (seven : (componentRestrictionData
      source wellFormed {component}).incidence.edgeCount = 7) :
    let target := componentRestrictionData
      source wellFormed {component}
    ∃ F G : target.incidence.Atom, ∃ bond : target.incidence.Edge,
      ∃ fixedF fixedG : target.incidence.Port,
        F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
        target.incidence.ParentVia bond F G ∧
        (∀ edge, target.incidence.edgeForm edge = .bond → edge = bond) ∧
        target.incidence.portAtom fixedF = F ∧ target.incidence.portAtom fixedG = G ∧
        target.incidence.edgeForm (target.incidence.portEdge fixedF) = .nonemptyEnd .fixed ∧
        target.incidence.edgeForm (target.incidence.portEdge fixedG) = .nonemptyEnd .fixed ∧
        target.incidence.portSide fixedF = .top ∧
        target.incidence.portSide fixedG = .bottom ∧
        target.incidence.portEdge fixedF ≠ target.incidence.portEdge fixedG ∧
        (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
          edge = target.incidence.portEdge fixedF ∨ edge = target.incidence.portEdge fixedG) := by
  classical
  let target := componentRestrictionData
    source wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  obtain ⟨A, B, differentAB, allAtoms, pA, pB, atA, atB, fixedA, fixedB,
      edgesDifferent, coverage⟩ :=
    OriginalThirtyThreeFixedBoundary.exists_original_fixed_pair_and_exact_carrier
      target.incidence targetWellFormed.nonemptyEndsHaveOnePort
      targetWellFormed.atomsHaveTwoTopPorts targetWellFormed.atomsHaveTwoBottomPorts shape.1
  have hasAtom : (source.incidence.moleculeComponentAtoms component).Nonempty := by
    let realization :=
      ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wellFormed {component}
    let retained := realization.atomEquiv.symm A
    obtain ⟨edge, side, selected, incidence⟩ :=
      (source.mem_atomsInMoleculeComponents_iff {component} retained.1).mp retained.2
    refine ⟨retained.1, (source.incidence.mem_moleculeComponentAtoms component retained.1).mpr
      ⟨edge, side, ?_, incidence⟩⟩
    change source.incidence.moleculeComponentOfEdge edge ∈ {component} at selected
    exact Finset.mem_singleton.mp selected
  have two : target.incidence.atomCount = 2 :=
    OrientedTwoAtomSchedule.atomCount_eq_two A B differentAB allAtoms
  obtain ⟨bond, bondForm, uniqueBond⟩ :=
    AtomBearingComponentNoEmpty.canonical_singleton_unique_bond_of_two_atoms_seven_edges
      source wellFormed component hasAtom two seven
  let originalBond : target.incidence.BondEdge := ⟨bond, bondForm⟩
  let F := targetWellFormed.bondOrientation.parentAtom originalBond
  let G := targetWellFormed.bondOrientation.childAtom originalBond
  have parent : target.incidence.ParentVia bond F G :=
    targetWellFormed.bondOrientation.parentVia_endpoints originalBond
  have different : F ≠ G := targetWellFormed.parentAcyclic.parent_ne ⟨bond, parent⟩
  have exhaustive : ∀ atom : target.incidence.Atom, atom = F ∨ atom = G := by
    intro atom
    rcases allAtoms F with firstA | firstB <;> rcases allAtoms G with secondA | secondB
    · exact False.elim (different (firstA.trans secondA.symm))
    · exact (allAtoms atom).imp (fun h => h.trans firstA.symm) (fun h => h.trans secondB.symm)
    · rcases allAtoms atom with atFirst | atSecond
      · exact Or.inr (atFirst.trans secondA.symm)
      · exact Or.inl (atSecond.trans firstB.symm)
    · exact False.elim (different (firstB.trans secondB.symm))
  have orderedFixed : ∃ fixedF fixedG : target.incidence.Port,
      target.incidence.portAtom fixedF = F ∧ target.incidence.portAtom fixedG = G ∧
      target.incidence.edgeForm (target.incidence.portEdge fixedF) = .nonemptyEnd .fixed ∧
      target.incidence.edgeForm (target.incidence.portEdge fixedG) = .nonemptyEnd .fixed ∧
      target.incidence.portEdge fixedF ≠ target.incidence.portEdge fixedG ∧
      (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
        edge = target.incidence.portEdge fixedF ∨ edge = target.incidence.portEdge fixedG) := by
    rcases allAtoms F with firstA | firstB
    · have secondB : G = B := by
        rcases allAtoms G with secondA | secondB
        · exact False.elim (different (firstA.trans secondA.symm))
        · exact secondB
      exact ⟨pA, pB, atA.trans firstA.symm, atB.trans secondB.symm,
        fixedA, fixedB, edgesDifferent, coverage⟩
    · have secondA : G = A := by
        rcases allAtoms G with secondA | secondB
        · exact secondA
        · exact False.elim (different (firstB.trans secondB.symm))
      refine ⟨pB, pA, atB.trans firstB.symm, atA.trans secondA.symm,
        fixedB, fixedA, edgesDifferent.symm, ?_⟩
      intro edge
      exact (coverage edge).trans or_comm
  obtain ⟨fixedF, fixedG, fixedFAtom, fixedGAtom, fixedFForm, fixedGForm,
      fixedDifferent, fixedCarrier⟩ := orderedFixed
  have fixedSides :=
    OriginalThirtyThreeBFixedOrientation.original_fixed_ports_are_parent_top_child_bottom
      target.incidence targetWellFormed.linePathWellFormed targetWellFormed.parentAcyclic
      (target.incidence.isRegular_of_isCMolecule allC) targetWellFormed.atomsHaveTwoTopPorts
      targetWellFormed.atomsHaveTwoBottomPorts shape F G bond parent uniqueBond (allC F) (allC G)
  exact ⟨F, G, bond, fixedF, fixedG, different, exhaustive, parent, uniqueBond,
    fixedFAtom, fixedGAtom, fixedFForm, fixedGForm,
    fixedSides.1 fixedF fixedFAtom fixedFForm,
    fixedSides.2 fixedG fixedGAtom fixedGForm, fixedDifferent, fixedCarrier⟩

end Boltzmann.Molecule.OriginalComponentThirtyThreeBFixedGeometry
