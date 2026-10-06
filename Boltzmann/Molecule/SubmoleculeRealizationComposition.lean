module

public import Boltzmann.Molecule.SubmoleculeCutEdgeForms

/-!
# Composition of actual induced atom-submolecule realizations

Pull the second actual atom subset back through the first atom equivalence.
Reuse the existing exact further-cut atom, port and edge equivalences and
the proved induced-edge-form composition. Original serial pairings and the
actual incident-line owner maps then give the complete original realization.

Neither an abstract target carrier nor a composed realization is a premise.
The relation still makes no assertion about empty-line allocation, roots,
initial links or physical history; those are supplied separately where used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AtomSubmoleculeRealization
open Classical
noncomputable section

variable {ambient intermediate target : MoleculeData}
  {completed : AtomSubmolecule ambient} {selected : AtomSubmolecule intermediate}

/-- An actual atom-incident target line reads an atom-incident ambient
line, as derived from the complete retained edge carrier and owner law. -/
def sourceIncidentLine (realization : AtomSubmoleculeRealization ambient target completed)
    (line : AtomIncidentTargetLine target) : AtomIncidentTargetLine ambient :=
  ⟨realization.lineSource line, by
    obtain ⟨edge, owner⟩ := line.2
    let original := realization.edgeEquiv.symm edge
    obtain ⟨port, atEdge, _⟩ := original.2
    let incident : AtomIncidentTargetEdge ambient := ⟨original.1, ⟨port, atEdge⟩⟩
    refine ⟨incident, ?_⟩
    have same : (realization.edgeEquiv original).line = line := by
      apply Subtype.ext
      change target.incidence.lineOfEdge
        (realization.edgeEquiv (realization.edgeEquiv.symm edge)).1 = line.1
      rw [Equiv.apply_symm_apply]
      exact owner
    exact (realization.lineOfEdge_map original).symm.trans
      (congrArg realization.lineSource same)⟩

private def liftCutEdge
    (first : AtomSubmoleculeRealization ambient intermediate completed)
    (selected : AtomSubmolecule intermediate)
    (edge : RetainedSubmoleculeEdge ambient (first.cutAtoms selected)) :
    RetainedSubmoleculeEdge ambient completed :=
  ⟨edge.1, by
    obtain ⟨port, atEdge, member⟩ := edge.2
    exact ⟨port, atEdge, first.cutAtoms_subset selected member⟩⟩

/-- Compose the two genuine induced realizations on the literal pulled-
back atom subset. Every complete carrier and induced-form clause is proved
from the original two maps; no composed geometric witness is assumed. -/
def compose (first : AtomSubmoleculeRealization ambient intermediate completed)
    (second : AtomSubmoleculeRealization intermediate target selected) :
    AtomSubmoleculeRealization ambient target (first.cutAtoms selected) where
  ambientWellFormed := first.ambientWellFormed
  targetWellFormed := second.targetWellFormed
  atomEquiv := (first.cutAtomEquiv selected).trans second.atomEquiv
  edgeEquiv := (first.cutEdgeEquiv selected).trans second.edgeEquiv
  portEquiv := (first.cutPortEquiv selected).trans second.portEquiv
  lineSource line := first.lineSource (second.sourceIncidentLine line)
  atomKind_map atom :=
    (second.atomKind_map (first.cutAtomEquiv selected atom)).trans
      ((first.cut_incidence_readers selected).1 atom)
  edgeForm_map edge := by
    have same := (second.edgeForm_map (first.cutEdgeEquiv selected edge)).unique
      (intermediate.allLineAtomPrefixEdgeForm_retained selected (first.cutEdgeEquiv selected edge))
    have original := ambient.allLineAtomPrefixEdgeForm_retained (first.cutAtoms selected) edge
    rw [← first.cut_edgeForm selected edge, ← same] at original
    exact original
  portEdge_map port :=
    (second.portEdge_map (first.cutPortEquiv selected port)).trans
      (congrArg (fun edge => (second.edgeEquiv edge).1)
        ((first.cut_incidence_readers selected).2.2.1 port))
  portAtom_map port :=
    (second.portAtom_map (first.cutPortEquiv selected port)).trans
      (congrArg second.atomEquiv ((first.cut_incidence_readers selected).2.1 port))
  portSide_map port :=
    (second.portSide_map (first.cutPortEquiv selected port)).trans
      ((first.cut_incidence_readers selected).2.2.2 port)
  lineOfEdge_map edge := by
    have same : second.sourceIncidentLine
        (second.edgeEquiv (first.cutEdgeEquiv selected edge)).line =
      (first.edgeEquiv (liftCutEdge first selected edge)).line := by
      apply Subtype.ext
      exact second.lineOfEdge_map (first.cutEdgeEquiv selected edge)
    change first.lineSource (second.sourceIncidentLine
      (second.edgeEquiv (first.cutEdgeEquiv selected edge)).line) = _
    rw [same]
    exact first.lineOfEdge_map (liftCutEdge first selected edge)
  serialAt_map_iff atom lower upper := by
    change target.incidence.SerialAt (second.atomEquiv (first.cutAtomEquiv selected atom))
      (second.edgeEquiv (first.cutEdgeEquiv selected lower)).1
      (second.edgeEquiv (first.cutEdgeEquiv selected upper)).1 ↔ _
    rw [second.serialAt_map_iff]
    exact first.serialAt_map_iff
      ⟨atom.1, first.cutAtoms_subset selected atom.2⟩
      (liftCutEdge first selected lower) (liftCutEdge first selected upper)

end
end Boltzmann.Molecule.AtomSubmoleculeRealization
