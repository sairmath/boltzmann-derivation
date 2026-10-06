module

public import Boltzmann.Molecule.Section15ComponentBoundary
public import Boltzmann.Molecule.ComponentRestrictionPrecedes
public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.HardSphere.Section15MolecularCollisionBound

/-!
# Component convexity transported to the original ambient history

Source: Proposition 15.2 and the actual component in (5.96).
Complete component restriction retains every intermediate parent-path
atom. Hence its original line-convex atom set remains line-convex when
decoded into the ambient molecule, even with all other components present.
This allows the existing collision bound to be applied on the original
certified E trajectory, without inventing a projected E certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization
noncomputable section
open Classical
open Boltzmann.HardSphere.Section15
variable {source target : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}
  (R : ComponentRestrictionRealization source target components)

/-- A line through a retained atom is itself a retained original line. -/
theorem section15Component_line_retained
    (atom : ComponentRestrictionAtom source components) {line : source.incidence.Line}
    (onLine : source.incidence.AtomOnLine atom.1 line) :
    line ∈ source.linesInMoleculeComponents R.sourceWellFormed.lineEndWellFormed components := by
  obtain ⟨port, atAtom, owner⟩ := onLine
  have incident : source.incidence.EdgeAtAtomOnSide atom.1
      (source.incidence.portSide port) (source.incidence.portEdge port) :=
    (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, atAtom, rfl, rfl⟩
  let edge : ComponentRestrictionEdge source components :=
    ⟨source.incidence.portEdge port, R.edge_mem_of_atom_mem atom.2 incident⟩
  have member := (edge.line R.sourceWellFormed).2
  change source.incidence.lineOfEdge (source.incidence.portEdge port) ∈ _ at member
  rwa [owner] at member

/-- Exact source convexity includes ambient intermediate atoms: their
retention follows from the actual parent path, not an extra assumption. -/
theorem section15ComponentSourceAtoms_lineConvex (A : Finset target.incidence.Atom)
    (convex : AtomLineConvex target.incidence A) :
    AtomLineConvex source.incidence (R.section15ComponentSourceAtoms A) := by
  intro first middle last line firstIn lastIn firstOn middleOn lastOn before after
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp firstIn
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp lastIn
  have retainedMiddle := (R.atom_mem_iff_of_precedes before).mp (R.atomEquiv.symm a).2
  let mid : ComponentRestrictionAtom source components := ⟨middle, retainedMiddle⟩
  let retainedLine : ComponentRestrictionLine source R.sourceWellFormed.lineEndWellFormed components :=
    ⟨line, R.section15Component_line_retained (R.atomEquiv.symm a) firstOn⟩
  have firstOnTarget : target.incidence.AtomOnLine a (R.lineEquiv retainedLine) := by
    simpa only [Equiv.apply_symm_apply] using
      (R.atomOnLine_iff (R.atomEquiv.symm a) retainedLine).mpr firstOn
  have middleOnTarget := (R.atomOnLine_iff mid retainedLine).mpr middleOn
  have lastOnTarget : target.incidence.AtomOnLine b (R.lineEquiv retainedLine) := by
    simpa only [Equiv.apply_symm_apply] using
      (R.atomOnLine_iff (R.atomEquiv.symm b) retainedLine).mpr lastOn
  have beforeTarget : target.incidence.Precedes a (R.atomEquiv mid) := by
    simpa only [Equiv.apply_symm_apply] using
      (R.precedes_iff (R.atomEquiv.symm a) mid).mpr before
  have afterTarget : target.incidence.Precedes (R.atomEquiv mid) b := by
    simpa only [Equiv.apply_symm_apply] using
      (R.precedes_iff mid (R.atomEquiv.symm b)).mpr after
  have selected := convex ha hb firstOnTarget middleOnTarget lastOnTarget beforeTarget afterTarget
  refine Finset.mem_map.mpr ⟨R.atomEquiv mid, selected, ?_⟩
  simp only [section15ComponentAtomEmbedding, Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply, mid]

end
end Boltzmann.Molecule.ComponentRestrictionRealization
