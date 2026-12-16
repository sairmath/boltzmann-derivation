module

public import Boltzmann.Molecule.ActualODeletionPrefixReaders
public import Boltzmann.Molecule.OCreationDeletedClusters
public import Boltzmann.Molecule.Cutting.Remark105

/-!
# Actual O-deletion preserves the original NoTwo property

The retained atom embedding is literal and injective. Every target
incident edge lifts at that same retained atom, and the actual edge
quotient preserves and reflects the original maximal ov-segment relation.
Thus an original pair of intersecting segments reflects every possible
target violation. Induct along the same actual prefix, with no assumption
that the current molecule is all-C or already NoTwo.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem segment_atom_reflect
    {source target : MoleculeData} (deletion : ODeletion source target)
    (edge : source.incidence.Edge) (atom : target.incidence.Atom)
    (member : atom ∈ target.incidence.segmentAtoms (deletion.edgeMap edge)) :
    (deletion.atomEquiv.symm atom).val ∈ source.incidence.segmentAtoms edge := by
  obtain ⟨port, owner, same⟩ := (target.incidence.mem_segmentAtoms _ atom).mp member
  have incident : target.incidence.EdgeAtAtomOnSide atom (target.incidence.portSide port)
      (target.incidence.portEdge port) :=
    (target.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, owner, rfl, rfl⟩
  obtain ⟨lift, liftIncident, lifted⟩ := deletion.exists_edgeAtAtomOnSide_of_target
    atom (target.incidence.portSide port) (target.incidence.portEdge port) incident
  have originalSame : source.incidence.SameMaximalOvSegment edge lift := by
    apply (deletion.sameMaximalOvSegment_map_iff edge lift).mp
    rwa [lifted]
  obtain ⟨originalPort, originalOwner, _, originalEdge⟩ :=
    (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp liftIncident
  exact (source.incidence.mem_segmentAtoms _ _).mpr
    ⟨originalPort, originalOwner, originalEdge ▸ originalSame⟩

/-- One actual O surgery preserves NoTwo on the original maximal segment
carriers, including replacement edges and retained O atoms. -/
theorem q1218_actual_oDeletion_noTwo
    {source target : MoleculeData} (deletion : ODeletion source target)
    (noTwo : source.incidence.NoTwoOvSegments) : target.incidence.NoTwoOvSegments := by
  intro a b different e f aE bE aF bF
  obtain ⟨first, rfl⟩ := deletion.edgeMap_surjective e
  obtain ⟨second, rfl⟩ := deletion.edgeMap_surjective f
  have retainedDifferent : (deletion.atomEquiv.symm a).val ≠ (deletion.atomEquiv.symm b).val := by
    intro same
    exact different (deletion.atomEquiv.symm.injective (Subtype.ext same))
  have originalSame := noTwo _ _ retainedDifferent first second
    (segment_atom_reflect deletion first a aE) (segment_atom_reflect deletion first b bE)
    (segment_atom_reflect deletion second a aF) (segment_atom_reflect deletion second b bF)
  exact (deletion.sameMaximalOvSegment_map_iff first second).mpr originalSame

/-- The SAME actual prefix preserves the original NoTwo property without
a current-state NoTwo certificate or a change of particle/segment identity. -/
theorem q1218_actual_prefix_noTwo
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (noTwo : source.incidence.NoTwoOvSegments) : target.incidence.NoTwoOvSegments := by
  induction trace with
  | done _ _ => exact noTwo
  | step first rest ih => exact ih (q1218_actual_oDeletion_noTwo first noTwo)

end Boltzmann.HardSphere
