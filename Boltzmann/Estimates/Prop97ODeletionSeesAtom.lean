module

public import Boltzmann.Molecule.OCreationDeletedClusters
public import Boltzmann.Molecule.Cutting.SegmentLinear

/-!
# Directed port visibility through one actual O deletion

The port and the visible atom use the literal retained carriers of the same
certified surgery. A deleted serial step contracts to equality; a retained
step keeps its direction. For reflection, directed comparability and target
acyclicity reduce the only ambiguous case to an actual splice fiber, where
the retained top/bottom incidences force its original order.

This is the geometric predecessor of the whole-pair and after-fixing port
readbacks used by Reduction 1. It does not replace deletion by a fixed cut
of the source's retained atom set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

private theorem sees_serial_step_map
    {source target : MoleculeData} (deletion : ODeletion source target)
    {lower upper : source.incidence.Edge}
    (step : source.incidence.OSerialNext lower upper) :
    Relation.ReflTransGen target.incidence.OSerialNext
      (deletion.edgeMap lower) (deletion.edgeMap upper) := by
  obtain ⟨atom, kind, serial⟩ := step
  by_cases atSite : atom = deletion.site.atom
  · subst atom
    rcases (deletion.site.bottom_edges lower).mp serial.1 with first | second
    · have upperEq := (source.incidence.serialAt_unique_of_same_line
        deletion.sourceWellFormed.linePathWellFormed deletion.site.first.serial serial
        (congrArg source.incidence.lineOfEdge first.symm)).2
      rw [first, ← upperEq, deletion.edgeMap_first_lower, deletion.edgeMap_first_upper]
    · have upperEq := (source.incidence.serialAt_unique_of_same_line
        deletion.sourceWellFormed.linePathWellFormed deletion.site.second.serial serial
        (congrArg source.incidence.lineOfEdge second.symm)).2
      rw [second, ← upperEq, deletion.edgeMap_second_lower, deletion.edgeMap_second_upper]
  · exact Relation.ReflTransGen.single
      ⟨deletion.atomEquiv ⟨atom, atSite⟩,
        (deletion.atomKind_map ⟨atom, atSite⟩).trans kind,
        deletion.serialAt_map atom atSite serial⟩

private theorem sees_serial_path_map
    {source target : MoleculeData} (deletion : ODeletion source target)
    {lower upper : source.incidence.Edge}
    (path : Relation.ReflTransGen source.incidence.OSerialNext lower upper) :
    Relation.ReflTransGen target.incidence.OSerialNext
      (deletion.edgeMap lower) (deletion.edgeMap upper) := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.trans (sees_serial_step_map deletion step)

private theorem sees_serial_path_antisymm
    {M : RawIncidence} (path : M.LinePathWellFormed) {first last : M.Edge}
    (forward : Relation.ReflTransGen M.OSerialNext first last)
    (backward : Relation.ReflTransGen M.OSerialNext last first) : first = last := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp forward with equal | forward
  · exact equal.symm
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp backward with equal | backward
  · exact equal
  exact False.elim (OvSegment.LinePathWellFormed.oSerialNext_transGen_irrefl
    path first (forward.trans backward))

private theorem sees_anchored_serial_path_reflection
    {source target : MoleculeData} (deletion : ODeletion source target)
    (lowerAtom upperAtom : RetainedODeletionAtom deletion.site)
    {lower upper : source.incidence.Edge}
    (top : source.incidence.EdgeAtAtomOnSide lowerAtom.val .top lower)
    (bottom : source.incidence.EdgeAtAtomOnSide upperAtom.val .bottom upper)
    (nativePath : Relation.ReflTransGen target.incidence.OSerialNext
      (deletion.edgeMap lower) (deletion.edgeMap upper)) :
    Relation.ReflTransGen source.incidence.OSerialNext lower upper := by
  have same : source.incidence.SameMaximalOvSegment lower upper :=
    (deletion.sameMaximalOvSegment_map_iff lower upper).mp
      (Relation.ReflTransGen.mono (fun _ _ step => Or.inl step) _ _ nativePath)
  rcases source.incidence.reflTransGen_oSerialNext_total
      deletion.sourceWellFormed.linePathWellFormed same with forward | backward
  · exact forward
  have mapsEqual : deletion.edgeMap upper = deletion.edgeMap lower :=
    (sees_serial_path_antisymm deletion.targetWellFormed.linePathWellFormed
      nativePath (sees_serial_path_map deletion backward)).symm
  have strandPath (strand : OStrandAt source.incidence deletion.site.atom)
      (upperMember : upper ∈ strand.edges) (lowerMember : lower ∈ strand.edges) :
      Relation.ReflTransGen source.incidence.OSerialNext lower upper := by
    have upperCases : upper = strand.lower ∨ upper = strand.upper := by
      simpa only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton] using upperMember
    have lowerCases : lower = strand.lower ∨ lower = strand.upper := by
      simpa only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton] using lowerMember
    have upperEq : upper = strand.upper := by
      rcases upperCases with equal | equal
      · exfalso
        exact upperAtom.property
          (deletion.sourceWellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
            bottom (by simpa only [equal] using strand.serial.1))
      · exact equal
    have lowerEq : lower = strand.lower := by
      rcases lowerCases with equal | equal
      · exact equal
      · exfalso
        exact lowerAtom.property
          (deletion.sourceWellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
            top (by simpa only [equal] using strand.serial.2.1))
    rw [lowerEq, upperEq]
    exact Relation.ReflTransGen.single (strand.oSerialNext deletion.site.isO)
  rcases (deletion.edgeMap_eq_iff upper lower).mp mapsEqual with equal | first | second
  · rw [equal]
  · exact strandPath deletion.site.first first.1 first.2
  · exact strandPath deletion.site.second second.1 second.2

/-- One actual O deletion preserves and reflects directed visibility from
the specified retained port to the specified retained atom. Both sides use
the same strand, including a path through the contracted deletion site. -/
theorem q97_oDeletion_seesAtom_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (port : RetainedODeletionPort deletion.site)
    (atom : RetainedODeletionAtom deletion.site) :
    target.incidence.SeesAtom (deletion.portEquiv port) (deletion.atomEquiv atom) ↔
      source.incidence.SeesAtom port.val atom.val := by
  constructor
  · rintro (⟨side, lower, top, path⟩ | ⟨side, upper, bottom, path⟩)
    · have originalSide : source.incidence.portSide port.val = .bottom :=
        (deletion.portSide_map port).symm.trans side
      obtain ⟨lowerLift, originalTop, lowerMap⟩ :=
        deletion.exists_edgeAtAtomOnSide_of_target
          (deletion.atomEquiv atom) .top lower top
      have topLift : source.incidence.EdgeAtAtomOnSide atom.val .top lowerLift := by
        simpa only [Equiv.symm_apply_apply] using originalTop
      have bottomLift : source.incidence.EdgeAtAtomOnSide
          (source.incidence.portAtom port.val) .bottom (source.incidence.portEdge port.val) :=
        (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨port.val, rfl, originalSide, rfl⟩
      rw [← lowerMap, deletion.portEdge_map] at path
      exact Or.inl ⟨originalSide, lowerLift, topLift,
        sees_anchored_serial_path_reflection deletion atom
          ⟨source.incidence.portAtom port.val, port.property⟩ topLift bottomLift path⟩
    · have originalSide : source.incidence.portSide port.val = .top :=
        (deletion.portSide_map port).symm.trans side
      obtain ⟨upperLift, originalBottom, upperMap⟩ :=
        deletion.exists_edgeAtAtomOnSide_of_target
          (deletion.atomEquiv atom) .bottom upper bottom
      have bottomLift : source.incidence.EdgeAtAtomOnSide atom.val .bottom upperLift := by
        simpa only [Equiv.symm_apply_apply] using originalBottom
      have topLift : source.incidence.EdgeAtAtomOnSide
          (source.incidence.portAtom port.val) .top (source.incidence.portEdge port.val) :=
        (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨port.val, rfl, originalSide, rfl⟩
      rw [← upperMap, deletion.portEdge_map] at path
      exact Or.inr ⟨originalSide, upperLift, bottomLift,
        sees_anchored_serial_path_reflection deletion
          ⟨source.incidence.portAtom port.val, port.property⟩ atom topLift bottomLift path⟩
  · rintro (⟨side, lower, top, path⟩ | ⟨side, upper, bottom, path⟩)
    · refine Or.inl ⟨(deletion.portSide_map port).trans side,
        deletion.edgeMap lower, deletion.edgeAtAtomOnSide_map atom.val atom.property top, ?_⟩
      rw [deletion.portEdge_map]
      exact sees_serial_path_map deletion path
    · refine Or.inr ⟨(deletion.portSide_map port).trans side,
        deletion.edgeMap upper, deletion.edgeAtAtomOnSide_map atom.val atom.property bottom, ?_⟩
      rw [deletion.portEdge_map]
      exact sees_serial_path_map deletion path

end
end Boltzmann.HardSphere
