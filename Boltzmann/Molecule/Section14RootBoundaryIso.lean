module

public import Boltzmann.Molecule.Section14RootBoundaryGeometry

/-!
# The Section 14 root convention on the original no-link isomorphism classes

Corresponding original root top ends are identified by the original line
and edge maps. The same five carrier maps therefore give an isomorphism
after the paper's boundary convention. The no-initial-link hypothesis is
the actual leading T-family condition; it eliminates its empty link field.
No new representative relation or extra root pointing is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMoleculeIso

noncomputable section

variable {source target : LabeledMolecule}

private theorem original_root_end_map (iso : LabeledMoleculeIso source target)
    (sourceRoot : MoleculeData.HasUniqueRootLabeledOne source)
    (targetRoot : MoleculeData.HasUniqueRootLabeledOne target) :
    iso.dataIso.incidenceIso.edgeEquiv
      (source.wellFormed.lineEndWellFormed.topEndOf (source.section14RootLine sourceRoot)).1 =
    (target.wellFormed.lineEndWellFormed.topEndOf (target.section14RootLine targetRoot)).1 := by
  have mapped := congrArg Subtype.val (iso.dataIso.incidenceIso.topEndOf_map
    source.wellFormed.lineEndWellFormed (source.section14RootLine sourceRoot))
  change (target.wellFormed.lineEndWellFormed.topEndOf
    (iso.dataIso.incidenceIso.lineEquiv (source.section14RootLine sourceRoot))).1 =
      iso.dataIso.incidenceIso.edgeEquiv
        (source.wellFormed.lineEndWellFormed.topEndOf (source.section14RootLine sourceRoot)).1 at mapped
  rw [iso.section14RootLine_map sourceRoot targetRoot] at mapped
  exact mapped.symm

/-- The paper's root boundary convention respects the existing original
root-label isomorphism on the actual no-link leading family. All five
carrier equivalences are kept, rather than chosen again. -/
def section14RootBoundary (iso : LabeledMoleculeIso source target)
    (sourceNoLinks : source.data.incidence.linkCount = 0)
    (sourceRoot : MoleculeData.HasUniqueRootLabeledOne source)
    (targetRoot : MoleculeData.HasUniqueRootLabeledOne target)
    (sourceConnected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source (source.section14RootLine sourceRoot) =
        HardSphere.definition57ExactComponentOfLine source line)
    (targetConnected : ∀ line : target.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine target (target.section14RootLine targetRoot) =
        HardSphere.definition57ExactComponentOfLine target line)
    (sourceHasAtom : Nonempty source.data.incidence.Atom)
    (targetHasAtom : Nonempty target.data.incidence.Atom) :
    LabeledMoleculeIso (source.section14RootBoundary sourceRoot sourceConnected sourceHasAtom)
      (target.section14RootBoundary targetRoot targetConnected targetHasAtom) where
  dataIso :=
    { incidenceIso :=
        { atomEquiv := iso.dataIso.incidenceIso.atomEquiv
          edgeEquiv := iso.dataIso.incidenceIso.edgeEquiv
          portEquiv := iso.dataIso.incidenceIso.portEquiv
          lineEquiv := iso.dataIso.incidenceIso.lineEquiv
          linkEquiv := iso.dataIso.incidenceIso.linkEquiv
          atomKind_map := iso.dataIso.incidenceIso.atomKind_map
          edgeForm_map edge := by
            let originalEdge : source.data.incidence.Edge := edge
            change (if iso.dataIso.incidenceIso.edgeEquiv originalEdge ∈
                ({(target.wellFormed.lineEndWellFormed.topEndOf
                  (target.section14RootLine targetRoot)).1} : Finset target.data.incidence.Edge)
              then EdgeForm.nonemptyEnd .fixed else
                match target.data.incidence.edgeForm (iso.dataIso.incidenceIso.edgeEquiv originalEdge) with
                | .nonemptyEnd _ => .nonemptyEnd .free
                | form => form) =
              (if originalEdge ∈ ({(source.wellFormed.lineEndWellFormed.topEndOf
                (source.section14RootLine sourceRoot)).1} : Finset source.data.incidence.Edge)
              then EdgeForm.nonemptyEnd .fixed else
                match source.data.incidence.edgeForm originalEdge with
                | .nonemptyEnd _ => .nonemptyEnd .free
                | form => form)
            have rootMap := original_root_end_map iso sourceRoot targetRoot
            simp only [Finset.mem_singleton, ← rootMap,
              iso.dataIso.incidenceIso.edgeEquiv.injective.eq_iff,
              iso.dataIso.incidenceIso.edgeForm_map]
          portEdge_map := iso.dataIso.incidenceIso.portEdge_map
          portAtom_map := iso.dataIso.incidenceIso.portAtom_map
          portSide_map := iso.dataIso.incidenceIso.portSide_map
          lineOfEdge_map := iso.dataIso.incidenceIso.lineOfEdge_map }
      bounds_eq := iso.dataIso.bounds_eq
      atomLayer_map := iso.dataIso.atomLayer_map
      startLayer_map := iso.dataIso.startLayer_map
      finishLayer_map := iso.dataIso.finishLayer_map
      linkEnds_map link := by
        have empty : Fintype.card source.data.incidence.Link = 0 := by
          simpa only [Identity.card] using sourceNoLinks
        letI : IsEmpty source.data.incidence.Link := Fintype.card_eq_zero_iff.mp empty
        exact isEmptyElim (α := source.data.incidence.Link) link }
  rootLabel_map := iso.rootLabel_map

end

end Boltzmann.Molecule.LabeledMoleculeIso
