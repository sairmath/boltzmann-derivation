module

public import Boltzmann.Molecule.Section14RootedRigidity
public import Boltzmann.Molecule.Cutting.SegmentLinear

/-!
# Proposition 14.2: unique original line and port transport

The existing root-fixed complete-component propagation fixes every line.
Together with the proved atom rigidity and original same-atom/side/line
port uniqueness, it fixes every port. Hence changing the chosen original
root-label isomorphism cannot change ordered branch transport. No rigidity
or equality of carrier maps is supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMoleculeIso

/-- Every original line is fixed by a rooted connected automorphism. -/
theorem section14_rooted_line_fixed {M : LabeledMolecule}
    (iso : LabeledMoleculeIso M M) (root : M.data.incidence.Line)
    (isRoot : M.data.layers.IsRootLine root)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M root =
        HardSphere.definition57ExactComponentOfLine M line)
    (line : M.data.incidence.Line) : iso.dataIso.incidenceIso.lineEquiv line = line :=
  HardSphere.fixedLineActionPropagatesAcrossExactComponent M iso.dataIso root line
    (M.labels.injective (iso.rootLabel_map root isRoot)) (connected line)

/-- Actual original ports are fixed, including their serial branch order. -/
theorem section14_rooted_port_fixed {M : LabeledMolecule}
    (iso : LabeledMoleculeIso M M) (root : M.data.incidence.Line)
    (isRoot : M.data.layers.IsRootLine root)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M root =
        HardSphere.definition57ExactComponentOfLine M line)
    (port : M.data.incidence.Port) : iso.dataIso.incidenceIso.portEquiv port = port := by
  apply M.data.incidence.port_eq_of_same_atom_side_line
    M.wellFormed.linePathWellFormed M.wellFormed.parentAcyclic
  · rw [iso.dataIso.incidenceIso.portAtom_map,
      iso.section14_rooted_atom_fixed root isRoot connected]
  · exact iso.dataIso.incidenceIso.portSide_map port
  · rw [iso.dataIso.incidenceIso.portEdge_map, iso.dataIso.incidenceIso.lineOfEdge_map,
      iso.section14_rooted_line_fixed root isRoot connected]

/-- The literal line transport is independent of the chosen isomorphism. -/
theorem section14_lineEquiv_independent_of_iso {source target : LabeledMolecule}
    (first second : LabeledMoleculeIso source target) (root : source.data.incidence.Line)
    (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (line : source.data.incidence.Line) :
    first.dataIso.incidenceIso.lineEquiv line = second.dataIso.incidenceIso.lineEquiv line := by
  have fixed := (first.trans second.symm).section14_rooted_line_fixed root isRoot connected line
  change second.dataIso.incidenceIso.lineEquiv.symm (first.dataIso.incidenceIso.lineEquiv line) = line
    at fixed
  apply second.dataIso.incidenceIso.lineEquiv.symm.injective
  exact fixed.trans (second.dataIso.incidenceIso.lineEquiv.symm_apply_apply line).symm

/-- The literal port transport is independent of the chosen isomorphism. -/
theorem section14_portEquiv_independent_of_iso {source target : LabeledMolecule}
    (first second : LabeledMoleculeIso source target) (root : source.data.incidence.Line)
    (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (port : source.data.incidence.Port) :
    first.dataIso.incidenceIso.portEquiv port = second.dataIso.incidenceIso.portEquiv port := by
  have fixed := (first.trans second.symm).section14_rooted_port_fixed root isRoot connected port
  change second.dataIso.incidenceIso.portEquiv.symm (first.dataIso.incidenceIso.portEquiv port) = port
    at fixed
  apply second.dataIso.incidenceIso.portEquiv.symm.injective
  exact fixed.trans (second.dataIso.incidenceIso.portEquiv.symm_apply_apply port).symm

end Boltzmann.Molecule.LabeledMoleculeIso
