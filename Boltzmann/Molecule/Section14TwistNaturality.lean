module

public import Boltzmann.Molecule.Section14Twist
public import Boltzmann.Molecule.Definition320

/-!
# Proposition 14.2: twist corresponding original atoms under isomorphism

Changing corresponding atoms preserves the original exact incidence,
layer/link and root-label isomorphisms. A labeled twisted representative
is constructed with its full well-formedness proof and unchanged labels.
Thus the operation at an identified atom respects representative changes.

This is not a proof that an arbitrary choice of a highest atom is invariant
under isomorphism. Selecting that atom on the original unpointed quotient,
preserving the required tree-family predicate and cancelling the original
class sum remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidenceIso

/-- The same five original carrier equivalences identify molecules twisted
at corresponding atoms. No target isomorphism is assumed. -/
def section14TwistAt {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (current : source.Atom) :
    RawIncidenceIso (source.section14TwistAt current)
      (target.section14TwistAt (iso.atomEquiv current)) where
  atomEquiv := iso.atomEquiv
  edgeEquiv := iso.edgeEquiv
  portEquiv := iso.portEquiv
  lineEquiv := iso.lineEquiv
  linkEquiv := iso.linkEquiv
  atomKind_map atom := by
    change (if iso.atomEquiv atom = iso.atomEquiv current then _ else _) =
      (if atom = current then _ else _)
    simp only [iso.atomEquiv.injective.eq_iff, iso.atomKind_map]
  edgeForm_map := iso.edgeForm_map
  portEdge_map := iso.portEdge_map
  portAtom_map := iso.portAtom_map
  portSide_map := iso.portSide_map
  lineOfEdge_map := iso.lineOfEdge_map

end RawIncidenceIso

namespace MoleculeDataIso

/-- Exact layer and initial-link identifications survive the corresponding
C/O changes; their original coordinate maps are kept literally. -/
def section14TwistAt {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (current : source.incidence.Atom) :
    MoleculeDataIso (source.section14TwistAt current)
      (target.section14TwistAt (iso.incidenceIso.atomEquiv current)) where
  incidenceIso := iso.incidenceIso.section14TwistAt current
  bounds_eq := iso.bounds_eq
  atomLayer_map := iso.atomLayer_map
  startLayer_map := iso.startLayer_map
  finishLayer_map := iso.finishLayer_map
  linkEnds_map := iso.linkEnds_map

end MoleculeDataIso

namespace LabeledMolecule

/-- The actual labeled twisted molecule, with the original labels and the
well-formedness certificate constructed by the structural twist theorem. -/
def section14TwistAt (M : LabeledMolecule) (current : M.data.incidence.Atom) :
    LabeledMolecule where
  data := M.data.section14TwistAt current
  wellFormed := M.data.section14TwistAt_wellFormed M.wellFormed current
  labels := ⟨M.labels.toEmbedding⟩

end LabeledMolecule

namespace LabeledMoleculeIso

/-- The original Definition 3.3 root-label isomorphism is retained when
the identified atoms are twisted. Nonroot labels need not be identified. -/
def section14TwistAt {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) (current : source.data.incidence.Atom) :
    LabeledMoleculeIso (source.section14TwistAt current)
      (target.section14TwistAt (iso.dataIso.incidenceIso.atomEquiv current)) where
  dataIso := iso.dataIso.section14TwistAt current
  rootLabel_map := iso.rootLabel_map

end LabeledMoleculeIso

end Boltzmann.Molecule
