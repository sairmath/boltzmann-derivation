module

public import Boltzmann.Molecule.LayerCutRawLineAlternatives
public import Boltzmann.Molecule.LinePathFromTraversalAlternatives

/-!
# Global line-path well-formedness of the actual temporal raw incidence

The constructed finite-named temporal incidence has the original complete
LinePathWellFormed certificate for every actual line. Both empty and
nonempty alternatives, exact unique ends, complete traversal ownership
fibers, edge and atom nodup, edge arities and bond orientation are proved
from the source molecule. No target certificate remains a hypothesis.

The original physical layer and arbitrary initial-link count are retained.
This closes the raw line-path dependency, not the still separate temporal
LayerData, InitialLinkData, or a full well-formed target MoleculeData.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- The actual temporal raw incidence has the complete original global
line-path certificate, with no assumed target end or path certificate. -/
theorem layerCutRawIncidence_linePathWellFormed (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).LinePathWellFormed :=
  (data.layerCutRawIncidence h layer linkCount).linePathWellFormed_of_traversalAlternatives
    (data.layerCutRawIncidence_bondOrientationWellFormed h layer linkCount)
    (data.layerCutRawIncidence_nonemptyEndsHaveOnePort h layer linkCount)
    (data.layerCutRawIncidence_emptyEndsHaveNoPorts h layer linkCount)
    (data.layerCutRawIncidence_traversalAlternatives h layer linkCount)

/-- Both complete end fibers of every actual temporal raw line have
cardinality one, extracted from the proved full raw line-path certificate. -/
theorem layerCutRawIncidence_lineEndWellFormed (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).LineEndWellFormed :=
  (data.layerCutRawIncidence_linePathWellFormed h layer linkCount).lineEnds

end Boltzmann.Molecule.MoleculeData
