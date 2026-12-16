module

public import Boltzmann.Molecule.Cutting.ToyCutOperationEmptyLinks

/-!
# Structural conditions on both outputs of a second actual cut

The second operation acts only on the saved first fixed remainder. In
particular, all original empty ends were already assigned to the first free
output, so neither second output has an empty edge. This fact does not
require the original molecule to have no empty edges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- C atom kinds survive both actual cuts, through their existing decoders. -/
theorem toyCutSecondOutput_isCMolecule (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutSecondOutput hdata A B side).IsCMolecule :=
  (data.toyCutOutput hdata A false).toyCutOutput_isCMolecule
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutRemainingSelection hdata A B) side
    (data.toyCutOutput_isCMolecule hdata A false hC)

/-- The first fixed remainder has no empty edge, hence neither second
output has one. The saved first free output is not included here. -/
theorem toyCutSecondOutput_emptyEndEdges (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutSecondOutput hdata A B side).incidence.emptyEndEdges = ∅ :=
  (data.toyCutOutput hdata A false).toyCutOutput_emptyEndEdges
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutRemainingSelection hdata A B) side
    (data.incidence.toyCutOutput_fixed_emptyEndEdges A hdata.emptyEndsHaveNoPorts
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
      (data.toyCutData_wellFormed hdata A))

/-- Every second-output internal link decodes to an original link. -/
theorem toyCutSecondOutput_linkCount (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool)
    (hlinks : data.incidence.linkCount = 0) :
    (data.toyCutSecondOutput hdata A B side).incidence.linkCount = 0 :=
  (data.toyCutOutput hdata A false).toyCutOutput_linkCount
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutRemainingSelection hdata A B) side
    (data.toyCutOutput_linkCount hdata A false hlinks)

end Boltzmann.Molecule.MoleculeData
