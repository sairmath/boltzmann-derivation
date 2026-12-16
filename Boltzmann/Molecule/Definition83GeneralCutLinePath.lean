module

public import Boltzmann.Molecule.Definition83GeneralCutParent
public import Boltzmann.Molecule.Definition83GeneralCutSerial
public import Boltzmann.Molecule.Cutting.ToyCutLinePath

/-!
# Actual serial-component paths for the general cut

The raw general cut has derived local edge arities, actual serial pairing
and original-path-reflected acyclicity. Its actual connected serial-edge
components therefore carry complete oriented paths. This constructs the
line-path certificate, instead of postulating it or keeping disconnected
old ownership fibers as if they were paths. Original empty edges survive.

Atom valence is inherited from the same original ports. Layer/link data,
free/fixed component partition, prescribed
phase assignment and integral operators remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutLinePath

open GeneralCutRaw GeneralCutArity GeneralCutSerial GeneralCutParent

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- Exact general-cut incidence with actual connected serial-component lines. -/
abbrev generalCutIncidence : RawIncidence :=
  (generalCutRaw hpath hacyclic selection).toyCutReline

/-- All local fields are supplied by proved actual-construction theorems;
no output path, arity, pairing or acyclicity certificate is assumed. -/
theorem generalCutIncidence_linePathWellFormed :
    (generalCutIncidence hpath hacyclic selection).LinePathWellFormed :=
  (generalCutRaw hpath hacyclic selection).toyCutReline_linePathWellFormed
    (generalCutRaw_bondOrientation hpath hacyclic selection)
    (generalCutRaw_nonemptyEndArity hpath hacyclic selection)
    (generalCutRaw_emptyEndArity hpath hacyclic selection)
    (generalCutRaw_parentAcyclic hpath hacyclic selection)
    (generalCutRaw_bottomSerial hpath hacyclic selection)
    (generalCutRaw_topSerial hpath hacyclic selection)
    (generalCutRaw_serialUnique hpath hacyclic selection)

/-- Relining changes no new parent bond and therefore preserves the proved
output acyclicity, including bonds joining nonadjacent selected atoms. -/
theorem generalCutIncidence_parentAcyclic :
    (generalCutIncidence hpath hacyclic selection).ParentAcyclic :=
  generalCutRaw_parentAcyclic hpath hacyclic selection

/-- All actual top ports and their original atom identities remain literal. -/
theorem generalCutIncidence_atomsHaveTwoTopPorts (valence : M.AtomsHaveTwoTopPorts) :
    (generalCutIncidence hpath hacyclic selection).AtomsHaveTwoTopPorts := valence

/-- All actual bottom ports and their original atom identities remain literal. -/
theorem generalCutIncidence_atomsHaveTwoBottomPorts (valence : M.AtomsHaveTwoBottomPorts) :
    (generalCutIncidence hpath hacyclic selection).AtomsHaveTwoBottomPorts := valence

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutLinePath
