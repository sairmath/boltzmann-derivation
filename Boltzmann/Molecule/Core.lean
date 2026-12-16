module

public import Boltzmann.Molecule.Classification
public import Boltzmann.Molecule.InitialLink
public import Boltzmann.Molecule.LinePath

/-!
# Implemented molecule core

This file assembles the currently implemented data and well-formedness slices
of paper Definition 3.1. The dependent data structure stores finite incidence
data, layer assignments on that incidence carrier, and unordered initial-link
data on the same carrier. Its certificate only combines requirements already
stated in the source-facing component modules.

In particular, edge arities are not stored again: bond and end arities follow
from the particle-line path certificate. Lifespan ordering remains conditional
on a line containing an atom, so no additional ordering is imposed on an empty
one-edge particle line.

Definition 3.1(4)'s ov-segments and their maximal partition are deliberately
not stored as additional data. `OvSegment.lean` derives them from the
certified particle-line paths and overlap-atom kinds, including exact maximal
path/class equivalence. Thus the certificate below contains the complete
well-formedness inputs needed for the implemented Definition 3.1 core without
duplicating a derived partition.
-/

@[expose] public section

namespace Boltzmann.Molecule

/-- The mutually dependent data of the implemented layered molecule core.

Well-formedness is deliberately separate. Thus this structure does not by
itself assert path, valence, acyclicity, layer-compatibility, or initial-link
conditions.
-/
structure MoleculeData where
  incidence : RawIncidence
  layers : LayerData incidence
  links : InitialLinkData incidence

namespace MoleculeData

/-- Definition 3.2, transported without change to bundled molecule data. -/
abbrev IsFull (data : MoleculeData) : Prop :=
  data.incidence.IsFull

/-- Definition 3.12, transported without change to bundled molecule data. -/
abbrev IsCMolecule (data : MoleculeData) : Prop :=
  data.incidence.IsCMolecule

/-- The combined well-formedness certificate for the implemented clauses of
Definition 3.1.

`linePathWellFormed` already supplies the bond orientation, bond arity,
nonempty-end arity, empty-end arity, unique line ends, and exact oriented path
fiber. Only the two atom-valence clauses are added here before deriving the
complete incidence arity certificate.

No ov-segment partition field is added: the partition is a theorem derived
from `linePathWellFormed` and the stored atom kinds.
-/
structure WellFormed (data : MoleculeData) : Prop where
  linePathWellFormed : data.incidence.LinePathWellFormed
  atomsHaveTwoTopPorts : data.incidence.AtomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts : data.incidence.AtomsHaveTwoBottomPorts
  parentAcyclic : data.incidence.ParentAcyclic
  layerWellFormed : data.layers.WellFormed
  initialLinkWellFormed : data.links.WellFormed data.layers

/-- The oriented-bond certificate supplied by the bundled line paths. -/
theorem WellFormed.bondOrientation {data : MoleculeData}
    (h : data.WellFormed) : data.incidence.BondOrientationWellFormed :=
  h.linePathWellFormed.bondOrientation

/-- Every bundled bond has the two ports derived from its orientation. -/
theorem WellFormed.bondsHaveTwoPorts {data : MoleculeData}
    (h : data.WellFormed) : data.incidence.BondsHaveTwoPorts :=
  h.bondOrientation.bondsHaveTwoPorts

/-- The nonempty-end arity projection from the line-path certificate. -/
theorem WellFormed.nonemptyEndsHaveOnePort {data : MoleculeData}
    (h : data.WellFormed) : data.incidence.NonemptyEndsHaveOnePort :=
  h.linePathWellFormed.nonemptyEndArity

/-- The empty-end arity projection from the line-path certificate. -/
theorem WellFormed.emptyEndsHaveNoPorts {data : MoleculeData}
    (h : data.WellFormed) : data.incidence.EmptyEndsHaveNoPorts :=
  h.linePathWellFormed.emptyEndArity

/-- The unique bottom/top end certificate supplied by the line paths. -/
theorem WellFormed.lineEndWellFormed {data : MoleculeData}
    (h : data.WellFormed) : data.incidence.LineEndWellFormed :=
  h.linePathWellFormed.lineEnds

/-- Every line in a bundled molecule has its exact oriented path fiber. -/
theorem WellFormed.formsOrientedLinePath {data : MoleculeData}
    (h : data.WellFormed) (line : data.incidence.Line) :
    data.incidence.FormsOrientedLinePath h.lineEndWellFormed line :=
  h.linePathWellFormed.formsPath line

/-- The complete raw-incidence arity certificate is derived without storing
any edge-arity requirement twice. -/
theorem WellFormed.arityWellFormed {data : MoleculeData}
    (h : data.WellFormed) : data.incidence.ArityWellFormed :=
  ⟨h.bondsHaveTwoPorts, h.nonemptyEndsHaveOnePort,
    h.emptyEndsHaveNoPorts, h.atomsHaveTwoTopPorts,
    h.atomsHaveTwoBottomPorts⟩

/-- Parent layers are non-increasing toward children. -/
theorem WellFormed.parentLayersMonotone {data : MoleculeData}
    (h : data.WellFormed) : data.layers.ParentLayersMonotone :=
  h.layerWellFormed.parentLayersMonotone

/-- Every atom on a line lies in that line's printed lifespan. -/
theorem WellFormed.atomsWithinLifespans {data : MoleculeData}
    (h : data.WellFormed) : data.layers.AtomsWithinLifespans :=
  h.layerWellFormed.atomsWithinLifespans

/-- Atom-bearing lines have ordered lifespan endpoints. This derived statement
places no condition on a one-edge empty particle line. -/
theorem WellFormed.hasOrderedLifespans {data : MoleculeData}
    (h : data.WellFormed) : data.layers.HasOrderedLifespans :=
  h.layerWellFormed.hasOrderedLifespans

/-- The unordered initial-link endpoint presentation is extensional. -/
theorem WellFormed.linkEnds_injective {data : MoleculeData}
    (h : data.WellFormed) : Function.Injective data.links.linkEnds :=
  h.initialLinkWellFormed.linkEnds_injective

/-- Every initial link has both endpoints at physical start layer `1`. -/
theorem WellFormed.linkStartsAtOne {data : MoleculeData}
    (h : data.WellFormed) (link : data.incidence.Link) :
    data.links.LinkStartsAtOne data.layers link :=
  h.initialLinkWellFormed.endpoints_start_at_one link

/-- The lowest layer is `1` whenever an initial-link identity is present. -/
theorem WellFormed.ellLo_eq_one_of_link {data : MoleculeData}
    (h : data.WellFormed) (link : data.incidence.Link) :
    data.layers.bounds.ellLo = 1 :=
  h.initialLinkWellFormed.ellLo_eq_one link

end MoleculeData

end Boltzmann.Molecule
