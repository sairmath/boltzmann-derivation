module

public import Boltzmann.Molecule.Cutting.ToyCutLinkActual
public import Boltzmann.Molecule.Cutting.ToyCutRawForms
public import Boltzmann.Molecule.Cutting.ToyCutVariables

/-!
# Complete well-formed molecules for actual C-atom cutting

The complete output retains the original atoms, ports and global initial
links; crossing bonds become two end identities. Its lines are the actual
serial components, and their endpoint layers are the proved inherited/new
boundary assignments. This packages the construction and its proofs without
assuming any output well-formedness. Its Definition 8.3 interpretation is
established on C-molecules by the pointwise free/fixed form theorems.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- The complete output data of one actual cut, on the new serial lines. -/
noncomputable abbrev toyCutData (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) : MoleculeData where
  incidence := data.incidence.toyCutIncidence A
  layers := data.toyCutLayers hdata A
  links := data.toyCutLinks hdata A

/-- Every field of the complete output molecule certificate follows from
the input certificate and the constructed carriers. -/
theorem toyCutData_wellFormed (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) : (data.toyCutData hdata A).WellFormed where
  linePathWellFormed := data.incidence.toyCutIncidence_linePathWellFormed A
    hdata.linePathWellFormed hdata.parentAcyclic
  atomsHaveTwoTopPorts := hdata.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts := hdata.atomsHaveTwoBottomPorts
  parentAcyclic := data.incidence.toyCutIncidence_parentAcyclic A hdata.parentAcyclic
  layerWellFormed := data.toyCutLayers_wellFormed hdata A
  initialLinkWellFormed := data.toyCutLinks_wellFormed hdata A

theorem toyCutData_isCMolecule (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (hC : data.IsCMolecule) :
    (data.toyCutData hdata A).IsCMolecule := hC

/-- The entire first output is the input to this second transformation. All
original atom and port identities remain literal, with no carrier coercion
chosen from a cardinality equality. This is not yet the residual-only Toy
composition: that composition keeps the first free output aside, including
its empty ends, and cuts only the first fixed output. -/
noncomputable abbrev toyCutTwiceData (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) : MoleculeData :=
  (data.toyCutData hdata A).toyCutData (data.toyCutData_wellFormed hdata A) B

/-- Two transformations of the entire output produce a well-formed molecule,
including the second generation of serial components and retained links. -/
theorem toyCutTwiceData_wellFormed (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) : (data.toyCutTwiceData hdata A B).WellFormed :=
  (data.toyCutData hdata A).toyCutData_wellFormed (data.toyCutData_wellFormed hdata A) B

/-- Neither stage changes an original atom's layer. -/
theorem toyCutTwiceData_atomLayer (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (a : data.incidence.Atom) :
    (data.toyCutTwiceData hdata A B).layers.atomLayer a = data.layers.atomLayer a := rfl

/-- Both stages preserve each complete original initial-link pair through
the two actual bottom-end embeddings, in operation order. -/
theorem toyCutTwiceData_linkEnds (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (link : data.incidence.Link) :
    (data.toyCutTwiceData hdata A B).links.linkEnds link =
      Sym2.map ((data.toyCutData hdata A).incidence.toyCutBottomEndEmbedding B
        (data.toyCutData_wellFormed hdata A).linePathWellFormed)
        (Sym2.map (data.incidence.toyCutBottomEndEmbedding A hdata.linePathWellFormed)
          (data.links.linkEnds link)) := rfl

end Boltzmann.Molecule.MoleculeData
