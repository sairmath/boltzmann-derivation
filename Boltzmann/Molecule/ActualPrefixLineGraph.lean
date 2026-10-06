module

public import Boltzmann.Molecule.AllLineAtomPrefixOriginalBoundsMolecule
public import Boltzmann.Molecule.ComponentRestrictionLineGraph

/-!
# The actual all-line prefix has the literal selected line graph

Representation prerequisite for the componentwise interpretation in
Proposition 12.9(8), Part 3, printed pages 138--139. The actual existing
descendant-closed prefix molecule preserves every original particle line,
including the lines represented by synthetic empty edges. Its atom edges
are exactly the original selected atoms, read through the existing inverse
finite naming. No component, cycle or rank conclusion is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.Combinatorics

noncomputable section

/-- The actual original-bounds prefix line graph is the original line graph
with precisely the selected atom edges. The vertex map is literally the
identity on every original line; the edge map is the existing inverse atom
naming. All target structural facts come from the existing actual builder. -/
def allLineAtomPrefixLineGraphIso
    (data : MoleculeData) (wf : data.WellFormed) (selected : AtomSubmolecule data)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected) :
    FiniteUndirectedMultigraphIso
      ((data.allLineAtomPrefixOriginalBoundsMolecule wf selected closed).incidence.lineCollisionGraph
        (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed
          wf selected closed).atomsHaveTwoBottomPorts)
      ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph selected) where
  vertexEquiv := Equiv.refl _
  edgeEquiv := (data.allLineAtomPrefixAtomEquivIdentity selected).symm
  endpoints_map namedAtom := by
    let partData := data.allLineAtomPrefixOriginalBoundsMolecule wf selected closed
    let prefixWF := data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed wf selected closed
    change data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts
        ((data.allLineAtomPrefixAtomEquivIdentity selected).symm namedAtom).1 =
      Sym2.map id (partData.incidence.lineEndpoints prefixWF.atomsHaveTwoBottomPorts namedAtom)
    calc
      _ = partData.incidence.lineEndpoints prefixWF.atomsHaveTwoBottomPorts namedAtom := by
        apply Sym2.ext
        intro line
        have incident : data.incidence.AtomOnLine
            ((data.allLineAtomPrefixAtomEquivIdentity selected).symm namedAtom).1 line ↔
            partData.incidence.AtomOnLine namedAtom line := by
          simpa only [allLineAtomPrefixOriginalBoundsMolecule, partData,
            Equiv.apply_symm_apply] using
            (data.allLineAtomPrefixRawIncidence_atomOnLine_naming_iff selected
              ((data.allLineAtomPrefixAtomEquivIdentity selected).symm namedAtom) line).symm
        exact (data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
          wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
          ((data.allLineAtomPrefixAtomEquivIdentity selected).symm namedAtom).1 line).trans
            (incident.trans (partData.incidence.mem_lineEndpoints_iff_atomOnLine
              prefixWF.linePathWellFormed prefixWF.atomsHaveTwoTopPorts
              prefixWF.atomsHaveTwoBottomPorts namedAtom line).symm)
      _ = _ := (congrFun Sym2.map_id _).symm

end
end Boltzmann.Molecule.MoleculeData
