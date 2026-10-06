module

public import Boltzmann.Molecule.Definition818ActualCutTreeFinalComponentOrder
public import Boltzmann.Estimates.Prop1217ActualNativeFreePairShapes

/-!
# The literal actual cut spine of a given chronological selection list

Every node cuts the supplied selected set on its actual data. Its free
child is that exact free output, while every later selected set is pulled
back to the exact fixed output through its actual atom equivalence. No
component is discarded at a leaf, including a leaf without atoms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Construct an endpoint-exact actual tree by following the supplied
chronological selected sets, with free output before fixed continuation. -/
noncomputable def q1217ActualNativeCutSpine :
    (data : MoleculeData) → (wellFormed : data.WellFormed) →
      List (Finset data.incidence.Atom) → ActualProfileCutTree.CutTree data wellFormed
  | data, wellFormed, [] => .leaf data wellFormed
  | data, wellFormed, A :: rest =>
    .cut A
      (.leaf (generalCutOutputData data wellFormed A true) (generalCutOutputData_wellFormed data wellFormed A true))
      (q1217ActualNativeCutSpine (generalCutOutputData data wellFormed A false)
        (generalCutOutputData_wellFormed data wellFormed A false)
        (rest.map (fun B => Finset.univ.filter (fun a => (generalCutOutputAtomEquiv data wellFormed A false a).val ∈ B))))
termination_by _ _ cuts => cuts.length

/-- A property of the literal actual leaves: each contains no atoms or
has one of the allowed whole shapes. Empty-edge components remain leaves
and are retained by the existing complete terminal-component carrier. -/
def q1217ActualAllowedNativeLeaves {data : MoleculeData} {wellFormed : data.WellFormed} :
    ActualProfileCutTree.CutTree data wellFormed → Prop
  | .leaf data _ =>
      (Finset.univ : Finset data.incidence.Atom) = ∅ ∨
      data.incidence.PieceIsTwo Finset.univ Finset.univ ∨
      data.incidence.PieceIsThree Finset.univ Finset.univ ∨
      data.incidence.PieceIsFour Finset.univ Finset.univ ∨
      data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ
  | .cut _ free fixed => q1217ActualAllowedNativeLeaves free ∧ q1217ActualAllowedNativeLeaves fixed

end Boltzmann.HardSphere
