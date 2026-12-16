module

public import Boltzmann.Estimates.Prop1217ActualTerminalComponentShapes
public import Boltzmann.Estimates.Prop1217ActualTallyNativeCutTree

/-!
# Every complete terminal component of the same actual tally tree

The actual tree's allowed leaf shapes construct allowed shapes on ALL
canonical terminal components. Atom-empty and empty-edge components stay
in the carrier. Apply this to the literal actual spine of the SAME given
original tally; no independently chosen terminal molecule or target shape
is assumed. Native analytic composition and physical test support remain
separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open GeneralCutOutputRegular MoleculeData.GeneralCutComponents
open ActualCutTreeFinalComponentOrder ComponentRestrictionConstruction

/-- The allowed actual leaf property and actual regularity produce the
shape of every literal complete terminal component, including empty ones. -/
theorem q1217_actual_allowed_terminal_shapes
    {data : MoleculeData} {wf : data.WellFormed} (tree : ActualProfileCutTree.CutTree data wf) :
    data.incidence.IsRegular → q1217ActualAllowedNativeLeaves tree →
    ∀ terminal : TerminalComponent tree,
      let F := terminalData tree terminal
      (Finset.univ : Finset F.incidence.Atom) = ∅ ∨
        F.incidence.PieceIsTwo Finset.univ Finset.univ ∨
        F.incidence.PieceIsThree Finset.univ Finset.univ ∨
        F.incidence.PieceIsFour Finset.univ Finset.univ ∨
        F.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ := by
  induction tree with
  | leaf data wellFormed =>
    intro regular allowed component
    let R := canonicalComponentRestrictionRealization wellFormed {component}
    rcases allowed with empty | shape
    · exact Or.inl (q1217_actual_component_atoms_empty R empty)
    · exact q1217_actual_component_allowed_shape R regular shape
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
    intro regular allowed terminal
    cases terminal with
    | inl value =>
      exact ihFree (generalCutOutputData_isRegular data wellFormed selection regular true) allowed.1 value
    | inr value =>
      exact ihFixed (generalCutOutputData_isRegular data wellFormed selection regular false) allowed.2 value

/-- The original complete tally constructs the actual cut tree and the
allowed-or-empty shape of each of its canonical terminal components. -/
theorem q1217_actual_tally_terminal_shapes
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    ∀ terminal : TerminalComponent tree,
      let F := terminalData tree terminal
      (Finset.univ : Finset F.incidence.Atom) = ∅ ∨
        F.incidence.PieceIsTwo Finset.univ Finset.univ ∨
        F.incidence.PieceIsThree Finset.univ Finset.univ ∨
        F.incidence.PieceIsFour Finset.univ Finset.univ ∨
        F.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ :=
  q1217_actual_allowed_terminal_shapes _ regular
    (q1217_actual_tally_native_cut_tree data wf regular T start shapes)

end Boltzmann.HardSphere
