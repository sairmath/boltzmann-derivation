module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnSelect2
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectedStateProper

/-!
# MAINTRDN SELECT2 survivors on the original whole current carrier

Source: arXiv:2408.07818v3, Definition 15.9 Option 2(2), dual direction,
page 184. The constructed original working macro's saturated SELECT2
output is decoded using the same original atom and bond maps. Properness
and degree three/four are conclusions on the actual outer surviving state.
The no-top condition is the dual source input, not no-bottom on an
unrelated reversed complete molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section

/-- Exact original-current SELECT2 conclusion in the source dual end condition. -/
theorem section15MaintrDnSelectedState_output (M : RawIncidence)
    (S : Finset M.Atom) {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
    (A : Finset M.Atom) (hAS : A ⊆ S) (orientation : M.BondOrientationWellFormed)
    (currentNoTwo : data.incidence.NoTwoOvSegments) (Y : Finset M.Atom)
    (noTop : ∀ p : M.Port, M.portAtom p ∈ A → M.portSide p = .top →
      M.piecePortForm S A p ≠ .nonemptyEnd .fixed)
    (noDegreeTwo : ∀ n ∈ A, M.pieceDegree S A n ≠ 2)
    (forestAfterY : (M.inducedBondMultigraph orientation (A \ Y)).IsForest) :
    let B := M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y
    M.ToyProper (S \ B) (A \ B) ∧
      (∀ n ∈ A \ B, M.degreeIn (S \ B) n = 3 ∨ M.degreeIn (S \ B) n = 4) ∧
      (M.inducedBondMultigraph orientation (A \ B)).IsForest := by
  let B := M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y
  have selection : M.section15Select2MacroSelection S stateMap path allC wf A hAS B =
      M.section15Select2MacroOutput S stateMap path allC wf A hAS Y :=
    M.section15Select2MacroSelection_image_inverse S stateMap path allC wf A hAS _
  have result := M.section15MaintrDnSelect2Macro_proper_originalForest
    S stateMap path allC wf A hAS orientation currentNoTwo Y noTop noDegreeTwo forestAfterY
  have subset := M.section15Select2MacroOriginalOutput_subset S stateMap path allC wf A hAS Y
  refine ⟨M.section15MaintrSelectedState_proper S stateMap path allC wf A hAS orientation
    B subset (by rw [selection]; exact result.1), ?_, result.2.2⟩
  intro a member
  obtain ⟨n, retained, same⟩ :=
    M.section15MaintrSelectedState_lift S stateMap path allC wf A hAS B member
  have degree := M.section15MaintrSelectedState_degree S stateMap path allC wf A hAS B subset n retained
  rw [selection] at retained degree
  have threeFour := result.2.1 n retained
  rwa [degree, same] at threeFour

end
end Boltzmann.Molecule.RawIncidence
