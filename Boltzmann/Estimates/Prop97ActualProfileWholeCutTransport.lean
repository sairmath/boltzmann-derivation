module

public import Boltzmann.Molecule.ActualOperationWholeCutTransport
public import Boltzmann.Molecule.Definition73FullRealAssociatedCoordinates
public import Boltzmann.Estimates.Prop1217ActualOutputStateMeasurability
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplitting

/-!
# The actual free-output port profile on one whole cut

Read the same final-list profile through the complete simultaneous-cut chart,
then use the published scheduled whole cut. Every code is one actual branch,
and every branch keeps precisely the original real state whose literal free
ALL-edge output belongs to that Part. Empty atoms and empty-edge coordinates
are retained by the complete terminal charts.

This supplies the profile-cell transport needed by the Prop 9.7 word graft.
It does not yet graft the free output's tally/refiner cuts into the parent
tree, produce the final list's Sound/finished fields, or count original bad
components. There are no assumptions supplying those conclusions here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Set Boltzmann.Molecule
open Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.RawIncidence.OperationTree
open ActualProfileCutTree ActualProfileCutTree.P818 ActualTerminalCoordinateChart
open MoleculeData.GeneralCutComponents

noncomputable section

private def thenCutBranchEquiv {d : ℕ} {N : MoleculeData} {wf : N.WellFormed} :
    ∀ {tree : CutTree N wf} (before : CutStaged d tree) (noSplit : before.NoSplit)
      (next : CutStaged d (CutStaged.finalTree (CutStaged.cuttingBranch before noSplit))),
      CutStaged.Branch (CutStaged.thenCut before noSplit next) ≃ CutStaged.Branch next
  | _, .leaf, _, _ => Equiv.refl _
  | _, .cut _ _ _ _ before, noSplit, next =>
      let tail := thenCutBranchEquiv before noSplit next
      { toFun := fun | .cut branch => tail branch
        invFun := fun branch => .cut (tail.symm branch)
        left_inv := by
          intro branch
          cases branch with
          | cut branch => exact congrArg CutStaged.Branch.cut (tail.left_inv branch)
        right_inv := tail.right_inv }
  | _, .split _ _ _ _ _, noSplit, _ => False.elim noSplit

private theorem thenCutBranchEquiv_cell {d : ℕ} {N : MoleculeData} {wf : N.WellFormed} :
    ∀ {tree : CutTree N wf} (before : CutStaged d tree) (noSplit : before.NoSplit)
      (next : CutStaged d (CutStaged.finalTree (CutStaged.cuttingBranch before noSplit)))
      (branch : CutStaged.Branch (CutStaged.thenCut before noSplit next)),
      CutStaged.cumulativeCell branch =
        CutStaged.cumulativeCell (thenCutBranchEquiv before noSplit next branch)
  | _, .leaf, _, _, _ => rfl
  | _, .cut k bound A subset before, noSplit, next, branch => by
      change CutStaged.Branch (.cut k bound A subset
        (CutStaged.thenCut before noSplit next)) at branch
      cases branch with
      | cut branch => exact thenCutBranchEquiv_cell before noSplit next branch
  | _, .split _ _ _ _ _, noSplit, _, _ => False.elim noSplit

private theorem thenCutBranchEquiv_tree {d : ℕ} {N : MoleculeData} {wf : N.WellFormed} :
    ∀ {tree : CutTree N wf} (before : CutStaged d tree) (noSplit : before.NoSplit)
      (next : CutStaged d (CutStaged.finalTree (CutStaged.cuttingBranch before noSplit)))
      (branch : CutStaged.Branch (CutStaged.thenCut before noSplit next)),
      CutStaged.finalTree branch =
        CutStaged.finalTree (thenCutBranchEquiv before noSplit next branch)
  | _, .leaf, _, _, _ => rfl
  | _, .cut k bound A subset before, noSplit, next, branch => by
      change CutStaged.Branch (.cut k bound A subset
        (CutStaged.thenCut before noSplit next)) at branch
      cases branch with
      | cut branch => exact thenCutBranchEquiv_tree before noSplit next branch
  | _, .split _ _ _ _ _, noSplit, _, _ => False.elim noSplit

private def rewrittenBranchEquiv {d : ℕ} {N : MoleculeData} {wf : N.WellFormed}
    {tree target : CutTree N wf} (same : tree = target) (next : CutStaged d target) :
    CutStaged.Branch (show CutStaged d tree from by simpa only [same] using next) ≃
      CutStaged.Branch next := by
  cases same
  exact Equiv.refl _

private theorem rewrittenBranchEquiv_cell {d : ℕ} {N : MoleculeData} {wf : N.WellFormed}
    {tree target : CutTree N wf} (same : tree = target) (next : CutStaged d target)
    (branch : CutStaged.Branch (show CutStaged d tree from by simpa only [same] using next)) :
    CutStaged.cumulativeCell branch =
      CutStaged.cumulativeCell (rewrittenBranchEquiv same next branch) := by
  cases same
  rfl

private theorem rewrittenBranchEquiv_tree {d : ℕ} {N : MoleculeData} {wf : N.WellFormed}
    {tree target : CutTree N wf} (same : tree = target) (next : CutStaged d target)
    (branch : CutStaged.Branch (show CutStaged d tree from by simpa only [same] using next)) :
    CutStaged.finalTree branch =
      CutStaged.finalTree (rewrittenBranchEquiv same next branch) := by
  cases same
  rfl

private def splitLeafBranchEquiv {d : ℕ} {N : MoleculeData} {wf : N.WellFormed}
    (tree : CutTree N wf) (n : ℕ) (cells : Fin n → Set (WholeCutCoordinates d tree))
    (partition : SplitWellFormed cells) (measurable : ∀ j, MeasurableSet (cells j)) :
    CutStaged.Branch (CutStaged.split n cells partition measurable (fun _ => .leaf)) ≃ Fin n where
  toFun := fun | .split j .leaf => j
  invFun := fun j => .split j .leaf
  left_inv := by intro branch; cases branch with | split _ branch => cases branch; rfl
  right_inv := by intro j; rfl

private theorem splitLeafBranchEquiv_cell {d : ℕ} {N : MoleculeData} {wf : N.WellFormed}
    (tree : CutTree N wf) (n : ℕ) (cells : Fin n → Set (WholeCutCoordinates d tree))
    (partition : SplitWellFormed cells) (measurable : ∀ j, MeasurableSet (cells j))
    (branch : CutStaged.Branch (CutStaged.split n cells partition measurable (fun _ => .leaf))) :
    CutStaged.cumulativeCell branch =
      terminalCell d tree (cells (splitLeafBranchEquiv tree n cells partition measurable branch)) := by
  cases branch with
  | split _ branch => cases branch; exact Set.inter_univ _

private theorem splitLeafBranchEquiv_tree {d : ℕ} {N : MoleculeData} {wf : N.WellFormed}
    (tree : CutTree N wf) (n : ℕ) (cells : Fin n → Set (WholeCutCoordinates d tree))
    (partition : SplitWellFormed cells) (measurable : ∀ j, MeasurableSet (cells j))
    (branch : CutStaged.Branch (CutStaged.split n cells partition measurable (fun _ => .leaf))) :
    CutStaged.finalTree branch = tree := by
  cases branch with
  | split _ branch => cases branch; rfl

private theorem wholeCutThenSplit_cells {d : ℕ} {N : MoleculeData} {wf : N.WellFormed}
    (tree : CutTree N wf) (A : Finset N.incidence.Atom) (n : ℕ)
    (cells : Fin n → Set (WholeCutCoordinates d (cutAll tree A)))
    (partition : SplitWellFormed cells) (measurable : ∀ j, MeasurableSet (cells j)) :
    let phase := CutStaged.wholeCutThenSplit d tree A n cells partition measurable (fun _ => .leaf)
    ∃ code : CutStaged.Branch phase ≃ Fin n, ∀ branch,
      CutStaged.finalTree branch = graftAll tree A ∧
      CutStaged.cumulativeCell branch = terminalCell d (cutAll tree A) (cells (code branch)) := by
  let target := graftAll tree A
  let moved := fun j => terminalCoordinateTransport d target (cutAll tree A) ⁻¹' cells j
  have movedPartition : SplitWellFormed moved :=
    splitWellFormed_terminalCoordinateTransport d target (cutAll tree A) cells partition
  have movedMeasurable : ∀ j, MeasurableSet (moved j) := fun j =>
    (measurable j).preimage (terminalCoordinateTransport d target (cutAll tree A)).measurable
  let next : CutStaged d target :=
    .split n moved movedPartition movedMeasurable (fun _ => .leaf)
  let before := cutDown (d := d) A (blocks tree).length tree le_rfl
  let noSplit := noSplit_cutDown (d := d) A (blocks tree).length tree le_rfl
  let rest : CutStaged d (CutStaged.finalTree (CutStaged.cuttingBranch before noSplit)) :=
    by
      dsimp only [before, noSplit]
      simpa only [finalTree_cutDown_all] using next
  let first := thenCutBranchEquiv before noSplit rest
  let second := rewrittenBranchEquiv (finalTree_cutDown_all (d := d) A tree) next
  let last := splitLeafBranchEquiv target n moved movedPartition movedMeasurable
  dsimp only [CutStaged.wholeCutThenSplit, CutStaged.wholeCutThen]
  change ∃ code : CutStaged.Branch (CutStaged.thenCut before noSplit rest) ≃ Fin n, _
  refine ⟨first.trans (second.trans last), ?_⟩
  intro branch
  constructor
  · exact (thenCutBranchEquiv_tree before noSplit rest branch).trans
      ((rewrittenBranchEquiv_tree (finalTree_cutDown_all (d := d) A tree) next
        (first branch)).trans
          (splitLeafBranchEquiv_tree target n moved movedPartition movedMeasurable
            (second (first branch))))
  · calc
      CutStaged.cumulativeCell branch = CutStaged.cumulativeCell (first branch) :=
        thenCutBranchEquiv_cell before noSplit rest branch
      _ = CutStaged.cumulativeCell (second (first branch)) :=
        rewrittenBranchEquiv_cell (finalTree_cutDown_all (d := d) A tree) next (first branch)
      _ = terminalCell d target (moved (last (second (first branch)))) :=
        splitLeafBranchEquiv_cell target n moved movedPartition movedMeasurable _
      _ = terminalCell d (cutAll tree A) (cells (last (second (first branch)))) :=
        terminalCell_transport d target (cutAll tree A) _

/-- One actual whole cut and the SAME final-list profile give a certified
finite global partition with exact cells on the original real carrier.
The list need not be assumed Sound or finished for this coordinate transport. -/
theorem actual_profile_whole_cut_transport
    (N : MoleculeData) (wf : N.WellFormed) (full : N.IsFull)
    (A : Finset N.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (mol : (generalCutOutputData N wf A true).incidence.CutMolecule) :
    let F := generalCutOutputData N wf A true
    let profile := q1217ActualPrimitivePortCellSplitting F
      (generalCutOutputData_wellFormed N wf A true) mol d epsilon
    let readAll := fun state : Definition73RealAssociatedVariables d N.incidence =>
      q1217ActualOutputState N wf A true d
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full state)
    ∃ phase : CutStaged d (.leaf N wf),
      ∃ code : CutStaged.Branch phase ≃ Fin profile.numCases,
        OperationTree.P818.SplitCertified (CutStaged.normalize phase) ∧
        (CutStaged.normalize phase).subCases = profile.numCases ∧
        ∀ branch,
          CutStaged.finalTree branch = graftAll (.leaf N wf) A ∧
          CutStaged.cumulativeCell branch = readAll ⁻¹' {z | profile.Part (code branch) z} ∧
          OperationTree.P818.Branch.cells (CutStaged.toBranch branch) =
            readAll ⁻¹' {z | profile.Part (code branch) z} ∧
          ∀ support : Set (Definition73RealAssociatedVariables d N.incidence),
            ((CutStaged.toBranch branch).run
              ⟨CutMolecule.optional (CutComponent.remainderOf N.incidence Finset.univ), support⟩).restriction =
              support ∩ readAll ⁻¹' {z | profile.Part (code branch) z} := by
  intro F profile readAll
  let tree : CutTree N wf := .leaf N wf
  let wholeChart := terminalMeasurableEquiv (cutAll tree A) d
  let readTerminal := readAll ∘ wholeChart.symm
  let cells := fun j : Fin profile.numCases => {z | profile.Part j (readTerminal z)}
  have readMeasurable : Measurable readAll :=
    (q1217_actual_output_state_measurable N wf A true d).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).measurable
  have partition : SplitWellFormed cells := fun z => profile.existsUnique_part (readTerminal z)
  have measurable : ∀ j, MeasurableSet (cells j) := by
    intro j
    have profileMeasurable : Measurable profile.subCase :=
      q1217_actual_primitive_port_cell_splitting_measurable F
        (generalCutOutputData_wellFormed N wf A true) mol d epsilon
    change MeasurableSet ((profile.subCase ∘ readTerminal) ⁻¹' {j})
    exact (measurableSet_singleton j).preimage
      (profileMeasurable.comp (readMeasurable.comp wholeChart.symm.measurable))
  let phase := CutStaged.wholeCutThenSplit d tree A profile.numCases cells partition measurable
    (fun _ => .leaf)
  obtain ⟨code, exactCells⟩ := wholeCutThenSplit_cells tree A profile.numCases cells partition measurable
  have count : (CutStaged.normalize phase).subCases = profile.numCases := by
    calc
      (CutStaged.normalize phase).subCases =
          Fintype.card (OperationTree.Branch (CutStaged.normalize phase)) :=
        (OperationTree.P818.card_branch _).symm
      _ = Fintype.card (CutStaged.Branch phase) :=
        (Fintype.card_congr (CutStaged.branchEquiv phase)).symm
      _ = profile.numCases := (Fintype.card_congr code).trans (Fintype.card_fin _)
  refine ⟨phase, code, CutStaged.splitCertified_normalize phase, count, ?_⟩
  intro branch
  have exactCell : CutStaged.cumulativeCell branch =
      readAll ⁻¹' {z | profile.Part (code branch) z} := by
    rw [(exactCells branch).2]
    ext state
    change profile.Part (code branch) (readAll (wholeChart.symm (wholeChart state))) ↔ _
    rw [MeasurableEquiv.symm_apply_apply]
    rfl
  have legacyCell := (CutStaged.cells_toBranch branch).trans exactCell
  refine ⟨(exactCells branch).1, exactCell, legacyCell, ?_⟩
  intro support
  exact (OperationTree.P818.Branch.run_restriction _ _).trans
    (congrArg (fun cell => support ∩ cell) legacyCell)

end
end Boltzmann.HardSphere.Proposition97Qualified
