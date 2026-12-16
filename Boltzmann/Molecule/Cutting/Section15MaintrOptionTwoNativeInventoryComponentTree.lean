module

public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryReaderIdentity
public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventoryContinuation

/-!
# Genuine componentwise Option 2 cut trees

Source: Definition 15.9 Option 2(2), and Definition 8.16. Each SELECT2
free branch is swept before the saved fixed branch is continued. Its
atomless residual is retained at that actual position. The continuation
equality includes the complete dependent coordinate reader, not merely
the molecule data. No native qualification or goodness is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Section15MaintrComponentSelection
variable {M : RawIncidence} (entry : M.Section15MaintrComponentSelection)

/-- Actual SELECT2 cut with its free sweep and its saved fixed leaf. -/
def nativeReadCutTree (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (direction : Section15SweepDirection) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d entry.carrier.incidence) :
    Section15NativeCutTree source d ⟨entry.carrier, reader⟩ :=
  if entry.selected path allC = ∅ then .leaf ⟨entry.carrier, reader⟩ else
    let selected := M.toyCutStateSelection entry.before entry.stateMap (entry.selected path allC)
    let currentC := entry.stateMap.isCMolecule
      (M.toyRefinementPiece_isCMolecule allC entry.before entry.before)
    .cut entry.wellFormed selected
      ((entry.carrier.toyCutOutput entry.wellFormed selected true).section15NativeSweepTree
        (entry.carrier.toyCutOutput_wellFormed entry.wellFormed selected true)
        (entry.carrier.toyCutOutput_isCMolecule entry.wellFormed selected true currentC)
        direction source d
        (entry.carrier.toyCutOutputReader entry.wellFormed selected true d ∘ reader))
      (.leaf ⟨entry.carrier.toyCutOutput entry.wellFormed selected false,
        entry.carrier.toyCutOutputReader entry.wellFormed selected false d ∘ reader⟩)

/-- Exact local free-before-fixed leaf order, including the inner residual. -/
theorem nativeReadCutTree_leaves (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (direction : Section15SweepDirection) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d entry.carrier.incidence) :
    (entry.nativeReadCutTree path allC direction source d reader).leaves =
      (entry.readCut path allC direction source d reader).outputs ++
      (entry.readCut path allC direction source d reader).sweepRemainders ++
      [(entry.readCut path allC direction source d reader).remainder] := by
  unfold nativeReadCutTree readCut
  split_ifs <;> simp only [Section15NativeCutTree.leaves,
    MoleculeData.section15NativeSweepTree_leaves, List.nil_append]

/-- The last leaf is the exact saved reader already recorded by `readCut`. -/
theorem nativeReadCutTree_lastLeaf (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (direction : Section15SweepDirection) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d entry.carrier.incidence) :
    (entry.nativeReadCutTree path allC direction source d reader).lastLeaf =
      (entry.readCut path allC direction source d reader).remainder :=
  Section15NativeCutTree.lastLeaf_eq_of_leaves _ _ _
    (entry.nativeReadCutTree_leaves path allC direction source d reader)

end Section15MaintrComponentSelection

private theorem tree_cast_leaves {source : RawIncidence} {d : ℕ}
    {first last : ToyCutReadOutput source d} (equal : first = last)
    (tree : Section15NativeCutTree source d first) :
    (equal ▸ tree).leaves = tree.leaves := by
  subst last
  rfl

/-- Continue the actual component cuts on their exact saved fixed readers. -/
def section15MaintrComponentNativeTree (M : RawIncidence) (layers : LayerData M)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (direction : Section15SweepDirection) (d : ℕ)
    (state : M.Section15MaintrComponentState)
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (parts : List (Finset M.Atom)) :
    Section15NativeCutTree M d ⟨state.data, reader.read⟩ :=
  match parts with
  | [] => .leaf ⟨state.data, reader.read⟩
  | C :: rest =>
    let entry := state.selection C marks
    let first := entry.nativeReadCutTree path allC direction M d reader.read
    let next := state.advance path allC C marks
    let nextReader := reader.componentAdvance path allC C marks
    have equal : first.lastLeaf = (⟨next.data, nextReader.read⟩ : ToyCutReadOutput M d) :=
      (entry.nativeReadCutTree_lastLeaf path allC direction M d reader.read).trans
        (reader.componentAdvance_pair path allC C marks direction).symm
    first.graftLast (equal.symm ▸ M.section15MaintrComponentNativeTree layers path allC marks
      direction d next nextReader rest)
termination_by parts.length

/-- Actual nonfinal leaves, keeping each free residual before later components. -/
def section15MaintrComponentNativePrefix (M : RawIncidence) (layers : LayerData M)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (direction : Section15SweepDirection) (d : ℕ)
    (state : M.Section15MaintrComponentState)
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (parts : List (Finset M.Atom)) : List (ToyCutReadOutput M d) :=
  match parts with
  | [] => []
  | C :: rest =>
    let step := (state.selection C marks).readCut path allC direction M d reader.read
    step.outputs ++ step.sweepRemainders ++
      M.section15MaintrComponentNativePrefix layers path allC marks direction d
        (state.advance path allC C marks) (reader.componentAdvance path allC C marks) rest
termination_by parts.length

/-- The complete component tree ends at its own structured saved reader. -/
theorem section15MaintrComponentNativeTree_leaves (M : RawIncidence) (layers : LayerData M)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (direction : Section15SweepDirection) (d : ℕ)
    (state : M.Section15MaintrComponentState)
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (parts : List (Finset M.Atom)) :
    (M.section15MaintrComponentNativeTree layers path allC marks direction d state reader parts).leaves =
      M.section15MaintrComponentNativePrefix layers path allC marks direction d state reader parts ++
      [(⟨(M.section15MaintrComponentExecute path allC marks state parts).finalState.data,
        (reader.components path allC marks parts).read⟩ : ToyCutReadOutput M d)] := by
  induction parts generalizing state with
  | nil =>
    rw [section15MaintrComponentNativeTree, Section15NativeCutTree.leaves,
      section15MaintrComponentNativePrefix, reader.components_nil_pair path allC marks]
    rfl
  | cons C rest ih =>
    rw [section15MaintrComponentNativeTree]
    dsimp only [Section15MaintrComponentState.selection]
    rw [Section15NativeCutTree.graftLast_leaves,
      tree_cast_leaves, Section15MaintrComponentSelection.nativeReadCutTree_leaves,
      List.dropLast_concat, ih, section15MaintrComponentNativePrefix,
      reader.components_cons_pair path allC marks C rest, List.append_assoc]
    simp only [List.append_assoc]
    rfl

/-- Ordered emitted readers form a sublist of the genuine interleaved prefix. -/
theorem section15MaintrComponentNativePrefix_outputs_sublist
    (M : RawIncidence) (layers : LayerData M)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (direction : Section15SweepDirection) (d : ℕ)
    (state : M.Section15MaintrComponentState)
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (parts : List (Finset M.Atom)) :
    (M.section15MaintrComponentReadLists layers path allC marks direction d state reader parts).1.Sublist
      (M.section15MaintrComponentNativePrefix layers path allC marks direction d state reader parts) := by
  induction parts generalizing state with
  | nil =>
    rw [section15MaintrComponentReadLists, section15MaintrComponentNativePrefix]
  | cons C rest ih =>
    rw [section15MaintrComponentReadLists, section15MaintrComponentNativePrefix, List.append_assoc]
    exact (List.Sublist.refl _).append
      ((ih _ (reader.componentAdvance path allC C marks)).trans (List.sublist_append_right _ _))

private theorem interleave_perm {α : Type*} (outputs residuals later laterResiduals : List α) :
    (outputs ++ residuals ++ (later ++ laterResiduals)).Perm
      ((outputs ++ later) ++ (residuals ++ laterResiduals)) := by
  have swap : (residuals ++ later).Perm (later ++ residuals) := List.perm_append_comm
  simpa only [List.append_assoc] using (swap.append_right laterResiduals).append_left outputs

/-- Residual grouping is only a multiplicity-preserving accounting permutation. -/
theorem section15MaintrComponentNativePrefix_perm
    (M : RawIncidence) (layers : LayerData M)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (direction : Section15SweepDirection) (d : ℕ)
    (state : M.Section15MaintrComponentState)
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (parts : List (Finset M.Atom)) :
    (M.section15MaintrComponentNativePrefix layers path allC marks direction d state reader parts).Perm
      ((M.section15MaintrComponentReadLists layers path allC marks direction d state reader parts).1 ++
        (M.section15MaintrComponentReadLists layers path allC marks direction d state reader parts).2) := by
  induction parts generalizing state with
  | nil =>
    rw [section15MaintrComponentReadLists, section15MaintrComponentNativePrefix]
    exact List.Perm.refl _
  | cons C rest ih =>
    rw [section15MaintrComponentReadLists, section15MaintrComponentNativePrefix]
    exact ((ih _ (reader.componentAdvance path allC C marks)).append_left _).trans
      (interleave_perm _ _ _ _)

/-- Each emitted reader keeps its exact list order among all real component leaves. -/
theorem section15MaintrComponentNativeTree_outputs_sublist
    (M : RawIncidence) (layers : LayerData M)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (direction : Section15SweepDirection) (d : ℕ)
    (state : M.Section15MaintrComponentState)
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (parts : List (Finset M.Atom)) :
    (M.section15MaintrComponentReadLists layers path allC marks direction d state reader parts).1.Sublist
      (M.section15MaintrComponentNativeTree layers path allC marks direction d state reader parts).leaves := by
  rw [section15MaintrComponentNativeTree_leaves]
  exact (M.section15MaintrComponentNativePrefix_outputs_sublist layers path allC marks direction d
    state reader parts).trans (List.sublist_append_left _ _)

end
end Boltzmann.Molecule.RawIncidence
