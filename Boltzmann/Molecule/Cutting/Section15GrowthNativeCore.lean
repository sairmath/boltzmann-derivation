module

public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventoryContinuation
public import Boltzmann.Molecule.Cutting.Section15GrowthExecutionComplete

/-!
# Actual reader/tree attachment for the Section 15 growth execution

Source: Definitions8.12 and8.16 and Proposition15.1 case(1), page186.
The package below is CONSTRUCTED for the specific existing executor. Its
tree consists of literal native cuts, with common-source readers and the
saved final fixed leaf retained. Composition grafts only at that exact
final reader. No arbitrary output list is assumed to possess such a tree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

/-- An attached actual tree and exact composed readers, indexed by the
existing executor's emitted list and final molecule. -/
structure Section15GrowthNativeExecution (source : RawIncidence) (d : ℕ)
    (input : ToyCutReadOutput source d) (outputs : List MoleculeData)
    (remainder : MoleculeData) where
  emitted : List (ToyCutReadOutput source d)
  remainderReader : Definition73AllEdgeRealAssociatedVariables d source →
    Definition73AllEdgeRealAssociatedVariables d remainder.incidence
  tree : Section15NativeCutTree source d input
  leaves_eq : tree.leaves = emitted ++ [⟨remainder, remainderReader⟩]
  emitted_data : emitted.map Sigma.fst = outputs

private theorem reader_transport (source : RawIncidence) (d : ℕ)
    (output : ToyCutReadOutput source d) (data : MoleculeData) (equal : output.1 = data) :
    output = ⟨data, equal ▸ output.2⟩ := by
  cases output
  cases equal
  rfl

private theorem tree_transport_leaves {source : RawIncidence} {d : ℕ}
    {first last : ToyCutReadOutput source d} (equal : first = last)
    (tree : Section15NativeCutTree source d last) :
    (equal.symm ▸ tree).leaves = tree.leaves := by
  subst last
  rfl

/-- Compose two actual attachments, keeping every prior free leaf and
refining precisely the first tree's final fixed reader. -/
def Section15GrowthNativeExecution.append {source : RawIncidence} {d : ℕ}
    {input : ToyCutReadOutput source d} {outputs₁ outputs₂ : List MoleculeData}
    {middle final : MoleculeData}
    (first : Section15GrowthNativeExecution source d input outputs₁ middle)
    (second : Section15GrowthNativeExecution source d ⟨middle, first.remainderReader⟩ outputs₂ final) :
    Section15GrowthNativeExecution source d input (outputs₁ ++ outputs₂) final := by
  have endpoint := first.tree.lastLeaf_eq_of_leaves first.emitted
    ⟨middle, first.remainderReader⟩ first.leaves_eq
  let continuation : Section15NativeCutTree source d first.tree.lastLeaf :=
    endpoint.symm ▸ second.tree
  refine
    { emitted := first.emitted ++ second.emitted
      remainderReader := second.remainderReader
      tree := first.tree.graftLast continuation
      leaves_eq := ?_
      emitted_data := by rw [List.map_append, first.emitted_data, second.emitted_data] }
  rw [first.tree.graftLast_leaves_of_eq first.emitted _ first.leaves_eq continuation]
  rw [tree_transport_leaves endpoint second.tree, second.leaves_eq, List.append_assoc]

namespace RawIncidence
variable {M : RawIncidence}

/-- Literal main actions construct their own actual tree and reader list. -/
def section15GrowthNativeMain (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M)) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section15GrowthNativeExecution source d ⟨data, reader⟩
      (M.toyCutMainActions allC S data wf stateMap ops).outputs
      (M.toyCutMainActions allC S data wf stateMap ops).remainder := by
  let read := M.toyCutMainActionsReaders allC S data wf stateMap ops source d reader
  have fields := M.toyCutMainActionsReaders_forget allC S data wf stateMap ops source d reader
  have finalEq : read.2.1 = (M.toyCutMainActions allC S data wf stateMap ops).remainder :=
    congrArg Prod.snd fields
  refine
    { emitted := read.1
      remainderReader := finalEq ▸ read.2.2
      tree := M.section15NativeMainTree allC S data wf stateMap ops source d reader
      leaves_eq := ?_
      emitted_data := congrArg Prod.fst fields }
  rw [M.section15NativeMainTree_leaves]
  exact congrArg (fun final => read.1 ++ [final]) (reader_transport source d read.2 _ finalEq)

/-- Survivor-index transport changes no actual output or reader. -/
def section15GrowthNativeTransport {source : RawIncidence} {d : ℕ}
    {input : ToyCutReadOutput source d} {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S)
    (native : Section15GrowthNativeExecution source d input result.outputs result.remainder) :
    Section15GrowthNativeExecution source d input (equal ▸ result).outputs (equal ▸ result).remainder := by
  subst T
  exact native

end RawIncidence
end
end Boltzmann.Molecule
