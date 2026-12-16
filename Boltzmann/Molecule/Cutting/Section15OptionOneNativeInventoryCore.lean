module

public import Boltzmann.Molecule.Cutting.Section15NativeCutOrder
public import Boltzmann.Molecule.Cutting.Section15OptionOneFullReaders
public import Boltzmann.Molecule.Cutting.ToyCutEmptyOutputs
public import Boltzmann.Molecule.Cutting.ToyCutNoTwo

/-!
# Actual cut-tree provenance and inherited native invariants

Source: Definitions 8.12, 8.16 and 15.9. These constructions use the actual
cut on both branches. Joint reader pullback changes neither molecule data
nor the recursive free-before-fixed leaf order. Empty edges are not erased.
The elementary/one-component qualification is deliberately separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

namespace Section15NativeCutTree

/-- Pull back every node through one original common-source reader. -/
def pullback {source target : RawIncidence} {d : ℕ}
    {output : ToyCutReadOutput target d} (tree : Section15NativeCutTree target d output)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d target) :
    Section15NativeCutTree source d (RawIncidence.section15ReadPullback reader output) :=
  match tree with
  | .leaf output => .leaf (RawIncidence.section15ReadPullback reader output)
  | .cut formed A free fixed => .cut formed A (free.pullback reader) (fixed.pullback reader)

theorem pullback_leaves {source target : RawIncidence} {d : ℕ}
    {output : ToyCutReadOutput target d} (tree : Section15NativeCutTree target d output)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d target) :
    (tree.pullback reader).leaves = tree.leaves.map (RawIncidence.section15ReadPullback reader) := by
  induction tree with
  | leaf output => rfl
  | cut wf A free fixed freeIH fixedIH =>
    rw [pullback, leaves, leaves, List.map_append]
    exact congrArg₂ List.append freeIH fixedIH

/-- Every actual leaf inherits the literal original edge and atom decoders. -/
theorem leaves_origins {source : MoleculeData} {d : ℕ}
    {output : ToyCutReadOutput source.incidence d}
    (tree : Section15NativeCutTree source.incidence d output)
    (origin : Section15NativeReadOrigin source d output) :
    ∀ leaf ∈ tree.leaves, Nonempty (Section15NativeReadOrigin source d leaf) := by
  induction tree with
  | leaf output =>
    intro leaf member
    have equal : leaf = output := List.mem_singleton.mp member
    exact equal ▸ ⟨origin⟩
  | cut wf A free fixed freeIH fixedIH =>
    intro leaf member
    rcases List.mem_append.mp member with member | member
    · exact freeIH (origin.cut wf A true) leaf member
    · exact fixedIH (origin.cut wf A false) leaf member

/-- Inherited structural invariants on every complete actual leaf, not
only on its atoms. No one-component or goodness property is assumed. -/
theorem leaves_invariants {source : RawIncidence} {d : ℕ}
    {output : ToyCutReadOutput source d} (tree : Section15NativeCutTree source d output)
    (wf : output.1.WellFormed) (allC : output.1.IsCMolecule)
    (noTwo : output.1.incidence.NoTwoOvSegments)
    (noEmpty : output.1.incidence.emptyEndEdges = ∅) :
    ∀ leaf ∈ tree.leaves, leaf.1.WellFormed ∧ leaf.1.IsCMolecule ∧
      leaf.1.incidence.NoTwoOvSegments ∧ leaf.1.incidence.emptyEndEdges = ∅ := by
  induction tree with
  | leaf output =>
    intro leaf member
    have equal : leaf = output := List.mem_singleton.mp member
    exact equal ▸ ⟨wf, allC, noTwo, noEmpty⟩
  | @cut output cutWF A free fixed freeIH fixedIH =>
    intro leaf member
    rcases List.mem_append.mp member with member | member
    · exact freeIH (output.1.toyCutOutput_wellFormed cutWF A true)
        (output.1.toyCutOutput_isCMolecule cutWF A true allC)
        (output.1.toyCutOutput_noTwoOvSegments cutWF allC noTwo A true)
        (output.1.toyCutOutput_emptyEndEdges cutWF A true noEmpty) leaf member
    · exact fixedIH (output.1.toyCutOutput_wellFormed cutWF A false)
        (output.1.toyCutOutput_isCMolecule cutWF A false allC)
        (output.1.toyCutOutput_noTwoOvSegments cutWF allC noTwo A false)
        (output.1.toyCutOutput_emptyEndEdges cutWF A false noEmpty) leaf member

end Section15NativeCutTree

namespace MoleculeData

/-- The literal existing complete UP/DOWN sweep, including its final
saved remainder, has its original free-before-fixed cut tree. -/
def section15NativeSweepTree (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (direction : RawIncidence.Section15SweepDirection)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section15NativeCutTree source d ⟨data, reader⟩ :=
  (data.incidence.section15NativeMainTree allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap (data.section15SweepActions wf direction)
    data.incidence d id).pullback reader

theorem section15NativeSweepTree_leaves (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (direction : RawIncidence.Section15SweepDirection)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (data.section15NativeSweepTree wf allC direction source d reader).leaves =
      data.section15SweepReadOutputsFrom wf allC direction source d reader ++
        [data.section15SweepReadRemainderFrom wf allC direction source d reader] := by
  rw [section15NativeSweepTree]
  erw [Section15NativeCutTree.pullback_leaves]
  rw [RawIncidence.section15NativeMainTree_leaves, List.map_append, List.map_singleton]
  rfl

end MoleculeData
end
end Boltzmann.Molecule
