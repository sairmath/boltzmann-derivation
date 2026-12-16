module

public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventoryCore
public import Boltzmann.Molecule.Cutting.Section15NativeExecutionProvenance

/-!
# Actual native trees and provenance for one A-repair macro

Source: Definition 8.16 and Lemma 12.6. The whole selected piece is cut
free, its genuine internal cuts are executed, and the outer fixed branch
is saved unchanged. The inner final fixed leaf is an emitted output, not
an erased residual. All readers and original edge/atom decoders are kept.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical

def section15ARepairFreeTree (current : MoleculeData) (wf : current.WellFormed)
    (A : Finset current.incidence.Atom) (internalCuts : List (Finset current.incidence.Atom))
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d current.incidence) :
    Section15NativeCutTree source d
      ⟨current.toyCutOutput wf A true, current.toyCutOutputReader wf A true d ∘ reader⟩ :=
  (current.toyCutOutput wf A true).section15NativeExecutionTree
    (current.toyCutOutput_wellFormed wf A true)
    (internalCuts.map (current.toyCutFreeSelection wf A)) source d
    (current.toyCutOutputReader wf A true d ∘ reader)

theorem section15ARepairFreeTree_leaves (current : MoleculeData) (wf : current.WellFormed)
    (A : Finset current.incidence.Atom) (internalCuts : List (Finset current.incidence.Atom))
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d current.incidence) :
    (current.section15ARepairFreeTree wf A internalCuts source d reader).leaves =
      (current.toyCutMacroExecutionReaders wf A internalCuts source d reader).1 := by
  rw [section15ARepairFreeTree, section15NativeExecutionTree_leaves]
  rfl

def section15ARepairMacroTree (current : MoleculeData) (wf : current.WellFormed)
    (A : Finset current.incidence.Atom) (internalCuts : List (Finset current.incidence.Atom))
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d current.incidence) :
    Section15NativeCutTree source d ⟨current, reader⟩ :=
  .cut wf A (current.section15ARepairFreeTree wf A internalCuts source d reader) (.leaf _)

/-- The last leaf is exactly the saved outer fixed output and reader. -/
theorem section15ARepairMacroTree_leaves (current : MoleculeData) (wf : current.WellFormed)
    (A : Finset current.incidence.Atom) (internalCuts : List (Finset current.incidence.Atom))
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d current.incidence) :
    (current.section15ARepairMacroTree wf A internalCuts source d reader).leaves =
      (current.toyCutMacroExecutionReaders wf A internalCuts source d reader).1 ++
        [(current.toyCutMacroExecutionReaders wf A internalCuts source d reader).2] := by
  rw [section15ARepairMacroTree, Section15NativeCutTree.leaves, section15ARepairFreeTree_leaves,
    Section15NativeCutTree.leaves]
  rfl

def section15ARepairNativeOutputs (current : MoleculeData) (wf : current.WellFormed)
    (A : Finset current.incidence.Atom) (internalCuts : List (Finset current.incidence.Atom))
    (source : MoleculeData) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d current.incidence)
    (origin : Section15NativeReadOrigin source d ⟨current, reader⟩) :
    List (Section15NativeOutput source d) :=
  section15NativeDecorate (current.toyCutMacroExecutionReaders wf A internalCuts source.incidence d reader).1
    (current.section15Native_macro_origins wf A internalCuts source d reader origin).1

theorem section15ARepairNativeOutputs_forget (current : MoleculeData) (wf : current.WellFormed)
    (A : Finset current.incidence.Atom) (internalCuts : List (Finset current.incidence.Atom))
    (source : MoleculeData) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d current.incidence)
    (origin : Section15NativeReadOrigin source d ⟨current, reader⟩) :
    (current.section15ARepairNativeOutputs wf A internalCuts source d reader origin).map Sigma.fst =
      (current.toyCutMacroExecutionReaders wf A internalCuts source.incidence d reader).1 :=
  section15NativeDecorate_forget _ _

/-- Input invariants reach every actual emitted leaf, including the
genuine second fixed two in the binary repair case. -/
theorem section15ARepairNativeOutputs_invariants (current : MoleculeData) (wf : current.WellFormed)
    (allC : current.IsCMolecule) (noTwo : current.incidence.NoTwoOvSegments)
    (noEmpty : current.incidence.emptyEndEdges = ∅)
    (A : Finset current.incidence.Atom) (internalCuts : List (Finset current.incidence.Atom))
    (source : MoleculeData) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d current.incidence)
    (origin : Section15NativeReadOrigin source d ⟨current, reader⟩) :
    ∀ output ∈ current.section15ARepairNativeOutputs wf A internalCuts source d reader origin,
      output.1.1.WellFormed ∧ output.1.1.IsCMolecule ∧
        output.1.1.incidence.NoTwoOvSegments ∧ output.1.1.incidence.emptyEndEdges = ∅ := by
  have inherited := (current.section15ARepairMacroTree wf A internalCuts source.incidence d reader).leaves_invariants
    wf allC noTwo noEmpty
  intro output member
  apply inherited output.1
  rw [section15ARepairMacroTree_leaves]
  apply List.mem_append_left
  rw [← section15ARepairNativeOutputs_forget current wf A internalCuts source d reader origin]
  exact List.mem_map.mpr ⟨output, member, rfl⟩

end
end Boltzmann.Molecule.MoleculeData
