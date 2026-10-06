module

public import Boltzmann.Molecule.Cutting.Section15NativeProvenance

/-!
# The literal free-before-fixed cut tree

Source: Definition 8.16, printed page 74. A tree constructor is an ACTUAL
native cut of its current molecule, with the existing composed readers on
both children. Leaf order is recursively free before fixed. This is not
wall-clock scheduling order. The complete final fixed remainder remains
the last leaf, even when a later theorem proves its component carrier empty.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

/-- A genuine binary native-cut history on one common source reader. -/
inductive Section15NativeCutTree (source : RawIncidence) (d : ℕ) :
    ToyCutReadOutput source d → Type where
  | leaf (output : ToyCutReadOutput source d) : Section15NativeCutTree source d output
  | cut {output : ToyCutReadOutput source d} (wf : output.1.WellFormed)
      (A : Finset output.1.incidence.Atom)
      (free : Section15NativeCutTree source d
        ⟨output.1.toyCutOutput wf A true, output.1.toyCutOutputReader wf A true d ∘ output.2⟩)
      (fixed : Section15NativeCutTree source d
        ⟨output.1.toyCutOutput wf A false, output.1.toyCutOutputReader wf A false d ∘ output.2⟩) :
      Section15NativeCutTree source d output

/-- The source's recursive final-component order, before removing any
leaf whose actual native component carrier is proved empty. -/
def Section15NativeCutTree.leaves {source : RawIncidence} {d : ℕ}
    {output : ToyCutReadOutput source d} (tree : Section15NativeCutTree source d output) :
    List (ToyCutReadOutput source d) :=
  match tree with
  | .leaf output => [output]
  | .cut _ _ free fixed => free.leaves ++ fixed.leaves

namespace MoleculeData

/-- The residual-only executor has its literal native-cut tree. -/
def section15NativeExecutionTree (data : MoleculeData) (wf : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom)) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section15NativeCutTree source d ⟨data, reader⟩ :=
  match pieces with
  | [] => .leaf ⟨data, reader⟩
  | A :: rest => .cut wf A (.leaf _)
      ((data.toyCutOutput wf A false).section15NativeExecutionTree
        (data.toyCutOutput_wellFormed wf A false)
        (rest.map (data.toyCutRemainingSelection wf A)) source d
        (data.toyCutOutputReader wf A false d ∘ reader))
termination_by pieces.length
decreasing_by simp

theorem section15NativeExecutionTree_leaves (data : MoleculeData) (wf : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom)) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (data.section15NativeExecutionTree wf pieces source d reader).leaves =
      (data.toyCutExecutionReaders wf pieces source d reader).1 ++
        [(data.toyCutExecutionReaders wf pieces source d reader).2] := by
  cases pieces with
  | nil => rw [section15NativeExecutionTree, Section15NativeCutTree.leaves, toyCutExecutionReaders]; rfl
  | cons A rest =>
      rw [section15NativeExecutionTree, Section15NativeCutTree.leaves,
        Section15NativeCutTree.leaves, section15NativeExecutionTree_leaves, toyCutExecutionReaders]
      rfl
termination_by pieces.length
decreasing_by simp

end MoleculeData

namespace RawIncidence

/-- Main actions have the actual nested cut tree: completely refine the
free macro, then continue only on its saved outer fixed remainder. -/
def section15NativeMainTree (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M)) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section15NativeCutTree source d ⟨data, reader⟩ :=
  match ops with
  | [] => .leaf _
  | op :: rest =>
      if op.atoms = ∅ then
        M.section15NativeMainTree allC S data wf stateMap rest source d reader
      else
        let A := M.toyCutStateSelection S stateMap op.atoms
        let internalCuts := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
        .cut wf A
          ((data.toyCutOutput wf A true).section15NativeExecutionTree
            (data.toyCutOutput_wellFormed wf A true)
            (internalCuts.map (data.toyCutFreeSelection wf A)) source d
            (data.toyCutOutputReader wf A true d ∘ reader))
          (M.section15NativeMainTree allC (S \ op.atoms)
            (data.toyCutMacroExecution wf A internalCuts).2
            (data.toyCutMacroExecution_wellFormed wf A internalCuts).2
            (M.toyCutStateTransition S stateMap allC wf op.atoms) rest source d
            (data.toyCutOutputReader wf A false d ∘ reader))
termination_by ops.length

/-- Exact equality of complete reader lists. It certifies source cut order
without replacing outputs by a count or by isomorphic representatives. -/
theorem section15NativeMainTree_leaves (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M)) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (M.section15NativeMainTree allC S data wf stateMap ops source d reader).leaves =
      (M.toyCutMainActionsReaders allC S data wf stateMap ops source d reader).1 ++
        [(M.toyCutMainActionsReaders allC S data wf stateMap ops source d reader).2] := by
  cases ops with
  | nil => rw [section15NativeMainTree, Section15NativeCutTree.leaves, toyCutMainActionsReaders]; rfl
  | cons op rest =>
      by_cases empty : op.atoms = ∅
      · rw [section15NativeMainTree, ite_eq_left empty, toyCutMainActionsReaders, ite_eq_left empty]
        exact M.section15NativeMainTree_leaves allC S data wf stateMap rest source d reader
      · rw [section15NativeMainTree, ite_eq_right empty, Section15NativeCutTree.leaves,
          MoleculeData.section15NativeExecutionTree_leaves]
        erw [section15NativeMainTree_leaves]
        rw [toyCutMainActionsReaders, ite_eq_right empty]
        simp only [MoleculeData.toyCutMacroExecutionReaders, List.append_assoc]
        rfl
termination_by ops.length

end RawIncidence
end
end Boltzmann.Molecule
