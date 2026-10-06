module

public import Boltzmann.Molecule.Cutting.Section15RepairedATrace
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryJoin

/-!
# Continue A-repair at the identical original fixed reader

Source: Definition 8.16, Lemma 12.6 and Proposition 15.1. The recursively
constructed repairs leave the complete saved fixed reader pair identical
to the original outer-cut replay. Hence a genuine existing continuation
can be grafted there, with the exact chronological leaf order. The local
repair does not reorder residual leaves or discard earlier-time witnesses.

This is a compositional construction, not a claim that a supplied terminal
tree already satisfies a final paper count. Concrete TRANS/MAINTR clients
must still construct their original records and that continuation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15CombinedCell_repair_original_trace_continue (source : MoleculeData)
    (sourceWF : source.WellFormed) (allC : source.IsCMolecule)
    (full : source.incidence.IsFull)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive sourceWF orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {S T : Finset source.incidence.Atom}
    {records : List (Finset source.incidence.Atom × Finset source.incidence.Atom)}
    (trace : source.incidence.Section15OptionOneOriginalTrace S records T)
    (positive : ∀ entry ∈ records, ∀ q ∈ entry.2,
      0 < source.incidence.pieceDegree entry.1 entry.2 q)
    {prior : List (ToyCutReadOutput source.incidence d)}
    (cover : source.incidence.Section15NativePriorTimeCover d prior S)
    {current : MoleculeData} (wf : current.WellFormed)
    (stateMap : (source.incidence.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (reader : source.incidence.Section15MaintrWeakReader source.layers d S current stateMap)
    (continuation : Section15NativeCutTree source.incidence d
      (source.incidence.section15TraceFixedEndpoint source.layers d allC S records
        current wf stateMap reader)) :
    ∃ (blocks : List (List (ToyCutReadOutput source.incidence d)))
      (tree : Section15NativeCutTree source.incidence d ⟨current, reader.read⟩),
      source.incidence.Section15RepairedABlocks d epsilon support prior records blocks ∧
      source.incidence.Section15NativePriorTimeCover d (prior ++ blocks.flatten) T ∧
      tree.leaves = blocks.flatten ++ continuation.leaves := by
  obtain ⟨final, finalWF, finalMap, finalReader, blocks, repaired, nextCover, tree, leaves, endpoint⟩ :=
    source.section15CombinedCell_repair_original_trace sourceWF allC full orientation profile
      notPrimitive d epsilon support contained ordered trace positive cover wf stateMap reader
  have exactLeaves : tree.leaves = blocks.flatten ++
      [source.incidence.section15TraceFixedEndpoint source.layers d allC S records
        current wf stateMap reader] := by
    rw [leaves, endpoint]
  refine ⟨blocks, section15MaintrNativeContinue tree blocks.flatten _ exactLeaves continuation,
    repaired, nextCover, ?_⟩
  exact section15MaintrNativeContinue_leaves tree blocks.flatten _ exactLeaves continuation

end
end Boltzmann.Molecule.MoleculeData
