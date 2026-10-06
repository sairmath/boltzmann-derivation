module

public import Boltzmann.Molecule.Cutting.Section15CombinedARepairBlock
public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessPrefixReader
public import Boltzmann.Molecule.Cutting.Section15NativeCutOrder
public import Boltzmann.Molecule.Cutting.Section15ARepairShapeExclusions
public import Boltzmann.Molecule.Cutting.Section15TraceFixedEndpoint

/-!
# Recursive real A-repair along original positive-degree cut records

Source: Lemma 12.6 and Proposition 15.1. Starting with an actual current
molecule and its original reader, the construction repairs every A-entry,
continues on the SAME saved outer fixed remainder, and threads genuine
earlier-time coverage. Every original entry emits one or two actual leaves.
The constructed binary tree proves free-before-fixed order, including the
actual final saved leaf. No final tree, output gain, or repaired trace is
an input. Identifying a chosen paper algorithm's original records and
converting all output classifications to native global counts are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

/-- Literal multiplicity of whole Four leaves in an actual reader list. -/
def section15RepairedFourCount {M : RawIncidence} {d : ℕ}
    (outputs : List (ToyCutReadOutput M d)) : ℕ :=
  (outputs.filter fun output => decide
    (output.1.incidence.PieceIsFour Finset.univ Finset.univ)).length

/-- A per-original-entry certificate with the exact accumulated earlier
reader list. Each A-entry contributes a good A or an actual good-three/two
block, with one or two leaves; no original A is merely called good. -/
inductive Section15RepairedABlocks (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    List (ToyCutReadOutput M d) → List (Finset M.Atom × Finset M.Atom) →
      List (List (ToyCutReadOutput M d)) → Prop
  | nil (prior) : Section15RepairedABlocks M d epsilon support prior [] []
  | cons {prior records blocks S A block}
      (nonempty : block ≠ []) (bounded : block.length ≤ 2)
      (good : M.PieceIsThirtyThreeA S A → M.Section15ARepairBlockGood d epsilon support prior block)
      (elementary : M.PieceIsElementary S A → ∀ output ∈ block,
        output.1.incidence.PieceIsElementary Finset.univ Finset.univ)
      (four : section15RepairedFourCount block = if M.PieceIsFour S A then 1 else 0)
      (exceptions : (¬ M.PieceIsThirtyThreeB S A ∧ ¬ M.PieceIsFortyFour S A) →
        ∀ output ∈ block, ¬ output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
          ¬ output.1.incidence.PieceIsFortyFour Finset.univ Finset.univ)
      (tail : Section15RepairedABlocks M d epsilon support (prior ++ block) records blocks) :
      Section15RepairedABlocks M d epsilon support prior ((S, A) :: records) (block :: blocks)

theorem Section15RepairedABlocks.length {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior records blocks} (trace : M.Section15RepairedABlocks d epsilon support prior records blocks) :
    blocks.length = records.length := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

theorem Section15ARepairBlockGood.length {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)} {prior outputs}
    (good : M.Section15ARepairBlockGood d epsilon support prior outputs) :
    outputs ≠ [] ∧ outputs.length ≤ 2 := by
  rcases good with ⟨first, rfl, _⟩ | ⟨first, second, rfl, _, _⟩ <;> simp

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- Construct a genuine native cut tree and all same-source readers along
the original trace, repairing each A-piece and preserving time coverage.
No already-constructed repaired output list or gain is assumed. -/
theorem section15CombinedCell_repair_original_trace (source : MoleculeData)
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
    (reader : source.incidence.Section15MaintrWeakReader source.layers d S current stateMap) :
    ∃ (final : MoleculeData) (_finalWF : final.WellFormed)
      (finalMap : (source.incidence.toyRefinementPiece T T).ToyCutIncidenceMap final.incidence)
      (finalReader : source.incidence.Section15MaintrWeakReader source.layers d T final finalMap)
      (blocks : List (List (ToyCutReadOutput source.incidence d))),
      source.incidence.Section15RepairedABlocks d epsilon support prior records blocks ∧
      source.incidence.Section15NativePriorTimeCover d (prior ++ blocks.flatten) T ∧
      ∃ tree : Section15NativeCutTree source.incidence d ⟨current, reader.read⟩,
        tree.leaves = blocks.flatten ++ [⟨final, finalReader.read⟩] ∧
        (⟨final, finalReader.read⟩ : ToyCutReadOutput source.incidence d) =
          source.incidence.section15TraceFixedEndpoint source.layers d allC S records
            current wf stateMap reader := by
  let M := source.incidence
  induction trace generalizing current prior with
  | nil S =>
    refine ⟨current, wf, stateMap, reader, [], .nil prior, ?_, .leaf _, ?_⟩
    · simpa using cover
    · exact ⟨rfl, rfl⟩
  | @cons S A T rest inside tail ih =>
    have step : ∃ cuts : List (Finset M.Atom),
        let emitted := (current.toyCutMacroExecutionReaders wf
          (M.toyCutStateSelection S stateMap A) (cuts.map (M.toyCutStateSelection S stateMap))
          M d reader.read).1
        emitted ≠ [] ∧ emitted.length ≤ 2 ∧
          (M.PieceIsThirtyThreeA S A → M.Section15ARepairBlockGood d epsilon support prior emitted) ∧
          (M.PieceIsElementary S A → ∀ output ∈ emitted,
            output.1.incidence.PieceIsElementary Finset.univ Finset.univ) ∧
          section15RepairedFourCount emitted = (if M.PieceIsFour S A then 1 else 0) ∧
          ((¬ M.PieceIsThirtyThreeB S A ∧ ¬ M.PieceIsFortyFour S A) →
            ∀ output ∈ emitted, ¬ output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
              ¬ output.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
          M.Section15NativePriorTimeCover d (prior ++ emitted) (S \ A) := by
      by_cases shape : M.PieceIsThirtyThreeA S A
      · obtain ⟨cuts, _, _, good, nextCover⟩ :=
          source.section15CombinedCell_exists_actual_A_block sourceWF allC full orientation profile
            notPrimitive d epsilon support contained ordered cover wf stateMap reader.read reader.port
            reader.layer inside shape
        refine ⟨cuts, good.length.1, good.length.2, fun _ => good,
          fun _ output member => (good.elementary_noFour output member).1, ?_,
          fun _ => good.no_exceptional, nextCover⟩
        have sourceNoFour := (M.section15MaintrCore_shapes_noFour (Or.inr (Or.inr shape.1))).2
        rw [ite_eq_right sourceNoFour, section15RepairedFourCount]
        have empty : ((current.toyCutMacroExecutionReaders wf
            (M.toyCutStateSelection S stateMap A) (cuts.map (M.toyCutStateSelection S stateMap))
            M d reader.read).1.filter fun output => decide
              (output.1.incidence.PieceIsFour Finset.univ Finset.univ)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro output member selected
          exact (good.elementary_noFour output member).2 (of_decide_eq_true selected)
        rw [empty, List.length_nil]
      · have newCover := M.section15_current_free_time_coverage S stateMap
          sourceWF.linePathWellFormed allC wf d reader.read reader.port inside
          (positive (S, A) List.mem_cons_self)
        let first : ToyCutReadOutput M d :=
          ⟨current.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true,
            current.toyCutOutputReader wf (M.toyCutStateSelection S stateMap A) true d ∘ reader.read⟩
        have emit : (current.toyCutMacroExecutionReaders wf (M.toyCutStateSelection S stateMap A)
            ([].map (M.toyCutStateSelection S stateMap)) M d reader.read).1 = [first] := by
          simp only [List.map_nil, toyCutMacroExecutionReaders, toyCutExecutionReaders, List.nil_append]
          rfl
        refine ⟨[], ?_⟩
        dsimp only
        rw [emit]
        have shapes := M.section15Trans_actual_free_shapes S stateMap
          sourceWF.linePathWellFormed allC wf A inside
        refine ⟨by simp, by simp, fun impossible => (shape impossible).elim, ?_, ?_, ?_, ?_⟩
        · intro elementary output member
          have equal := List.mem_singleton.mp member
          exact equal ▸ shapes.1.mpr elementary
        · unfold section15RepairedFourCount
          by_cases four : M.PieceIsFour S A
          · have actualFour := shapes.2.1.mpr four
            simp only [first, List.filter_cons, List.filter_nil, decide_eq_true actualFour,
              ite_true, List.length_cons, List.length_nil, ite_eq_left four]
          · have actualNoFour := mt shapes.2.1.mp four
            simp only [first, List.filter_cons, List.filter_nil, decide_eq_false actualNoFour,
              Bool.false_eq_true, ite_false, List.length_nil, ite_eq_right four]
        · intro excluded output member
          have equal := List.mem_singleton.mp member
          subst output
          exact ⟨mt shapes.thirtyThreeB.mp excluded.1, mt shapes.2.2.2.2.mp excluded.2⟩
        · apply cover.append
          intro q member
          obtain ⟨port, form, reads⟩ := newCover q member
          exact ⟨first, List.mem_singleton_self _, port, form, reads⟩
    obtain ⟨cuts, nonempty, bounded, good, elementary, four, exceptions, nextCover⟩ := step
    let selected := M.toyCutStateSelection S stateMap A
    let innerCuts := cuts.map (M.toyCutStateSelection S stateMap)
    let emitted := (current.toyCutMacroExecutionReaders wf selected innerCuts M d reader.read).1
    have laterPositive : ∀ entry ∈ rest, ∀ q ∈ entry.2, 0 < M.pieceDegree entry.1 entry.2 q :=
      fun entry member q contains => positive entry (List.mem_cons_of_mem _ member) q contains
    obtain ⟨final, finalWF, finalMap, finalReader, blocks, blockTrace, finalCover, tree, leaves, endpoint⟩ :=
      ih laterPositive nextCover (current.toyCutOutput_wellFormed wf selected false)
        (M.toyCutStateTransition S stateMap allC wf A) (reader.fixed allC wf A)
    refine ⟨final, finalWF, finalMap, finalReader, emitted :: blocks,
      .cons nonempty bounded good elementary four exceptions blockTrace, ?_, ?_⟩
    · simpa only [List.flatten_cons, List.append_assoc] using finalCover
    · refine ⟨.cut wf selected
        ((current.toyCutOutput wf selected true).section15NativeExecutionTree
          (current.toyCutOutput_wellFormed wf selected true)
          (innerCuts.map (current.toyCutFreeSelection wf selected)) M d
          (current.toyCutOutputReader wf selected true d ∘ reader.read)) tree, ?_, ?_⟩
      · rw [Section15NativeCutTree.leaves, section15NativeExecutionTree_leaves]
        erw [leaves]
        rw [List.flatten_cons]
        simp only [emitted, toyCutMacroExecutionReaders, List.append_assoc]
        rfl
      · exact endpoint

end
end Boltzmann.Molecule.MoleculeData
