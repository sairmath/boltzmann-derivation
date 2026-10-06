module

public import Boltzmann.Estimates.Section92HistoricalFixedPrefix
public import Boltzmann.Estimates.Section92HistoricalTerminalLeafReadback
public import Boltzmann.Estimates.Prop1217ActualNonweakTallyBAtomicReaders
public import Boltzmann.Molecule.ActualRawTerminalFreeDescent
public import Boltzmann.Molecule.Definition73FullRegularAssociatedMeasure

/-!
# The produced historical B carrier is an original native terminal

The B producer calculates its false-prefix stage, takes the actual free
cut and restricts to the bond's complete component. Embed that exact
component into the existing chronological native spine. Its reader is
the produced historical reader on every original full state, including
every clock. The whole-tree terminal and the historical carrier are not
identified by a standalone AE source square.

This is the source readback needed before the B kernel can be consumed in
the original PLUS integral. It does not assert a native fiber source law
or the still missing complete qualified-word analytic rate.
The tree here is calculated from the same tally. Binding a produced
LegalWord leaf and its deletion trace to this tree remains a separate
actual combinatorial input, not an equality assumed in these proofs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92HistoricalAtomicTerminal

open Classical MeasureTheory Boltzmann.Molecule HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open Section14CausalNearEnvelope ActualNativeKeptFreeReadback ActualRawTerminalFreeDescent
open Section92HistoricalFixedPrefix Section92HistoricalTerminalLeafReadback

noncomputable section

/-- The produced atomic complete component is a genuine free terminal of
the next actual cut, with exactly the composed original reader. -/
theorem exists_current_free_atomic_terminal
    {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d)
    (A : Finset original.incidence.Atom) (rest : List (Finset original.incidence.Atom))
    (carrier : q164ActualBAtomicCarrier
      (generalCutOutputData stage.data stage.wf
        (Finset.univ.filter (fun a => stage.atomMap a ∈ A)) true)
      (generalCutOutputData_wellFormed stage.data stage.wf
        (Finset.univ.filter (fun a => stage.atomMap a ∈ A)) true)) :
    let tree := historicalContinuationTree stage (A :: rest)
    let selection := Finset.univ.filter (fun a => stage.atomMap a ∈ A)
    ∃ terminal : TerminalComponent tree,
      terminalData tree terminal = carrier.data ∧
      ∀ state : Definition73AllEdgeRealAssociatedVariables d original.incidence,
        HEq (originalRead tree d terminal (stage.rawReader state))
          (carrier.read (q1217ActualOutputState stage.data stage.wf selection true d
            (stage.rawReader state))) := by
  dsimp only
  rw [historicalContinuationTree_cons]
  let selection := Finset.univ.filter (fun a => stage.atomMap a ∈ A)
  let output := generalCutOutputData stage.data stage.wf selection true
  let outputWf := generalCutOutputData_wellFormed stage.data stage.wf selection true
  let free := CutTree.leaf output outputWf
  let fixed := historicalContinuationTree (stage.next A) rest
  let component := output.incidence.moleculeComponentOfEdge carrier.bond
  refine ⟨Sum.inl component, rfl, ?_⟩
  intro state
  have raw := original_free_leaf_reader_eq_component_pullback stage.data stage.wf
    selection fixed d (stage.rawReader state) component
  change originalRead (.cut selection free fixed) d (Sum.inl component)
      (stage.rawReader state) =
    carrier.read (freeReader stage.data stage.wf selection d (stage.rawReader state)) at raw
  unfold freeReader at raw
  rw [historical_current_output_reader] at raw
  exact heq_of_eq raw

private theorem tally_selections_at (data : MoleculeData)
    (T : data.incidence.proposition1217Tally) (j : Fin T.steps.length) :
    T.steps.map Prod.snd =
      (T.steps.take j.val).map Prod.snd ++
        ((T.steps.get j).2 :: (T.steps.drop (j.val + 1)).map Prod.snd) := by
  have split := List.take_append_drop j.val T.steps
  rw [List.drop_eq_getElem_cons j.isLt] at split
  have mapped := congrArg (List.map Prod.snd) split
  simpa only [List.map_append, List.map_cons, List.get_eq_getElem] using mapped.symm

/-- The SAME recorded B carrier occurs in the entire original native
spine. Its canonical data and every complete-state read are produced,
without a successful-source or arbitrary fixed-fiber hypothesis. -/
theorem exists_historical_B_atomic_terminal_readback {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    let carrier := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo
      T start j shape
    ∃ terminal : TerminalComponent tree,
      terminalData tree terminal = carrier.data ∧
      ∀ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
        HEq (originalRead tree d terminal state)
          (q164ActualHistoricalBAtomicReader (d := d) data wf regular noTwo
            T start j shape state) := by
  dsimp only
  let initial := q164ActualFixedStageData.initial data wf d
  let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
  let prior := (T.steps.take j.val).map Prod.snd
  let A := (T.steps.get j).2
  let rest := (T.steps.drop (j.val + 1)).map Prod.snd
  let carrier := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo
    T start j shape
  have stageEq : prior.foldl
      (fun current : q164ActualFixedStageData data d => fun B => current.next B) initial = stage :=
    historicalStageOfTally_fold data wf T j.val
  have prefixResult := exists_actual_fixed_prefix_terminal_embedding initial prior (A :: rest)
  dsimp only at prefixResult
  rw [stageEq] at prefixResult
  obtain ⟨embed, preserved⟩ := prefixResult
  obtain ⟨terminal, carrierData, carrierReader⟩ :=
    exists_current_free_atomic_terminal stage A rest carrier
  rw [← historicalContinuationTree_initial data wf d (T.steps.map Prod.snd),
    tally_selections_at data T j]
  refine ⟨embed terminal, (preserved terminal).1.trans carrierData, ?_⟩
  intro state
  have read := ((preserved terminal).2 state).trans (carrierReader state)
  exact read

/-- Pull the independently constructed direct B state back through the
already produced exact atomic edge and atom equivalences. This keeps all
signed clocks and phases; it is not a new target source measure. -/
def directBAtomicReadback {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let carrier := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo
      T start j shape
    Definition73AllEdgeRealAssociatedVariables d carrier.data.incidence :=
  (fun edge => (q164ActualDirectBAtomicReader (d := d) data wf regular noTwo
      T start j shape state).1
    (q164ActualHistoricalDirectBAtomicEdgeEquiv (d := d) data wf regular noTwo
      T start j shape edge),
   fun atom => (q164ActualDirectBAtomicReader (d := d) data wf regular noTwo
      T start j shape state).2
    (q164ActualHistoricalDirectBAtomicAtomEquiv (d := d) data wf regular noTwo
      T start j shape atom))

/-- The genuine historical/direct reader square holds in the ORIGINAL
full associated measure, through its existing all-edge chart and choice
independence. No ambient null set is restricted to a fixed fiber. -/
theorem ae_original_full_historical_B_eq_direct {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    ∀ᵐ input ∂schedule.definition73FullRegularAssociatedMeasure
        (d := d) full wf.linePathWellFormed presentations epsilon,
      q164ActualHistoricalBAtomicReader (d := d) data wf regular noTwo T start j shape
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) input) =
        directBAtomicReadback data wf regular noTwo T start j shape
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) input) := by
  have mapped := schedule.definition73FullRegularAssociatedMeasure_map_allEdge
    (d := d) full wf.linePathWellFormed presentations epsilon
  have choices := schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (d := d) (ActualNativeFreeSpine.canonicalSchedule wf) wf.linePathWellFormed
    presentations (ActualNativeFreeSpine.canonicalFamily wf) epsilon
  have same : (schedule.definition73FullRegularAssociatedMeasure
      (d := d) full wf.linePathWellFormed presentations epsilon).map
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) =
      ActualNativeFreeSpine.actualSource data wf d epsilon := mapped.trans choices
  have square := q164_actual_historical_direct_B_atomic_source_ae_square
    (d := d) data wf regular noTwo T start j shape epsilon
  rw [← same] at square
  have original := ae_of_ae_map
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).measurable.aemeasurable
    square
  filter_upwards [original] with input reader
  apply Prod.ext
  · funext edge
    exact (reader.1 edge).symm
  · funext atom
    exact (reader.2 atom).symm

/-- The genuine full-tree B terminal consumes that original-measure
square. The resulting equality is on the same original PLUS input law,
before any future fixed-root kernel application. -/
theorem exists_original_full_B_terminal_direct_readback {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    let carrier := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo
      T start j shape
    ∃ terminal : TerminalComponent tree,
      terminalData tree terminal = carrier.data ∧
      ∀ᵐ input ∂schedule.definition73FullRegularAssociatedMeasure
          (d := d) full wf.linePathWellFormed presentations epsilon,
        HEq (originalRead tree d terminal
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) input))
          (directBAtomicReadback data wf regular noTwo T start j shape
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) input)) := by
  obtain ⟨terminal, sameData, sameReader⟩ := exists_historical_B_atomic_terminal_readback
    (d := d) data wf regular noTwo T start j shape
  refine ⟨terminal, sameData, ?_⟩
  filter_upwards [ae_original_full_historical_B_eq_direct data wf full regular noTwo
    T start j shape schedule presentations epsilon] with input reader
  exact (sameReader _).trans (heq_of_eq reader)

end

end Boltzmann.Estimates.Section92HistoricalAtomicTerminal
