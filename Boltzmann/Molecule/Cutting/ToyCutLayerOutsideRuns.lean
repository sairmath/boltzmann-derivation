module

public import Boltzmann.Molecule.Cutting.ToyCutLayerOutsideInputs
public import Boltzmann.Molecule.Cutting.ToyCutUpComplete
public import Boltzmann.Molecule.Cutting.ToyCutDownComplete
public import Boltzmann.Molecule.Cutting.ToyCutGoodOutputsSource

/-!
# Complete actual UP and DOWN runs on the saved outside molecules

The sequence first saves the actual free output of the closed window, then
performs a whole upper-carrier free cut of the fixed remainder. UP acts on
that second free output. DOWN subsequently acts on the saved second fixed
output, not on UP's terminal remainder. The emitted elementary list below
is the ordered concatenation of their actual outputs and excludes the saved
window molecule. Both runs retain readers from the same original source
and their goodness statements use the same original support.

Remark 11.25(1), printed page 123, refers to the operation described in
Definition 12.14, Option 1(i), printed page 145: the whole upper carrier is
first cut as free, followed by UP and then DOWN on the saved lower carrier.
This theorem retains that explicit macro cut. It neither asserts equivalence
to a sequence omitting that cut nor proves the original cross-bond lower
bound in Proposition 11.24. NoTwo remains an explicit source assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- The same actual two-cut outputs admit complete upper UP and saved lower
DOWN runs. Their original action witnesses give ordered elementary outputs,
exact four/thirty-three count sums, common-source goodness and its exact
good-thirty-three count, and two empty component remainders. -/
theorem toyCutLayerOutside_exists_complete_actual (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule) (hfull : data.IsFull)
    (h104 : data.incidence.NoTwoOvSegments)
    (lower upper : AtomLayer data.layers.bounds) (horder : lower.val ≤ upper.val)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support) :
    let W := data.layers.toySelectedAtoms lower upper
    let H := data.layers.toyUpperAtoms upper data.layers.bounds.top
    let high := data.toyCutSecondOutput hdata W H true
    let low := data.toyCutSecondOutput hdata W H false
    let highWF := data.toyCutSecondOutput_wellFormed hdata W H true
    let lowWF := data.toyCutSecondOutput_wellFormed hdata W H false
    let highC := data.toyCutSecondOutput_isCMolecule hdata hC W H true
    let lowC := data.toyCutSecondOutput_isCMolecule hdata hC W H false
    ∃ upSteps upFin upOps downSteps downFin downOps,
      high.incidence.ToyUpRun high.incidence.initialUpState upSteps upFin ∧
      upFin.remaining = ∅ ∧
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) upSteps upOps ∧
      low.incidence.ToyDownRun low.incidence.toyReverse.initialUpState downSteps downFin ∧
      downFin.remaining = ∅ ∧
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) downSteps downOps ∧
      let actualHigh := high.incidence.toyCutMainActions highC Finset.univ high highWF
        high.incidence.toyCutInitialStateMap upOps
      let actualLow := low.incidence.toyCutMainActions lowC Finset.univ low lowWF
        low.incidence.toyCutInitialStateMap downOps
      let decoratedHigh := high.incidence.toyCutMainActionsReaders highC Finset.univ
        high highWF high.incidence.toyCutInitialStateMap upOps data.incidence d
        (data.toyCutSecondOutputReader hdata W H true d)
      let decoratedLow := low.incidence.toyCutMainActionsReaders lowC Finset.univ
        low lowWF low.incidence.toyCutInitialStateMap downOps data.incidence d
        (data.toyCutSecondOutputReader hdata W H false d)
      (∀ output ∈ actualHigh.outputs ++ actualLow.outputs,
        output.WellFormed ∧
        output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        Nat.card output.incidence.MoleculeComponent = 1 ∧
        output.incidence.emptyEndEdges = ∅) ∧
      ((actualHigh.outputs ++ actualLow.outputs).filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length =
          high.incidence.toyUpCount high.incidence.PieceIsFour upSteps +
          low.incidence.toyReverse.toyUpCount low.incidence.PieceIsFour downSteps ∧
      ((actualHigh.outputs ++ actualLow.outputs).filter fun output => decide
        (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length =
          high.incidence.toyUpCount high.incidence.PieceIsThirtyThree upSteps +
          low.incidence.toyReverse.toyUpCount low.incidence.PieceIsThirtyThree downSteps ∧
      IsEmpty actualHigh.remainder.incidence.MoleculeComponent ∧
      IsEmpty actualLow.remainder.incidence.MoleculeComponent ∧
      Nat.card actualHigh.remainder.incidence.MoleculeComponent = 0 ∧
      Nat.card actualLow.remainder.incidence.MoleculeComponent = 0 ∧
      actualHigh.remainder.incidence.emptyEndEdges = ∅ ∧
      actualLow.remainder.incidence.emptyEndEdges = ∅ ∧
      (decoratedHigh.1 ++ decoratedLow.1).map Sigma.fst =
        actualHigh.outputs ++ actualLow.outputs ∧
      (∀ output ∈ decoratedHigh.1 ++ decoratedLow.1,
        output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ) ∧
      ((decoratedHigh.1 ++ decoratedLow.1).filter fun output => decide
        (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ)).length =
        high.incidence.toyUpCount high.incidence.PieceIsThirtyThree upSteps +
        low.incidence.toyReverse.toyUpCount low.incidence.PieceIsThirtyThree downSteps := by
  dsimp only
  let W := data.layers.toySelectedAtoms lower upper
  let H := data.layers.toyUpperAtoms upper data.layers.bounds.top
  let high := data.toyCutSecondOutput hdata W H true
  let low := data.toyCutSecondOutput hdata W H false
  have inputs := data.toyCutLayerOutside_actual_inputs hdata hC hfull h104
    lower upper horder d epsilon support hgood
  obtain ⟨highWF, highC, high104, highEmpty, highGood⟩ := inputs.1 true
  obtain ⟨lowWF, lowC, low104, lowEmpty, lowGood⟩ := inputs.1 false
  obtain ⟨upSteps, upFin, upOps, upRun, upDone, upPaired, upResult⟩ :=
    high.toyCutUp_exists_complete_actual highWF highC highWF.atomsHaveTwoTopPorts
      highWF.atomsHaveTwoBottomPorts high104 inputs.2.1 highEmpty d epsilon
      (data.toyCutSecondOutputReader hdata W H true d '' support) highGood
  obtain ⟨downSteps, downFin, downOps, downRun, downDone, downPaired, downResult⟩ :=
    low.toyCutDown_exists_complete_actual lowWF lowC lowWF.atomsHaveTwoTopPorts
      lowWF.atomsHaveTwoBottomPorts low104 inputs.2.2 lowEmpty d epsilon
      (data.toyCutSecondOutputReader hdata W H false d '' support) lowGood
  obtain ⟨_, upOutputs, upFour, upThree, _, _, upTerminal, upCard, upNoEmpty⟩ := upResult
  obtain ⟨_, downOutputs, downFour, downThree, _, _, downTerminal, downCard,
    downNoEmpty⟩ := downResult
  have upGood := high.toyCutUp_actual_good_outputs_source highWF highC
    data.incidence d epsilon (data.toyCutSecondOutputReader hdata W H true d)
    support highGood upRun upPaired
  have downGood := low.toyCutDown_actual_good_outputs_source lowWF lowC
    data.incidence d epsilon (data.toyCutSecondOutputReader hdata W H false d)
    support lowGood downRun downPaired
  have upForget := high.incidence.toyCutMainActionsReaders_forget highC Finset.univ
    high highWF high.incidence.toyCutInitialStateMap upOps data.incidence d
    (data.toyCutSecondOutputReader hdata W H true d)
  have downForget := low.incidence.toyCutMainActionsReaders_forget lowC Finset.univ
    low lowWF low.incidence.toyCutInitialStateMap downOps data.incidence d
    (data.toyCutSecondOutputReader hdata W H false d)
  refine ⟨upSteps, upFin, upOps, downSteps, downFin, downOps,
    upRun, upDone, upPaired, downRun, downDone, downPaired, ?_⟩
  refine ⟨?_, ?_, ?_, upTerminal, downTerminal, upCard, downCard, upNoEmpty,
    downNoEmpty, ?_, ?_, ?_⟩
  · intro output member
    rcases List.mem_append.mp member with hu | hl
    · exact upOutputs output hu
    · exact downOutputs output hl
  · rw [List.filter_append, List.length_append, upFour, downFour]
  · rw [List.filter_append, List.length_append, upThree, downThree]
  · rw [List.map_append]
    exact congrArg₂ (fun x y : List MoleculeData => x ++ y)
      (congrArg Prod.fst upForget) (congrArg Prod.fst downForget)
  · intro output member shape
    rcases List.mem_append.mp member with hu | hl
    · exact upGood.1 output hu shape
    · exact downGood.1 output hl shape
  · rw [List.filter_append, List.length_append, upGood.2, downGood.2]

end Boltzmann.Molecule.MoleculeData
