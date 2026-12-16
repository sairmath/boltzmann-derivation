module

public import Boltzmann.Molecule.Definition818ActualCutTreeFinalComponentOrder
public import Boltzmann.Molecule.Definition818ActualComponentProductCoordinates

/-!
# Literal associated coordinates of all actual terminal components

Formalization of the representation step of Definition 8.16
and equation (8.7), locked arXiv:2408.07818v3, printed page 74.

The existing actual CutTree is retained. At a leaf the chart is the actual
complete-component chart; at a cut it is the actual free/fixed output
chart followed by the two child charts. The dependent terminal carrier
therefore includes isolated empty edges and all signed real clocks.
The final chart uses the EXISTING terminalEquivFin and orderedTerminalData,
not a new enumeration or a family chosen only by cardinality.

There are no measure, evaluator, source-factorization, all-C, fullness,
fixed-end orientation, dimension-positivity or epsilon hypotheses here.
Copied fixed parameters are not extra integrated coordinates. Their
causal readers and dependent ordered evaluation remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalCoordinateChart

open Classical MeasureTheory ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualComponentCarrierPartition
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume

noncomputable section

/-- Reassemble and split the literal associated coordinates at every
actual terminal component, recursively through the actual cut charts. -/
def terminalMeasurableEquiv {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    Definition73RealAssociatedVariables d data.incidence ≃ᵐ
      ((terminal : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree terminal).incidence) :=
  match tree with
  | .leaf data wellFormed =>
      ActualComponentProductCoordinates.associatedMeasurableEquiv data wellFormed d
  | .cut selection free fixed =>
      (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d).trans
        ((MeasurableEquiv.prodCongr
          (terminalMeasurableEquiv free d) (terminalMeasurableEquiv fixed d)).trans
          (MeasurableEquiv.sumPiEquivProdPi
            (fun terminal : TerminalComponent (.cut selection free fixed) =>
              Definition73RealAssociatedVariables d
                (terminalData (.cut selection free fixed) terminal).incidence)).symm)

/-- The leaf is exactly its already constructed actual component chart. -/
theorem terminalMeasurableEquiv_leaf (data : MoleculeData)
    (wellFormed : data.WellFormed) (d : ℕ) :
    terminalMeasurableEquiv (.leaf data wellFormed) d =
      ActualComponentProductCoordinates.associatedMeasurableEquiv data wellFormed d := rfl

/-- Inverse leaf coordinates use the SAME actual component reassembly. -/
theorem terminalMeasurableEquiv_symm_leaf (data : MoleculeData)
    (wellFormed : data.WellFormed) (d : ℕ)
    (input : (component : data.incidence.MoleculeComponent) →
      Definition73RealAssociatedVariables d
        (componentRestrictionData data wellFormed {component}).incidence) :
    (terminalMeasurableEquiv (.leaf data wellFormed) d).symm input =
      (ActualComponentProductCoordinates.associatedMeasurableEquiv
        data wellFormed d).symm input := rfl

/-- A terminal leaf phase is the literal original integrated edge,
including edges in atom-free components. -/
theorem terminalMeasurableEquiv_leaf_phase (data : MoleculeData)
    (wellFormed : data.WellFormed) (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (component : data.incidence.MoleculeComponent)
    (edge : Definition73StarEdge
      (componentRestrictionData data wellFormed {component}).incidence) :
    (terminalMeasurableEquiv (.leaf data wellFormed) d input component).1 edge =
      input.1 (starSigmaEquiv data wellFormed ⟨component, edge⟩) :=
  ActualComponentProductCoordinates.associatedMeasurableEquiv_phase
    data wellFormed d input component edge

/-- A terminal leaf time is the same original atom's signed real time. -/
theorem terminalMeasurableEquiv_leaf_time (data : MoleculeData)
    (wellFormed : data.WellFormed) (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (component : data.incidence.MoleculeComponent)
    (atom : (componentRestrictionData data wellFormed {component}).incidence.Atom) :
    (terminalMeasurableEquiv (.leaf data wellFormed) d input component).2 atom =
      input.2 (atomSigmaEquiv data wellFormed ⟨component, atom⟩) :=
  ActualComponentProductCoordinates.associatedMeasurableEquiv_time
    data wellFormed d input component atom

section Cut

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wellFormed selection true)
    (generalCutOutputData_wellFormed data wellFormed selection true))
  (fixed : CutTree (generalCutOutputData data wellFormed selection false)
    (generalCutOutputData_wellFormed data wellFormed selection false)) (d : ℕ)

/-- A free terminal reads the actual free output, then its own child chart. -/
theorem terminalMeasurableEquiv_inl
    (input : Definition73RealAssociatedVariables d data.incidence)
    (terminal : TerminalComponent free) :
    terminalMeasurableEquiv (.cut selection free fixed) d input (Sum.inl terminal) =
      terminalMeasurableEquiv free d
        (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1
        terminal := rfl

/-- A fixed terminal reads the actual fixed output, then its own child chart. -/
theorem terminalMeasurableEquiv_inr
    (input : Definition73RealAssociatedVariables d data.incidence)
    (terminal : TerminalComponent fixed) :
    terminalMeasurableEquiv (.cut selection free fixed) d input (Sum.inr terminal) =
      terminalMeasurableEquiv fixed d
        (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).2
        terminal := rfl

/-- Inverse terminal coordinates restore BOTH exact child states before
applying the original actual cut reassembly. -/
theorem terminalMeasurableEquiv_symm_cut
    (input : (terminal : TerminalComponent (.cut selection free fixed)) →
      Definition73RealAssociatedVariables d
        (terminalData (.cut selection free fixed) terminal).incidence) :
    (terminalMeasurableEquiv (.cut selection free fixed) d).symm input =
      (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d).symm
        ((terminalMeasurableEquiv free d).symm (fun terminal => input (Sum.inl terminal)),
          (terminalMeasurableEquiv fixed d).symm (fun terminal => input (Sum.inr terminal))) := rfl

end Cut

/-- The exact same terminal family, reindexed by the existing global
free-before-fixed order and its literal orderedTerminalData. -/
def orderedTerminalMeasurableEquiv {data : MoleculeData}
    {wellFormed : data.WellFormed} (tree : CutTree data wellFormed) (d : ℕ) :
    Definition73RealAssociatedVariables d data.incidence ≃ᵐ
      ((index : Fin (terminalCount tree)) →
        Definition73RealAssociatedVariables d (orderedTerminalData tree index).incidence) :=
  (terminalMeasurableEquiv tree d).trans
    (MeasurableEquiv.piCongrLeft
      (fun terminal : TerminalComponent tree =>
        Definition73RealAssociatedVariables d (terminalData tree terminal).incidence)
      (terminalEquivFin tree).symm).symm

/-- Every ordered coordinate is the terminal selected by the actual
inverse enumeration, with no transport to a different molecule. -/
theorem orderedTerminalMeasurableEquiv_apply {data : MoleculeData}
    {wellFormed : data.WellFormed} (tree : CutTree data wellFormed) (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (index : Fin (terminalCount tree)) :
    orderedTerminalMeasurableEquiv tree d input index =
      terminalMeasurableEquiv tree d input ((terminalEquivFin tree).symm index) := rfl

/-- The inverse ordered chart first transports by the SAME dependent
enumeration, then uses the actual terminal reassembly. -/
theorem orderedTerminalMeasurableEquiv_symm_apply {data : MoleculeData}
    {wellFormed : data.WellFormed} (tree : CutTree data wellFormed) (d : ℕ)
    (input : (index : Fin (terminalCount tree)) →
      Definition73RealAssociatedVariables d (orderedTerminalData tree index).incidence) :
    (orderedTerminalMeasurableEquiv tree d).symm input =
      (terminalMeasurableEquiv tree d).symm
        (MeasurableEquiv.piCongrLeft
          (fun terminal : TerminalComponent tree =>
            Definition73RealAssociatedVariables d (terminalData tree terminal).incidence)
          (terminalEquivFin tree).symm input) := rfl

/-- At a terminal's exact rank the state is unchanged. Heterogeneous
equality records precisely the data equality orderedTerminalData_rank. -/
theorem orderedTerminalMeasurableEquiv_rank {data : MoleculeData}
    {wellFormed : data.WellFormed} (tree : CutTree data wellFormed) (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (terminal : TerminalComponent tree) :
    HEq (orderedTerminalMeasurableEquiv tree d input (terminalEquivFin tree terminal))
      (terminalMeasurableEquiv tree d input terminal) := by
  change HEq
    (terminalMeasurableEquiv tree d input
      ((terminalEquivFin tree).symm (terminalEquivFin tree terminal)))
    (terminalMeasurableEquiv tree d input terminal)
  exact congr_arg_heq _ ((terminalEquivFin tree).symm_apply_apply terminal)

/-- Reassembling any complete ordered tuple restores every supplied
terminal state at its literal inverse-ranked data. -/
theorem orderedTerminalMeasurableEquiv_symm_readback {data : MoleculeData}
    {wellFormed : data.WellFormed} (tree : CutTree data wellFormed) (d : ℕ)
    (input : (index : Fin (terminalCount tree)) →
      Definition73RealAssociatedVariables d (orderedTerminalData tree index).incidence)
    (index : Fin (terminalCount tree)) :
    terminalMeasurableEquiv tree d
        ((orderedTerminalMeasurableEquiv tree d).symm input)
        ((terminalEquivFin tree).symm index) = input index :=
  congrArg (fun output => output index)
    ((orderedTerminalMeasurableEquiv tree d).apply_symm_apply input)

end

end Boltzmann.Molecule.ActualTerminalCoordinateChart
