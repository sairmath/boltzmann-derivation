module

public import Boltzmann.Molecule.Definition818ActualTerminalCoordinateChart
public import Boltzmann.Molecule.Definition812GeneralCutFreeFixedParameters
public import Boltzmann.Molecule.Definition818ActualComponentProfileDensity

/-!
# Actual terminal fixed parameters depend only on earlier terminal coordinates

Formalization of Definition 8.16 and Remark 8.17, printed page 74.
The actual copied boundary at a fixed child uses the reconstructed SAME
free terminal tuple. Every free terminal precedes every fixed terminal;
induction proves that future/current coordinates cannot affect the current
terminal fixed tuple. Leaf fixed values are inherited from the original
fixed input, not independently sampled. Empty-edge components remain.

This is a coordinate causality theorem, not a native singular measure law
or a claim that dependent terminal measures form an independent product.
It does not yet identify each copied end with a literal earlier terminal
edge/bond in Remark 8.17; the inherited singleton-lowest-C printed-bottom
anchor correspondence remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalBoundaryCausality

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualComponentProfileDensity
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutOrderedCoordinates

noncomputable section

/-- Actual inherited/copied fixed tuples at every literal terminal. -/
def terminalFixedParameters {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : ∀ terminal : TerminalComponent tree,
      Definition73RealAssociatedVariables d (terminalData tree terminal).incidence) :
    ∀ terminal : TerminalComponent tree,
      Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence :=
  match tree with
  | .leaf data wellFormed => fun component =>
      fixedRestriction data wellFormed d originalFixed component
  | .cut selection free fixed => fun terminal =>
      match terminal with
      | .inl value =>
          terminalFixedParameters free d
            (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
            (fun part => inputs (.inl part)) value
      | .inr value =>
          terminalFixedParameters fixed d
            (generalCutOutputFixedParameters data wellFormed selection d false
              (generalCutAnchoredParameters data wellFormed selection d originalFixed
                ((terminalMeasurableEquiv free d).symm (fun part => inputs (.inl part)))))
            (fun part => inputs (.inr part)) value

/-- At a leaf, fixed parameters do not inspect any integrated coordinate. -/
theorem terminalFixedParameters_leaf
    (data : MoleculeData) (wellFormed : data.WellFormed) (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : ∀ terminal : TerminalComponent (.leaf data wellFormed),
      Definition73RealAssociatedVariables d
        (terminalData (.leaf data wellFormed) terminal).incidence)
    (component : data.incidence.MoleculeComponent) :
    terminalFixedParameters (.leaf data wellFormed) d originalFixed inputs component =
      fixedRestriction data wellFormed d originalFixed component := rfl

/-- Agreement on all STRICTLY earlier coordinates suffices for the SAME
current fixed tuple. Current/future terminal coordinates are not used. -/
theorem terminalFixedParameters_eq_of_prefix
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    ∀ (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (left right : ∀ terminal : TerminalComponent tree,
        Definition73RealAssociatedVariables d (terminalData tree terminal).incidence)
      (terminal : TerminalComponent tree),
      (∀ earlier, terminalEquivFin tree earlier < terminalEquivFin tree terminal →
        left earlier = right earlier) →
      terminalFixedParameters tree d originalFixed left terminal =
        terminalFixedParameters tree d originalFixed right terminal := by
  induction tree with
  | leaf data wellFormed =>
      intro originalFixed left right terminal _
      rfl
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro originalFixed left right terminal agreement
      cases terminal with
      | inl terminal =>
          change terminalFixedParameters free d
              (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
              (fun part => left (.inl part)) terminal =
            terminalFixedParameters free d
              (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
              (fun part => right (.inl part)) terminal
          apply ihFree
          intro earlier before
          apply agreement (.inl earlier)
          change (terminalEquivFin free earlier).val < (terminalEquivFin free terminal).val
          exact before
      | inr terminal =>
          have freeEqual : (fun part => left (Sum.inl part)) =
              (fun part => right (Sum.inl part)) := by
            funext part
            exact agreement (.inl part) (free_before_fixed selection free fixed part terminal)
          change terminalFixedParameters fixed d
              (generalCutOutputFixedParameters data wellFormed selection d false
                (generalCutAnchoredParameters data wellFormed selection d originalFixed
                  ((terminalMeasurableEquiv free d).symm (fun part => left (.inl part)))))
              (fun part => left (.inr part)) terminal =
            terminalFixedParameters fixed d
              (generalCutOutputFixedParameters data wellFormed selection d false
                (generalCutAnchoredParameters data wellFormed selection d originalFixed
                  ((terminalMeasurableEquiv free d).symm (fun part => right (.inl part)))))
              (fun part => right (.inr part)) terminal
          rw [freeEqual]
          apply ihFixed
          intro earlier before
          apply agreement (.inr earlier)
          change terminalCount free + (terminalEquivFin fixed earlier).val <
            terminalCount free + (terminalEquivFin fixed terminal).val
          exact Nat.add_lt_add_left before _

end

end Boltzmann.Molecule.ActualTerminalBoundaryCausality
