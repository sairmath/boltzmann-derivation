module

public import Boltzmann.Molecule.Definition818ActualComponentFixedPartition
public import Boltzmann.Molecule.Definition818ActualTerminalBoundaryCausality

/-!
# Literal retained original fixed edges through actual cut trees

Formalization of the retained-end part of Definition 8.3 and
Remark 8.17, locked arXiv:2408.07818v3, printed pages 68--74.

An ORIGINAL fixed edge is routed to its actual terminal component by
the existing leaf fixed-edge equivalence and, at each cut, the literal
inherited whole-cut edge followed by the actual output partition. The
route is constructed before dimension, fixed parameters or terminal
coordinates are supplied. Its exact coordinate reads the same supplied
original fixed value after every subsequent cut.

All actual complete components remain, including isolated empty edges.
No fullness, all-C, orientation, source, measure or default-coordinate
premise is used. This is retained-edge routing, not a specified new-copy
creation theorem, the singleton-lowest-C printed-bottom identification,
or a native singular composition law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalRetainedFixed

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualComponentFixedPartition ActualComponentProfileDensity
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutFixedData

noncomputable section

/-- Follow an original fixed edge through literal actual output decoders
to the singleton component containing that retained edge. -/
def terminalRetainedFixed {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (original : Definition73FixedEdge data.incidence) :
    Σ terminal : TerminalComponent tree,
      Definition73FixedEdge (terminalData tree terminal).incidence :=
  match tree with
  | .leaf data wellFormed => (fixedSigmaEquiv data wellFormed).symm original
  | .cut selection free fixed =>
      match (generalCutOutputFixedSumEquiv data wellFormed selection).symm
          ((generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
            wellFormed.parentAcyclic selection).symm (Sum.inl original)) with
      | Sum.inl child =>
          let located := terminalRetainedFixed free child
          ⟨Sum.inl located.1, located.2⟩
      | Sum.inr child =>
          let located := terminalRetainedFixed fixed child
          ⟨Sum.inr located.1, located.2⟩

/-- At a leaf the route is the inverse exact component-fixed decoder. -/
theorem terminalRetainedFixed_leaf (data : MoleculeData) (wellFormed : data.WellFormed)
    (original : Definition73FixedEdge data.incidence) :
    terminalRetainedFixed (.leaf data wellFormed) original =
      (fixedSigmaEquiv data wellFormed).symm original := rfl

/-- The cut transition retains the inherited whole-cut identity and
routes through its actual output side, not through a cardinality choice. -/
theorem terminalRetainedFixed_cut
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (selection : Finset data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wellFormed selection true)
      (generalCutOutputData_wellFormed data wellFormed selection true))
    (fixed : CutTree (generalCutOutputData data wellFormed selection false)
      (generalCutOutputData_wellFormed data wellFormed selection false))
    (original : Definition73FixedEdge data.incidence) :
    terminalRetainedFixed (.cut selection free fixed) original =
      match (generalCutOutputFixedSumEquiv data wellFormed selection).symm
          ((generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
            wellFormed.parentAcyclic selection).symm (Sum.inl original)) with
      | Sum.inl child =>
          ⟨Sum.inl (terminalRetainedFixed free child).1,
            (terminalRetainedFixed free child).2⟩
      | Sum.inr child =>
          ⟨Sum.inr (terminalRetainedFixed fixed child).1,
            (terminalRetainedFixed fixed child).2⟩ := rfl

/-- The constructed retained edge reads the SAME original supplied value,
uniformly in dimension and all original-fixed/complete-terminal tuples. -/
theorem terminalFixedParameters_retained
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    ∀ (original : Definition73FixedEdge data.incidence) (d : ℕ)
      (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (inputs : (terminal : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree terminal).incidence),
      terminalFixedParameters tree d originalFixed inputs
        (terminalRetainedFixed tree original).1 (terminalRetainedFixed tree original).2 =
          originalFixed original := by
  induction tree with
  | leaf data wellFormed =>
      intro original d originalFixed inputs
      change originalFixed (fixedEdgeOriginal data wellFormed
          ((fixedSigmaEquiv data wellFormed).symm original).1
          ((fixedSigmaEquiv data wellFormed).symm original).2) = originalFixed original
      exact congrArg originalFixed
        (fixedEdgeOriginal_fixedSigmaEquiv_symm data wellFormed original)
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro original d originalFixed inputs
      let inherited : Definition73FixedEdge
          (generalCutData data wellFormed selection).incidence :=
        (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection).symm (Sum.inl original)
      let outer := (terminalMeasurableEquiv free d).symm
        (fun terminal => inputs (Sum.inl terminal))
      let read : (Σ terminal : TerminalComponent (.cut selection free fixed),
          Definition73FixedEdge
            (terminalData (.cut selection free fixed) terminal).incidence) → PhasePoint d :=
        fun located => terminalFixedParameters (.cut selection free fixed) d
          originalFixed inputs located.1 located.2
      change read (terminalRetainedFixed (.cut selection free fixed) original) =
        originalFixed original
      cases route : (generalCutOutputFixedSumEquiv data wellFormed selection).symm
          inherited with
      | inl child =>
          have wholeRead : generalCutOutputFixedEdge data wellFormed selection true child =
              inherited := by
            calc
              _ = generalCutOutputFixedSumEquiv data wellFormed selection (Sum.inl child) := by
                apply Subtype.ext
                exact (generalCutOutputFixedSumEquiv_inl_val
                  data wellFormed selection child).symm
              _ = inherited := by
                rw [← route]
                exact (generalCutOutputFixedSumEquiv data wellFormed selection).apply_symm_apply
                  inherited
          rw [terminalRetainedFixed_cut, route]
          change terminalFixedParameters free d
              (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
              (fun terminal => inputs (Sum.inl terminal))
              (terminalRetainedFixed free child).1 (terminalRetainedFixed free child).2 =
            originalFixed original
          have freeRead := congrArg
            (fun parameters : Definition73FixedPhaseConfiguration d
                (generalCutOutputData data wellFormed selection true).incidence =>
              parameters child)
            (generalCutOutputFixedParameters_anchored_free data wellFormed selection
              d originalFixed outer)
          calc
            _ = generalCutFreeFixedParameters data wellFormed selection d originalFixed child :=
              ihFree child d
                (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
                (fun terminal => inputs (Sum.inl terminal))
            _ = generalCutOutputFixedParameters data wellFormed selection d true
                (generalCutAnchoredParameters data wellFormed selection d originalFixed outer)
                child := freeRead.symm
            _ = generalCutFixedPhaseFromFree data wellFormed selection d
                originalFixed outer.1 inherited := by
              change generalCutFixedPhaseFromFree data wellFormed selection d originalFixed
                outer.1 (generalCutOutputFixedEdge data wellFormed selection true child) = _
              rw [wholeRead]
            _ = originalFixed original :=
              generalCutFixedPhaseFromFree_original data wellFormed selection d
                originalFixed outer.1 original
      | inr child =>
          have wholeRead : generalCutOutputFixedEdge data wellFormed selection false child =
              inherited := by
            calc
              _ = generalCutOutputFixedSumEquiv data wellFormed selection (Sum.inr child) := by
                apply Subtype.ext
                exact (generalCutOutputFixedSumEquiv_inr_val
                  data wellFormed selection child).symm
              _ = inherited := by
                rw [← route]
                exact (generalCutOutputFixedSumEquiv data wellFormed selection).apply_symm_apply
                  inherited
          rw [terminalRetainedFixed_cut, route]
          let boundary := generalCutOutputFixedParameters data wellFormed selection d false
            (generalCutAnchoredParameters data wellFormed selection d originalFixed outer)
          change terminalFixedParameters fixed d boundary
              (fun terminal => inputs (Sum.inr terminal))
              (terminalRetainedFixed fixed child).1 (terminalRetainedFixed fixed child).2 =
            originalFixed original
          calc
            _ = boundary child :=
              ihFixed child d boundary (fun terminal => inputs (Sum.inr terminal))
            _ = generalCutFixedPhaseFromFree data wellFormed selection d
                originalFixed outer.1 inherited := by
              change generalCutFixedPhaseFromFree data wellFormed selection d originalFixed
                outer.1 (generalCutOutputFixedEdge data wellFormed selection false child) = _
              rw [wholeRead]
            _ = originalFixed original :=
              generalCutFixedPhaseFromFree_original data wellFormed selection d
                originalFixed outer.1 original

end

end Boltzmann.Molecule.ActualTerminalRetainedFixed
