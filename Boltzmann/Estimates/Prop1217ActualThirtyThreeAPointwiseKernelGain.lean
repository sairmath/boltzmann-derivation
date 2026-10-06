module

public import Boltzmann.Estimates.Prop1217AnchoredThirtyThreeAPointwiseKernel
public import Boltzmann.Molecule.ActualThirtyThreeAComponentEdgeCount
public import Boltzmann.Molecule.Definition818ActualTerminalLocalLaws
public import Boltzmann.Molecule.Definition93OriginalOrientedFixedPresentation
public import Boltzmann.Molecule.Definition93OriginalThirtyThreeAEdgeCount
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Actual 33A terminal geometry produces genuine every-boundary native gains

The SAME actual cut tree supplies the complete terminal, its native
well-formedness and seven edges. Its actual whole 33A geometry chooses
both original fixed ports BEFORE dimension, radius and all analytic tests.
Anchored orientation dispatch constructs one true native kernel BEFORE
those tests; actual scheduled-joint choice independence retains the full
source law for ANY supplied original presentations and schedule.

The SAME kernel has genuine Q L1, signed and finite absolute lower-integral
gains at EVERY original fixed tuple, at the original common threshold and
complete real p+3 exponent. No supplied geometric decomposition, source
identity, L1, finite marginal or trace of native-volume AE facts is needed.
This remains a native terminal factory; arbitrary ancestor/recursive-tail
compatibility and physical witness/support production remain open.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem terminal_seven
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ →
      (terminalData tree terminal).incidence.IsRegular →
      (terminalData tree terminal).incidence.edgeCount = 7 := by
  induction tree with
  | leaf data wellFormed =>
      intro terminal shape regular
      exact ActualThirtyThreeAComponentEdgeCount.canonical_singleton_edgeCount_eq_seven
        data wellFormed terminal shape regular
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal shape regular
      cases terminal with
      | inl terminal => exact ihFree terminal shape regular
      | inr terminal => exact ihFixed terminal shape regular

private theorem edge_anchor {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (side : Side) (slot : Fin 2) (port : M.Port)
    (anchor : (if side = .bottom then presentation.bottomPortAtSlot slot
      else presentation.topPortAtSlot slot) = port) :
    (if side = .bottom then presentation.bottomEdgeAtSlot slot
      else presentation.topEdgeAtSlot slot) = M.portEdge port := by
  cases side <;> exact congrArg M.portEdge anchor

/-- Actual terminal 33A geometry produces fixed ports before analytics and
one native joint kernel with true integral gains at EVERY original boundary. -/
theorem q1217_actual_terminal_thirtyThreeA_pointwise_kernel_gain
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (regular : (terminalData tree terminal).incidence.IsRegular) :
    let target := terminalData tree terminal
    ∃ (F G : target.incidence.Atom) (firstPort secondPort : target.incidence.Port),
      F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
      target.incidence.portAtom firstPort = F ∧ target.incidence.portAtom secondPort = G ∧
      target.incidence.edgeForm (target.incidence.portEdge firstPort) = .nonemptyEnd .fixed ∧
      target.incidence.edgeForm (target.incidence.portEdge secondPort) = .nonemptyEnd .fixed ∧
      target.incidence.portEdge firstPort ≠ target.incidence.portEdge secondPort ∧
      (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
        edge = target.incidence.portEdge firstPort ∨ edge = target.incidence.portEdge secondPort) ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∀ (p : target.incidence.Definition73AtomBranchPresentationFamily)
          (schedule : target.incidence.Definition73AtomLinearization),
        ∃ K : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          IsSFiniteKernel K ∧
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂volume) ∧
          ∀ (tau : PositiveLayerWidth),
            epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
              d target.layers.bounds.ellHi (tau.1 : ℝ) →
            ∀ (upsilon : ℝ), (0 < upsilon ∧ upsilon < 1 / 3) →
              ∀ (Cstar : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
                (∀ state, Q state ≠ 0 →
                  (∀ edge : target.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
                  state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau) →
                (target.layers.atomLayer F ≠ target.layers.atomLayer G ∨
                  ∀ state, Q state ≠ 0 →
                    (epsilon ^ (1 - upsilon) ≤
                      max ‖(state.1 (target.incidence.portEdge firstPort)).1 -
                          (state.1 (target.incidence.portEdge secondPort)).1‖
                        ‖(state.1 (target.incidence.portEdge firstPort)).2 -
                          (state.1 (target.incidence.portEdge secondPort)).2‖ ∨
                      epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) →
                let output := fun fixed => definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, Q state ∂K fixed
                let bound := B * epsilon ^ upsilon *
                  |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)
                Measurable output ∧ ∀ fixed, Integrable Q (K fixed) ∧ |output fixed| ≤ bound ∧
                  definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ bound := by
  intro target
  let targetWF : target.WellFormed := terminalWellFormed tree terminal
  obtain ⟨F, G, different, exhaustive, bond, firstSide, secondSide, firstPort,
      secondPort, presentations, firstSlot, secondSlot, parent, bondShape,
      firstAtom, secondAtom, _firstSide, _secondSide, firstFixed, secondFixed,
      firstRead, secondRead, fixedDifferent, fixedShape, firstBond, secondBond⟩ :=
    OriginalOrientedFixedPresentation.exists_oriented_anchored_original_fixed_ports
      target.incidence targetWF.linePathWellFormed targetWF.parentAcyclic
      targetWF.atomsHaveTwoTopPorts targetWF.atomsHaveTwoBottomPorts regular shape
  have noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd :=
    (OriginalThirtyThreeAEdgeCount.edgeCount_eq_seven_iff_no_empty
      target.incidence targetWF.linePathWellFormed targetWF.parentAcyclic regular
      targetWF.atomsHaveTwoTopPorts targetWF.atomsHaveTwoBottomPorts shape).mp (terminal_seven tree terminal shape regular)
  have firstEdge := edge_anchor (presentations F) firstSide 0 firstPort firstRead
  have secondEdge := edge_anchor (presentations G) secondSide 1 secondPort secondRead
  have originalFixedShape : ∀ edge : target.incidence.Edge,
      edge ∈ target.incidence.fixedEndEdges ↔
        edge = target.incidence.portEdge firstPort ∨ edge = target.incidence.portEdge secondPort := by
    intro edge
    have original := fixedShape edge
    rw [firstEdge, secondEdge] at original
    exact original
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
    firstFixed, secondFixed, fixedDifferent, originalFixedShape, ?_⟩
  intro d hd2 epsilon he originalPresentations schedule
  obtain ⟨K, hK, source, gains⟩ := q1217_anchored_thirtyThreeA_pointwise_native_kernel
    target targetWF regular shape F G different exhaustive presentations firstSide secondSide
    firstSlot secondSlot bond parent.1 (fun edge form => (bondShape edge).mp form)
    firstBond secondBond fixedShape noEmpty schedule hd2 he
  refine ⟨K, hK, ?_, ?_⟩
  · intro T hT
    have sameSource := schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
      (d := d) schedule targetWF.linePathWellFormed presentations originalPresentations epsilon
    rw [← sameSource]
    exact source T hT
  · intro tau hsmall upsilon hupsilon Cstar Q hQ B hB bound support paperCases
    have anchoredCases : target.layers.atomLayer F ≠ target.layers.atomLayer G ∨
        ∀ state : Definition73AllEdgeRealAssociatedVariables d target.incidence, Q state ≠ 0 →
          (epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 (if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
                    else (presentations F).topEdgeAtSlot 0)).1 -
                (state.1 (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
                    else (presentations G).topEdgeAtSlot 1)).1‖
              ‖(state.1 (if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
                    else (presentations F).topEdgeAtSlot 0)).2 -
                (state.1 (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
                    else (presentations G).topEdgeAtSlot 1)).2‖ ∨
            epsilon ^ upsilon ≤ |state.2 F - state.2 G|) := by
      simpa only [firstEdge, secondEdge] using paperCases
    exact gains tau hsmall upsilon hupsilon Cstar Q hQ B hB bound support anchoredCases

end

end Boltzmann.HardSphere
