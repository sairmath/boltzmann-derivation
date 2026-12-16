module

public import Boltzmann.Estimates.Definition93OriginalAnchoredFiniteDispatch
public import Boltzmann.Molecule.Definition93OriginalOrientedFixedPresentation
public import Boltzmann.Molecule.Definition93OriginalThirtyThreeAEdgeCount
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Native signed RN gain from the actual whole {33A} hypotheses



Locked arXiv:2408.07818v3, Definition8.11/Figure15, printed71, and
the complete Proposition9.3(1) proof, printed78--79. The actual whole
{33A} predicate, original regularity and paper's seven-edge condition
derive the exhaustive two atoms, their unique original bond, the complete
original fixed carrier, literal parent orientation and absence of empty
spectators. No such geometric facts are supplied as additional premises.

The two original fixed ports are chosen before dimension, epsilon, test
and bound. A genuine anchored presentation is only an internal proof
choice. Finite original orientation/kind dispatch bounds the same signed
native ALL-fixed RN function. Exact scheduled-joint choice independence
transfers that conclusion to EVERY supplied original presentation family.
The input Q, all raw labels, signed clocks, original time domain and
epsilon normalization are unchanged. The smallness threshold depends
only on d, the original highest layer and tau, not upsilon, Cstar, Q or B.

This is a pointwise-bounded-test estimate for the actual regular joint
measure and native-volume output essential norm. It does not identify
unrestricted physical Delta, prove a bound at every prescribed fiber,
restrict ambient input AE facts to a singular measure, or close all of
Proposition9.3/9.7/Section6. The other two cases of P9.3 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeASignedNativeGain

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

private theorem edge_anchor {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (side : Side) (slot : Fin 2) (port : M.Port)
    (anchor : (if side = .bottom then presentation.bottomPortAtSlot slot
      else presentation.topPortAtSlot slot) = port) :
    (if side = .bottom then presentation.bottomEdgeAtSlot slot
      else presentation.topEdgeAtSlot slot) = M.portEdge port := by
  cases side <;> exact congrArg M.portEdge anchor

/-- Actual whole {33A} and the paper's seven-edge condition supply every
geometric input to the native signed RN gain. The original fixed labels
are chosen independently of all analytic parameters and presentation choices. -/
theorem exists_original_fixed_ports_signed_native_gain
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (seven : data.incidence.edgeCount = 7) :
    ∃ (F G : data.incidence.Atom) (firstPort secondPort : data.incidence.Port),
      F ≠ G ∧ (∀ atom : data.incidence.Atom, atom = F ∨ atom = G) ∧
      data.incidence.portAtom firstPort = F ∧ data.incidence.portAtom secondPort = G ∧
      data.incidence.edgeForm (data.incidence.portEdge firstPort) = .nonemptyEnd .fixed ∧
      data.incidence.edgeForm (data.incidence.portEdge secondPort) = .nonemptyEnd .fixed ∧
      data.incidence.portEdge firstPort ≠ data.incidence.portEdge secondPort ∧
      (∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges ↔
        edge = data.incidence.portEdge firstPort ∨ edge = data.incidence.portEdge secondPort) ∧
      ∀ (d : ℕ)
        (originalPresentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (schedule : data.incidence.Definition73AtomLinearization)
        (_hd2 : 2 ≤ d) (epsilon : ℝ) (_he : 0 < epsilon) (tau : PositiveLayerWidth)
        (_hsmall : epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d data.layers.bounds.ellHi (tau.1 : ℝ))
        (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
        (Cstar : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
        (_hQ : Measurable Q) (B : ℝ) (_hB : 0 ≤ B) (_bound : ∀ state, |Q state| ≤ B)
        (_support : ∀ state, Q state ≠ 0 →
          (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
        (_paperCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
          ∀ state, Q state ≠ 0 →
            (epsilon ^ (1 - upsilon) ≤
              max ‖(state.1 (data.incidence.portEdge firstPort)).1 -
                  (state.1 (data.incidence.portEdge secondPort)).1‖
                ‖(state.1 (data.incidence.portEdge firstPort)).2 -
                  (state.1 (data.incidence.portEdge secondPort)).2‖ ∨
              epsilon ^ upsilon ≤ |state.2 F - state.2 G|)),
      let originalSource := schedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon
      let boundaryVolume : Measure (Definition73FixedPhaseConfiguration d data.incidence) := volume
      let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        definition73RestrictFixedPhase d data.incidence state.1
      let positiveMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
      let negativeMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
      let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
      let RQ := fun originalFixed => factor *
        ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
          (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
      Measurable RQ ∧ eLpNorm RQ ∞ boundaryVolume ≤
        ENNReal.ofReal (B * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) := by
  obtain ⟨F, G, different, exhaustive, bond, firstSide, secondSide, firstPort,
      secondPort, presentations, firstSlot, secondSlot, parent, bondShape,
      firstAtom, secondAtom, _firstSide, _secondSide, firstFixed, secondFixed,
      firstRead, secondRead, fixedDifferent, fixedShape, firstBond, secondBond⟩ :=
    OriginalOrientedFixedPresentation.exists_oriented_anchored_original_fixed_ports
      data.incidence wellFormed.linePathWellFormed wellFormed.parentAcyclic
      wellFormed.atomsHaveTwoTopPorts wellFormed.atomsHaveTwoBottomPorts regular shape
  have noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd :=
    (OriginalThirtyThreeAEdgeCount.edgeCount_eq_seven_iff_no_empty
      data.incidence wellFormed.linePathWellFormed wellFormed.parentAcyclic regular
      wellFormed.atomsHaveTwoTopPorts wellFormed.atomsHaveTwoBottomPorts shape).mp seven
  have firstEdge := edge_anchor (presentations F) firstSide 0 firstPort firstRead
  have secondEdge := edge_anchor (presentations G) secondSide 1 secondPort secondRead
  have originalFixedShape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = data.incidence.portEdge firstPort ∨ edge = data.incidence.portEdge secondPort := by
    intro edge
    have original := fixedShape edge
    rw [firstEdge, secondEdge] at original
    exact original
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
    firstFixed, secondFixed, fixedDifferent, originalFixedShape, ?_⟩
  intro d originalPresentations schedule hd2 epsilon he tau hsmall upsilon hupsilon
    Cstar Q hQ B hB bound support paperCases
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let boundaryVolume : Measure Boundary := volume
  let reader := fun state : Original => definition73RestrictFixedPhase d data.incidence state.1
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let signedRN := fun choices : data.incidence.Definition73AtomBranchPresentationFamily =>
    let source := schedule.definition73ScheduledRegularJointMeasure (d := d) choices epsilon
    let positive := (source.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
    let negative := (source.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
    fun fixed : Boundary => factor *
      ((positive.rnDeriv boundaryVolume fixed).toReal -
        (negative.rnDeriv boundaryVolume fixed).toReal)
  change Measurable (signedRN originalPresentations) ∧
    eLpNorm (signedRN originalPresentations) ∞ boundaryVolume ≤
      ENNReal.ofReal (B * epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3))
  have anchoredCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      ∀ state : Original, Q state ≠ 0 →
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
  have anchored :=
    OriginalAnchoredFiniteDispatch.measurable_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
      data wellFormed regular shape F G different exhaustive presentations firstSide secondSide
      firstSlot secondSlot bond parent.1 (fun edge form => (bondShape edge).mp form)
      firstBond secondBond fixedShape noEmpty schedule hd2 he tau hsmall upsilon hupsilon
      Cstar Q hQ B hB bound support anchoredCases
  change Measurable (signedRN presentations) ∧
    eLpNorm (signedRN presentations) ∞ boundaryVolume ≤
      ENNReal.ofReal (B * epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) at anchored
  have sameSource :
      schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon =
        schedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon :=
    schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
      wellFormed.linePathWellFormed presentations originalPresentations epsilon
  have sameRN : signedRN presentations = signedRN originalPresentations := by
    dsimp only [signedRN]
    rw [sameSource]
  rw [sameRN] at anchored
  exact anchored

end

end Boltzmann.Molecule.ActualThirtyThreeASignedNativeGain
