module

public import Boltzmann.Estimates.Section14ActualNativeCases
public import Boltzmann.Estimates.Section14NativeLocalizedInput
public import Boltzmann.Estimates.Section14NativeCaseRealTests
public import Boltzmann.Molecule.Section14NativeTerminalSupport

/-!
# Actual localized Choice 2 inputs on the native terminal carrier

This is the Section 14.3 consumer of the constructed bottom-cell pieces:
Point 4, the actual Choice 2 tally and the finite near/far partition now
produce one family of supported native tests. Each test retains the full
original D, the original input majorant, every terminal contact and the
terminal clock/position/velocity support. Its good count belongs to the
same tally whose actual native terminals are used. Their normalized sum
is the original regularized density at every observation phase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical MeasureTheory RawIncidence HardSphere Kinetic RetainedFixedTopDisintegration
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalAllEdgeOrigin ActualTerminalLocalLaws
open scoped NNReal ENNReal
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- The actual localized original input yields the supported native
subcases with all cluster gains and exact normalized density, using the
same physical Choice 2 tree. All support conclusions are constructed. -/
theorem physical_choice_two_localized_native_witness_cases
    {d N : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) {gamma : RawTrajectory d N} {physicalTime : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma physicalTime)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    let n := Fintype.card M.data.incidence.DeletedCluster
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member) hasAtom
      member.2.2.1 (member.1.trans member.2.1.symm)
    ∀ (beta : ℝ), 0 ≤ beta → ∀ (V : Finset boundary.data.incidence.Edge),
    ∀ (schedule : boundary.data.incidence.Definition73AtomLinearization) (tau : PositiveLayerWidth)
      (layer : ℕ), (∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer) →
      ∀ (speed spatialRadius : ℝ), 0 ≤ speed →
      ∀ (centers : boundary.data.incidence.BottomEnd → Position d)
        (q : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence → ℝ≥0∞), Measurable q →
      (∀ state, q state ≠ 0 → state.2 ∈ definition73RealAssociatedTimeDomain boundary.data.layers tau ∧
        (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
        ∀ edge : boundary.data.incidence.BottomEnd, ‖(state.1 edge.1).1 - centers edge‖ ≤ spatialRadius) →
      (∀ state, q state ≤ ∏ edge : boundary.data.incidence.BottomEnd, ENNReal.ofReal (Real.exp
        (-(if edge.1 ∈ V then Boltzmann.layerBeta p.L beta (p.ell - 1) - (beta / (100000 * (p.L : ℝ))) / 2
          else beta - (beta / (100000 * (p.L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2))) →
    let radius := (M.data.incidence.atomCount : ℝ) * (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius
    let edgeCenters := fun edge : data.incidence.Edge => centers
      (boundary.wellFormed.lineEndWellFormed.bottomEndOf (boundary.data.incidence.lineOfEdge
        (Section14RootSegment.originalEdge root ((Section14RootSegment.edgeNaming root).symm edge))))
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ _pairs : (q : Q) → Section14FirstPairWitness data.incidence (blocks (index q)).steps
        (first q).port (second q).port,
      ∃ (tally : data.incidence.proposition1217Tally) (qCase : (Q → Fin 2) → Definition94Variables d data.incidence → ℝ),
      tally.start = Finset.univ ∧
      tally.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧
      (∀ q, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first q).port)
        (data.incidence.portEdge (second q).port)) ∧ tally.fourCount = 0 ∧
      (∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      (∀ branch, Measurable (qCase branch)) ∧
      (∀ branch state, 0 ≤ qCase branch state ∧ |qCase branch state| ≤ 1) ∧
      (∀ branch state, ENNReal.ofReal (qCase branch state) ≤ q (Section14RootSegment.stateRecover root state)) ∧
      (∀ branch state, qCase branch state ≠ 0 →
        (∀ atom, state ∈ (Section14RootSegment.presentations root original atom).definition73RegularContactStateSet epsilon) ∧
        ∀ k, state ∈ nearFarCases d data.incidence epsilon (data.incidence.portEdge (first k).port)
          (data.incidence.portEdge (second k).port) (branch k)) ∧
      (∀ branch state, qCase branch state ≠ 0 →
        (Section14RootSegment.stateRecover root state).2 ∈ definition73RealAssociatedTimeDomain boundary.data.layers tau ∧
        ∀ edge : data.incidence.Edge, ‖(state.1 edge).1 - edgeCenters edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed) ∧
      (∀ branch, Fintype.card Q ≤
        (GoodnessContext.mk epsilon (Function.support (qCase branch)) data.links data.layers).goodCount
          (data.incidence.section14RecordedPieces tally.steps)) ∧
      (∀ (query : ℝ) (phase : PhasePoint d),
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d boundary.data.incidence epsilon) *
          (∑ branch : Q → Fin 2,
            ∫⁻ state, ENNReal.ofReal |qCase branch state| ∂retainedFixedTopKernel (Section14RootSegment.schedule root schedule)
              (Section14RootSegment.incidence_linePathWellFormed root boundary.wellFormed.linePathWellFormed
                boundary.wellFormed.parentAcyclic) (Section14RootSegment.presentations root original)
              epsilon (fun _ => freeTransport (-query) phase)) =
        M.section14RegularizedRetainedDensity member.2.2.2.1 (section14_exact_T_connected member) hasAtom
          schedule original epsilon query q phase) ∧
      let tree := q1217ActualNativeCutSpine data wf (tally.steps.map Prod.snd)
      (∀ terminal : TerminalComponent tree,
        (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
          (terminalData tree terminal).incidence.atomCount = 0) ∧
      ∀ branch state, qCase branch state ≠ 0 → ∀ terminal : TerminalComponent tree,
        let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
        (∀ atom, value ∈ (terminalPresentations tree (Section14RootSegment.presentations root original) terminal atom).definition73RegularContactStateSet epsilon) ∧
        value.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
        ∀ edge : (terminalData tree terminal).incidence.Edge,
          ‖(value.1 edge).1 - edgeCenters (terminalOriginalEdge tree terminal edge)‖ ≤ radius ∧
            ‖(value.1 edge).2‖ ≤ speed := by
  intro data boundary root original Q n wf beta betaNonnegative V schedule tau layer singleLayer speed spatialRadius nonnegativeSpeed
    centers q measurableQ sourceSupport gaussian radius edgeCenters
  obtain ⟨native, measurableNative, nativeDominated, nativeSupport, nativeDensity⟩ :=
    M.section14_localized_native_input member.2.2.2.1 (section14_exact_T_connected member) hasAtom
      schedule original positive tau layer singleLayer nonnegativeSpeed spatialRadius centers q measurableQ sourceSupport
  obtain ⟨blocks, index, first, second, pairWitnesses, tally, qCase, start, record, notSame, four, shapes, measurableCase, dominated, caseSupport, good, integral,
      terminals, _ordered⟩ :=
    physical_choice_two_native_witness_cases M member hasAtom positive reduction presentations contacts schedule native measurableNative
  obtain ⟨test, measurableTest, bounded, same, _sameSupport, sameIntegral⟩ :=
    Section14RootSegment.native_case_real_tests root (lt_of_lt_of_le p.ell_positive p.ell_le_L)
      ((Nat.sub_le p.ell 1).trans p.ell_le_L) betaNonnegative V qCase measurableCase
      (fun branch state => ((dominated branch state).trans (nativeDominated state)).trans (gaussian _))
  have nonzeroCase (branch state) (nonzero : test branch state ≠ 0) : qCase branch state ≠ 0 := by
    intro zero
    apply nonzero
    have zeroReal : ENNReal.ofReal (test branch state) = 0 := (same branch state).trans zero
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp zeroReal) (bounded branch state).1
  have nonzeroNative (branch state) (nonzero : test branch state ≠ 0) : native state ≠ 0 :=
    ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (nonzeroCase branch state nonzero)) (dominated branch state))
  refine ⟨blocks, index, first, second, pairWitnesses, tally, test, start, record, notSame, four, shapes, measurableTest, bounded, ?_, ?_,
    (fun branch state nonzero => nativeSupport state (nonzeroNative branch state nonzero)), ?_, ?_, terminals, ?_⟩
  · intro branch state
    rw [same]
    exact (dominated branch state).trans (nativeDominated state)
  · intro branch state nonzero
    obtain ⟨copied, selected⟩ := caseSupport branch state (nonzeroCase branch state nonzero)
    refine ⟨?_, selected⟩
    obtain ⟨originalState, contact, rfl⟩ := copied
    exact Section14RootSegment.stateCopy_regularContact root original epsilon originalState contact
  · intro branch
    exact (good branch).trans (section14_goodCount_restrict epsilon
      (fun state nonzero => nonzeroCase branch state nonzero) data.links data.layers _)
  · intro query phase
    simp_rw [sameIntegral]
    rw [← integral (fun _ => freeTransport (-query) phase)]
    exact nativeDensity query phase
  · intro branch state nonzero
    exact Section14RootSegment.localized_case_terminal_support boundary.data boundary.wellFormed root
      member.2.2.1 (member.1.trans member.2.1.symm)
      (q1217ActualNativeCutSpine data wf (tally.steps.map Prod.snd)) original epsilon tau edgeCenters radius speed
      state (caseSupport branch state (nonzeroCase branch state nonzero)).1
      (nativeSupport state (nonzeroNative branch state nonzero)).1
      (nativeSupport state (nonzeroNative branch state nonzero)).2

/-- The existing reference API projects the SAME physical pair witnesses. -/
theorem physical_choice_two_localized_native_reference_cases
    {d N : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) {gamma : RawTrajectory d N} {physicalTime : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma physicalTime)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    let n := Fintype.card M.data.incidence.DeletedCluster
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member) hasAtom
      member.2.2.1 (member.1.trans member.2.1.symm)
    ∀ (beta : ℝ), 0 ≤ beta → ∀ (V : Finset boundary.data.incidence.Edge),
    ∀ (schedule : boundary.data.incidence.Definition73AtomLinearization) (tau : PositiveLayerWidth)
      (layer : ℕ), (∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer) →
      ∀ (speed spatialRadius : ℝ), 0 ≤ speed →
      ∀ (centers : boundary.data.incidence.BottomEnd → Position d)
        (q : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence → ℝ≥0∞), Measurable q →
      (∀ state, q state ≠ 0 → state.2 ∈ definition73RealAssociatedTimeDomain boundary.data.layers tau ∧
        (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
        ∀ edge : boundary.data.incidence.BottomEnd, ‖(state.1 edge.1).1 - centers edge‖ ≤ spatialRadius) →
      (∀ state, q state ≤ ∏ edge : boundary.data.incidence.BottomEnd, ENNReal.ofReal (Real.exp
        (-(if edge.1 ∈ V then Boltzmann.layerBeta p.L beta (p.ell - 1) - (beta / (100000 * (p.L : ℝ))) / 2
          else beta - (beta / (100000 * (p.L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2))) →
    let radius := (M.data.incidence.atomCount : ℝ) * (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius
    let edgeCenters := fun edge : data.incidence.Edge => centers
      (boundary.wellFormed.lineEndWellFormed.bottomEndOf (boundary.data.incidence.lineOfEdge
        (Section14RootSegment.originalEdge root ((Section14RootSegment.edgeNaming root).symm edge))))
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ (tally : data.incidence.proposition1217Tally) (qCase : (Q → Fin 2) → Definition94Variables d data.incidence → ℝ),
      tally.start = Finset.univ ∧
      tally.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧
      (∀ q, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first q).port)
        (data.incidence.portEdge (second q).port)) ∧ tally.fourCount = 0 ∧
      (∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      (∀ branch, Measurable (qCase branch)) ∧
      (∀ branch state, 0 ≤ qCase branch state ∧ |qCase branch state| ≤ 1) ∧
      (∀ branch state, ENNReal.ofReal (qCase branch state) ≤ q (Section14RootSegment.stateRecover root state)) ∧
      (∀ branch state, qCase branch state ≠ 0 →
        (∀ atom, state ∈ (Section14RootSegment.presentations root original atom).definition73RegularContactStateSet epsilon) ∧
        ∀ k, state ∈ nearFarCases d data.incidence epsilon (data.incidence.portEdge (first k).port)
          (data.incidence.portEdge (second k).port) (branch k)) ∧
      (∀ branch state, qCase branch state ≠ 0 →
        (Section14RootSegment.stateRecover root state).2 ∈ definition73RealAssociatedTimeDomain boundary.data.layers tau ∧
        ∀ edge : data.incidence.Edge, ‖(state.1 edge).1 - edgeCenters edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed) ∧
      (∀ branch, Fintype.card Q ≤
        (GoodnessContext.mk epsilon (Function.support (qCase branch)) data.links data.layers).goodCount
          (data.incidence.section14RecordedPieces tally.steps)) ∧
      (∀ (query : ℝ) (phase : PhasePoint d),
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d boundary.data.incidence epsilon) *
          (∑ branch : Q → Fin 2,
            ∫⁻ state, ENNReal.ofReal |qCase branch state| ∂retainedFixedTopKernel (Section14RootSegment.schedule root schedule)
              (Section14RootSegment.incidence_linePathWellFormed root boundary.wellFormed.linePathWellFormed
                boundary.wellFormed.parentAcyclic) (Section14RootSegment.presentations root original)
              epsilon (fun _ => freeTransport (-query) phase)) =
        M.section14RegularizedRetainedDensity member.2.2.2.1 (section14_exact_T_connected member) hasAtom
          schedule original epsilon query q phase) ∧
      let tree := q1217ActualNativeCutSpine data wf (tally.steps.map Prod.snd)
      (∀ terminal : TerminalComponent tree,
        (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
          (terminalData tree terminal).incidence.atomCount = 0) ∧
      ∀ branch state, qCase branch state ≠ 0 → ∀ terminal : TerminalComponent tree,
        let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
        (∀ atom, value ∈ (terminalPresentations tree (Section14RootSegment.presentations root original) terminal atom).definition73RegularContactStateSet epsilon) ∧
        value.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
        ∀ edge : (terminalData tree terminal).incidence.Edge,
          ‖(value.1 edge).1 - edgeCenters (terminalOriginalEdge tree terminal edge)‖ ≤ radius ∧
            ‖(value.1 edge).2‖ ≤ speed := by
  intro data boundary root original Q n wf beta betaNonnegative V schedule tau layer singleLayer speed spatialRadius nonnegativeSpeed
    centers q measurableQ sourceSupport gaussian radius edgeCenters
  obtain ⟨blocks, index, first, second, _pairs, tally, test, start, record, notSame, four, shapes,
      measurableTest, bounded, dominated, caseSupport, supported, good, integral, terminals, terminalSupport⟩ :=
    physical_choice_two_localized_native_witness_cases M member hasAtom positive reduction presentations contacts
      beta betaNonnegative V schedule tau layer singleLayer speed spatialRadius nonnegativeSpeed
      centers q measurableQ sourceSupport gaussian
  exact ⟨blocks, index, first, second, tally, test, start, record, notSame, four, shapes,
    measurableTest, bounded, dominated, caseSupport, supported, good, integral, terminals, terminalSupport⟩

/-- The existing localized real-case result projects the SAME observable
and reference family; its public statement remains unchanged. -/
theorem physical_choice_two_localized_native_cases
    {d N : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) {gamma : RawTrajectory d N} {physicalTime : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma physicalTime)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member) hasAtom
      member.2.2.1 (member.1.trans member.2.1.symm)
    ∀ (beta : ℝ), 0 ≤ beta → ∀ (V : Finset boundary.data.incidence.Edge),
    ∀ (schedule : boundary.data.incidence.Definition73AtomLinearization) (tau : PositiveLayerWidth)
      (layer : ℕ), (∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer) →
      ∀ (speed spatialRadius : ℝ), 0 ≤ speed →
      ∀ (centers : boundary.data.incidence.BottomEnd → Position d)
        (q : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence → ℝ≥0∞), Measurable q →
      (∀ state, q state ≠ 0 → state.2 ∈ definition73RealAssociatedTimeDomain boundary.data.layers tau ∧
        (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
        ∀ edge : boundary.data.incidence.BottomEnd, ‖(state.1 edge.1).1 - centers edge‖ ≤ spatialRadius) →
      (∀ state, q state ≤ ∏ edge : boundary.data.incidence.BottomEnd, ENNReal.ofReal (Real.exp
        (-(if edge.1 ∈ V then Boltzmann.layerBeta p.L beta (p.ell - 1) - (beta / (100000 * (p.L : ℝ))) / 2
          else beta - (beta / (100000 * (p.L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2))) →
    let radius := (M.data.incidence.atomCount : ℝ) * (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius
    let edgeCenters := fun edge : data.incidence.Edge => centers
      (boundary.wellFormed.lineEndWellFormed.bottomEndOf (boundary.data.incidence.lineOfEdge
        (Section14RootSegment.originalEdge root ((Section14RootSegment.edgeNaming root).symm edge))))
    ∃ (tally : data.incidence.proposition1217Tally)
      (qCase : (Q → Fin 2) → Definition94Variables d data.incidence → ℝ),
      tally.start = Finset.univ ∧ tally.fourCount = 0 ∧
      (∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      (∀ branch, Measurable (qCase branch)) ∧
      (∀ branch state, 0 ≤ qCase branch state ∧ |qCase branch state| ≤ 1) ∧
      (∀ branch state, ENNReal.ofReal (qCase branch state) ≤ q (Section14RootSegment.stateRecover root state)) ∧
      (∀ branch state, qCase branch state ≠ 0 →
        (Section14RootSegment.stateRecover root state).2 ∈ definition73RealAssociatedTimeDomain boundary.data.layers tau ∧
        ∀ edge : data.incidence.Edge, ‖(state.1 edge).1 - edgeCenters edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed) ∧
      (∀ branch, Fintype.card Q ≤
        (GoodnessContext.mk epsilon (Function.support (qCase branch)) data.links data.layers).goodCount
          (data.incidence.section14RecordedPieces tally.steps)) ∧
      (∀ (query : ℝ) (phase : PhasePoint d),
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d boundary.data.incidence epsilon) *
          (∑ branch : Q → Fin 2,
            ∫⁻ state, ENNReal.ofReal |qCase branch state| ∂retainedFixedTopKernel (Section14RootSegment.schedule root schedule)
              (Section14RootSegment.incidence_linePathWellFormed root boundary.wellFormed.linePathWellFormed
                boundary.wellFormed.parentAcyclic) (Section14RootSegment.presentations root original)
              epsilon (fun _ => freeTransport (-query) phase)) =
        M.section14RegularizedRetainedDensity member.2.2.2.1 (section14_exact_T_connected member) hasAtom
          schedule original epsilon query q phase) ∧
      let tree := q1217ActualNativeCutSpine data wf (tally.steps.map Prod.snd)
      (∀ terminal : TerminalComponent tree,
        (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
          (terminalData tree terminal).incidence.atomCount = 0) ∧
      ∀ branch state, qCase branch state ≠ 0 → ∀ terminal : TerminalComponent tree,
        let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
        (∀ atom, value ∈ (terminalPresentations tree (Section14RootSegment.presentations root original) terminal atom).definition73RegularContactStateSet epsilon) ∧
        value.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
        ∀ edge : (terminalData tree terminal).incidence.Edge,
          ‖(value.1 edge).1 - edgeCenters (terminalOriginalEdge tree terminal edge)‖ ≤ radius ∧
            ‖(value.1 edge).2‖ ≤ speed := by
  intro data boundary root original Q wf beta betaNonnegative V schedule tau layer singleLayer speed spatialRadius nonnegativeSpeed
    centers q measurableQ sourceSupport gaussian radius edgeCenters
  obtain ⟨blocks, index, first, second, tally, test, start, _, _, four, shapes,
      measurableTest, bounded, dominated, _, supported, good, integral, terminals, terminalSupport⟩ :=
    physical_choice_two_localized_native_reference_cases M member hasAtom positive reduction presentations contacts
      beta betaNonnegative V schedule tau layer singleLayer speed spatialRadius nonnegativeSpeed
      centers q measurableQ sourceSupport gaussian
  exact ⟨tally, test, start, four, shapes, measurableTest, bounded, dominated, supported,
    good, integral, terminals, terminalSupport⟩

end
end Boltzmann.Molecule.Section14ClusterPieces
