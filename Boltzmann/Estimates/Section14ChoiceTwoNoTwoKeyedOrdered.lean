module

public import Boltzmann.Estimates.Section14ChoiceTwoNoTwoKeyedCases
public import Boltzmann.Estimates.Section14NativeLocalizedInput
public import Boltzmann.Estimates.Section14NativeCaseRealTests
public import Boltzmann.Molecule.Section14NativeTerminalSupport
public import Boltzmann.Estimates.Section14LocalizedNativeIntegrable
public import Boltzmann.Estimates.Section14SelectedOrderedGain
public import Boltzmann.Estimates.Section14SelectedUniformThreshold

/-!
# Localized, integrable and ordered Choice 2 cases keyed on NoTwo

Locked source: arXiv:2408.07818v3, Section 14.3 Points 2--5 and (14.28),
printed pages 169--171. NoTwo-keyed forms of the published localized native
cases (Section14ActualLocalizedNativeCases), their integrable form
(Section14ActualCaseIntegrable), the selected ordered gain
(Section14ActualSelectedOrderedCases) and the uniform-threshold ordered cases,
their log absorption and the all-case branch payment
(Section14ActualUniformOrderedCases). Each statement is the published one with
the realizing trajectory, its horizon and its contact certificate replaced by
`NoTwoOvSegments` of the original exact T molecule; each proof is the published
proof routed through `Section14ChoiceTwoNoTwoKeyedCases`. The same tally, case
family, density identity, thresholds and exponents are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
noncomputable section

section Localized
open Classical MeasureTheory RawIncidence HardSphere Kinetic RetainedFixedTopDisintegration
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalAllEdgeOrigin ActualTerminalLocalLaws
open scoped NNReal ENNReal

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- NoTwo-keyed `physical_choice_two_localized_native_witness_cases`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_localized_native_witness_cases
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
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
    noTwo_choice_two_native_witness_cases M member hasAtom positive noTwo presentations schedule native measurableNative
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

/-- NoTwo-keyed `physical_choice_two_localized_native_reference_cases`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_localized_native_reference_cases
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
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
    noTwo_choice_two_localized_native_witness_cases M member hasAtom positive noTwo presentations
      beta betaNonnegative V schedule tau layer singleLayer speed spatialRadius nonnegativeSpeed
      centers q measurableQ sourceSupport gaussian
  exact ⟨blocks, index, first, second, tally, test, start, record, notSame, four, shapes,
    measurableTest, bounded, dominated, caseSupport, supported, good, integral, terminals, terminalSupport⟩

/-- NoTwo-keyed `physical_choice_two_localized_native_cases`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_localized_native_cases
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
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
    noTwo_choice_two_localized_native_reference_cases M member hasAtom positive noTwo presentations
      beta betaNonnegative V schedule tau layer singleLayer speed spatialRadius nonnegativeSpeed
      centers q measurableQ sourceSupport gaussian
  exact ⟨tally, test, start, four, shapes, measurableTest, bounded, dominated, supported,
    good, integral, terminals, terminalSupport⟩

end Localized

section Integrable
open Classical MeasureTheory RawIncidence HardSphere Kinetic RetainedFixedTopDisintegration
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalAllEdgeOrigin ActualTerminalLocalLaws
open scoped NNReal ENNReal

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- NoTwo-keyed `physical_choice_two_localized_native_integrable_cases`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_localized_native_integrable_cases
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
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
      (∀ branch state, qCase branch state ≠ 0 → ∀ terminal : TerminalComponent tree,
        let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
        (∀ atom, value ∈ (terminalPresentations tree (Section14RootSegment.presentations root original) terminal atom).definition73RegularContactStateSet epsilon) ∧
        value.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
        ∀ edge : (terminalData tree terminal).incidence.Edge,
          ‖(value.1 edge).1 - edgeCenters (terminalOriginalEdge tree terminal edge)‖ ≤ radius ∧
            ‖(value.1 edge).2‖ ≤ speed) ∧
      ∀ (query : ℝ) (phase : PhasePoint d),
      let mu := retainedFixedTopKernel (Section14RootSegment.schedule root schedule)
        (Section14RootSegment.incidence_linePathWellFormed root boundary.wellFormed.linePathWellFormed
          boundary.wellFormed.parentAcyclic) (Section14RootSegment.presentations root original)
        epsilon (fun _ => freeTransport (-query) phase)
      (∀ branch, Integrable (qCase branch) mu ∧
        (∫⁻ state, ENNReal.ofReal |qCase branch state| ∂mu) < ⊤) ∧
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d boundary.data.incidence epsilon) *
        (∑ branch : Q → Fin 2, ENNReal.ofReal (∫ state, qCase branch state ∂mu)) =
        M.section14RegularizedRetainedDensity member.2.2.2.1 (section14_exact_T_connected member)
          hasAtom schedule original epsilon query q phase ∧
      M.section14RegularizedRetainedDensity member.2.2.2.1 (section14_exact_T_connected member)
        hasAtom schedule original epsilon query q phase < ⊤ := by
  intro data boundary root original Q _n _wf beta betaNonnegative V schedule tau layer singleLayer
    speed spatialRadius nonnegativeSpeed centers q measurableQ sourceSupport gaussian _radius _edgeCenters
  obtain ⟨blocks, index, first, second, pairs, tally, qCase, start, record, notSame,
      four, shapes, measurableCase, bounded, dominated, caseSupport, localized,
      good, density, terminalShapes, terminalSupport⟩ :=
    noTwo_choice_two_localized_native_witness_cases M member hasAtom positive noTwo presentations
      beta betaNonnegative V schedule tau layer singleLayer speed spatialRadius nonnegativeSpeed
      centers q measurableQ sourceSupport gaussian
  refine ⟨blocks, index, first, second, pairs, tally, qCase, start, record, notSame,
    four, shapes, measurableCase, bounded, dominated, caseSupport, localized, good, density,
    terminalShapes, terminalSupport, ?_⟩
  intro query phase mu
  have integrable (branch : Q → Fin 2) : Integrable (qCase branch) mu ∧
      (∫⁻ state, ENNReal.ofReal |qCase branch state| ∂mu) < ⊤ :=
    M.section14_localized_native_test_integrable member.2.2.2.1 (section14_exact_T_connected member)
      hasAtom schedule original hd positive tau (qCase branch) (measurableCase branch)
      1 (fun state => (bounded branch state).2) _ _ speed
      (localized branch) (freeTransport (-query) phase)
  refine ⟨integrable, ?_, ?_⟩
  · rw [← density query phase]
    apply congrArg (fun value : ℝ≥0∞ =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d boundary.data.incidence epsilon) * value)
    apply Finset.sum_congr rfl
    intro branch _member
    calc
      _ = ∫⁻ state, ENNReal.ofReal (qCase branch state) ∂mu :=
        ofReal_integral_eq_lintegral_ofReal (integrable branch).1
          (Filter.Eventually.of_forall (fun state => (bounded branch state).1))
      _ = _ := lintegral_congr fun state => by rw [abs_of_nonneg (bounded branch state).1]
  · rw [← density query phase]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.sum_lt_top.mpr (fun branch _member => (integrable branch).2)

end Integrable

section Selected
open Classical MeasureTheory ProbabilityTheory RawIncidence HardSphere Kinetic RetainedFixedTopDisintegration
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalAllEdgeOrigin ActualTerminalLocalLaws ActualTerminalAtomPartition
open Section14TerminalTest Section14SelectedNativeIntegration
open scoped NNReal ENNReal

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- NoTwo-keyed `physical_choice_two_actual_selected_ordered_cases`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_actual_selected_ordered_cases
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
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
    ∀ (schedule : boundary.data.incidence.Definition73AtomLinearization) (tau : PositiveLayerWidth),
      ∀ (speed spatialRadius : ℝ), 0 ≤ speed →
      ∀ (centers : boundary.data.incidence.BottomEnd → Position d)
        (q : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence → ℝ≥0∞), Measurable q →
      (∀ state, q state ≠ 0 → state.2 ∈ definition73RealAssociatedTimeDomain boundary.data.layers tau ∧
        (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
        ∀ edge : boundary.data.incidence.BottomEnd, ‖(state.1 edge.1).1 - centers edge‖ ≤ spatialRadius) →
      (∀ state, q state ≤ ∏ edge : boundary.data.incidence.BottomEnd, ENNReal.ofReal (Real.exp
        (-(if edge.1 ∈ V then Boltzmann.layerBeta p.L beta (p.ell - 1) - (beta / (100000 * (p.L : ℝ))) / 2
          else beta - (beta / (100000 * (p.L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2))) →
    let radius := (M.data.incidence.atomCount : ℝ) * (2 * (((p.ell : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius
    let edgeCenters := fun edge : data.incidence.Edge => centers
      (boundary.wellFormed.lineEndWellFormed.bottomEndOf (boundary.data.incidence.lineOfEdge
        (Section14RootSegment.originalEdge root ((Section14RootSegment.edgeNaming root).symm edge))))
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ pairs : (q : Q) → Section14FirstPairWitness data.incidence (blocks (index q)).steps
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
      (∀ branch state, qCase branch state ≠ 0 → ∀ terminal : TerminalComponent tree,
        let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
        (∀ atom, value ∈ (terminalPresentations tree (Section14RootSegment.presentations root original) terminal atom).definition73RegularContactStateSet epsilon) ∧
        value.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
        ∀ edge : (terminalData tree terminal).incidence.Edge,
          ‖(value.1 edge).1 - edgeCenters (terminalOriginalEdge tree terminal edge)‖ ≤ radius ∧
            ‖(value.1 edge).2‖ ≤ speed) ∧
      let rho := (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ)
      ∃ refs : (i : Q) → Section14FreeReference data.incidence (blocks (index i)).steps,
      ∀ branch : Q → Fin 2,
        let chosen := fun i => terminalOfOriginalAtom tree
          (if branch i = 0 then (refs i).creator else (pairs i).firstAtom)
        Function.Injective chosen ∧ (Finset.univ.image chosen).card = Fintype.card Q ∧
          rho / (10 * (p.recollisionCap : ℝ)) ≤ ((Finset.univ.image chosen).card : ℝ) ∧
      ∃ order : List Q, order.Nodup ∧ (∀ i, i ∈ order) ∧
        order.Pairwise (fun i j => terminalEquivFin tree (chosen i) < terminalEquivFin tree (chosen j)) ∧
      ∃ (nativePresentations : (i : Q) → (terminalData tree (chosen i)).incidence.Definition73AtomBranchPresentationFamily)
        (source : (i : Q) → Kernel
          (Definition73FixedPhaseConfiguration d (terminalData tree (chosen i)).incidence)
          (Definition73AllEdgeRealAssociatedVariables d (terminalData tree (chosen i)).incidence)),
      (∀ i : Q,
        let target := terminalData tree (chosen i)
        let schedule := (terminalWellFormed tree (chosen i)).parentAcyclic.definition73AtomLinearization
        IsSFiniteKernel (source i) ∧
        (∀ test : Definition73FixedPhaseConfiguration d target.incidence ×
            Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
          Measurable test →
          (∫⁻ state, test (definition73RestrictFixedPhase d target.incidence state.1, state)
            ∂schedule.definition73ScheduledRegularJointMeasure (nativePresentations i) epsilon) =
            ∫⁻ fixed, ∫⁻ state, test (fixed, state) ∂source i fixed ∂volume) ∧
        (∀ fixed, ∀ᵐ state ∂source i fixed,
          definition73RestrictFixedPhase d target.incidence state.1 = fixed)) ∧
      ∀ (_smallLog : epsilon ≤ Real.exp (-1)),
        epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
          (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
        (∀ i, epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d (terminalData tree (chosen i)).layers.bounds.ellHi (tau.1 : ℝ)) →
      ∀ (Cx Cv : ℝ), radius ≤ |Real.log epsilon| ^ Cx → speed ≤ |Real.log epsilon| ^ Cv →
      ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
        orderedIntegral tree d chosen epsilon source fixed order
          (fun state => ENNReal.ofReal |qCase branch state|) inputs ≤
          ENNReal.ofReal (epsilon ^ (initialLinkUpsilon d * rho / (10 * (p.recollisionCap : ℝ))) *
            |Real.log epsilon| ^ ((((d : ℝ) + 1) * max 0 Cv + 4) * Fintype.card Q)) := by
  intro data boundary root original Q n wf beta betaNonnegative V schedule tau
    speed spatialRadius nonnegativeSpeed centers q measurableQ sourceSupport gaussian radius edgeCenters
  have singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = p.ell := by
    intro atom
    have bounds := Finset.mem_Icc.mp (M.data.layers.atomLayer atom).2
    exact Nat.le_antisymm (bounds.2.trans_eq member.2.1) (member.1.ge.trans bounds.1)
  obtain ⟨blocks, index, first, second, pairs, tally, qCase, start, record, notSame,
      four, shapes, measurableCase, bounded, dominated, caseSupport, localized,
      good, density, terminalShapes, terminalSupport, _integrable⟩ :=
    noTwo_choice_two_localized_native_integrable_cases M member hasAtom (by omega) positive noTwo presentations
      beta betaNonnegative V schedule tau p.ell singleLayer speed spatialRadius nonnegativeSpeed
      centers q measurableQ sourceSupport gaussian
  refine ⟨blocks, index, first, second, pairs, tally, qCase, start, record, notSame,
    four, shapes, measurableCase, bounded, dominated, caseSupport, localized, good, density,
    terminalShapes, terminalSupport, ?_⟩
  intro rho
  have allowed : ∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
      data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
      data.incidence.PieceIsThirtyThreeA entry.1 entry.2 := by
    intro entry occurs
    rcases shapes entry occurs with two | three | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inr pair))
  obtain ⟨refs, families⟩ := physical_choice_two_selected_ordered_gain M member hasAtom blocks tally start
    record allowed index first second notSame pairs (Section14RootSegment.presentations root original)
  refine ⟨refs, ?_⟩
  intro branch chosen
  obtain ⟨distinct, cardinal, count, order, nodup, covers, ordered, factory⟩ := families branch
  obtain ⟨nativePresentations, source, sourceLaw, gain⟩ := factory d hd epsilon positive
  refine ⟨distinct, cardinal, count, order, nodup, covers, ordered,
    nativePresentations, source, sourceLaw, ?_⟩
  intro smallLog smallNear smallFar Cx Cv radiusWithin speedWithin fixed inputs
  apply gain tau smallLog smallNear smallFar Cx Cv
    (fun i edge => edgeCenters (terminalOriginalEdge _ (chosen i) edge)) (qCase branch)
    (measurableCase branch) (bounded branch) _ _ _ fixed inputs
  · intro i state nonzero
    have support := terminalSupport branch state nonzero (chosen i)
    refine ⟨support.2.1, ?_⟩
    intro edge
    exact ⟨((support.2.2 edge).1).trans radiusWithin, ((support.2.2 edge).2).trans speedWithin⟩
  · intro state nonzero
    exact (caseSupport branch state nonzero).1
  · intro i state nonzero
    exact (caseSupport branch state nonzero).2 i

end Selected

section Uniform
open Classical MeasureTheory ProbabilityTheory RawIncidence HardSphere Kinetic RetainedFixedTopDisintegration
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalAllEdgeOrigin ActualTerminalLocalLaws ActualTerminalAtomPartition
open Section14TerminalTest Section14SelectedNativeIntegration
open scoped NNReal ENNReal

private theorem terminal_ellHi {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).layers.bounds.ellHi = data.layers.bounds.ellHi := by
  induction tree with
  | leaf data wf => intro terminal; rfl
  | @cut data wf selection free fixed ihFree ihFixed =>
    intro terminal
    cases terminal with
    | inl terminal => exact ihFree terminal
    | inr terminal => exact ihFixed terminal

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- NoTwo-keyed `physical_choice_two_actual_uniform_ordered_cases`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_actual_uniform_ordered_cases
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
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
    ∀ (schedule : boundary.data.incidence.Definition73AtomLinearization) (tau : PositiveLayerWidth),
      ∀ (speed spatialRadius : ℝ), 0 ≤ speed →
      ∀ (centers : boundary.data.incidence.BottomEnd → Position d)
        (q : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence → ℝ≥0∞), Measurable q →
      (∀ state, q state ≠ 0 → state.2 ∈ definition73RealAssociatedTimeDomain boundary.data.layers tau ∧
        (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
        ∀ edge : boundary.data.incidence.BottomEnd, ‖(state.1 edge.1).1 - centers edge‖ ≤ spatialRadius) →
      (∀ state, q state ≤ ∏ edge : boundary.data.incidence.BottomEnd, ENNReal.ofReal (Real.exp
        (-(if edge.1 ∈ V then Boltzmann.layerBeta p.L beta (p.ell - 1) - (beta / (100000 * (p.L : ℝ))) / 2
          else beta - (beta / (100000 * (p.L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2))) →
    let radius := (M.data.incidence.atomCount : ℝ) * (2 * (((p.ell : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius
    let edgeCenters := fun edge : data.incidence.Edge => centers
      (boundary.wellFormed.lineEndWellFormed.bottomEndOf (boundary.data.incidence.lineOfEdge
        (Section14RootSegment.originalEdge root ((Section14RootSegment.edgeNaming root).symm edge))))
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ pairs : (q : Q) → Section14FirstPairWitness data.incidence (blocks (index q)).steps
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
      (∀ branch state, qCase branch state ≠ 0 → ∀ terminal : TerminalComponent tree,
        let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
        (∀ atom, value ∈ (terminalPresentations tree (Section14RootSegment.presentations root original) terminal atom).definition73RegularContactStateSet epsilon) ∧
        value.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
        ∀ edge : (terminalData tree terminal).incidence.Edge,
          ‖(value.1 edge).1 - edgeCenters (terminalOriginalEdge tree terminal edge)‖ ≤ radius ∧
            ‖(value.1 edge).2‖ ≤ speed) ∧
      let rho := (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ)
      ∃ refs : (i : Q) → Section14FreeReference data.incidence (blocks (index i)).steps,
      ∀ branch : Q → Fin 2,
        let chosen := fun i => terminalOfOriginalAtom tree
          (if branch i = 0 then (refs i).creator else (pairs i).firstAtom)
        Function.Injective chosen ∧ (Finset.univ.image chosen).card = Fintype.card Q ∧
          rho / (10 * (p.recollisionCap : ℝ)) ≤ ((Finset.univ.image chosen).card : ℝ) ∧
      ∃ order : List Q, order.Nodup ∧ (∀ i, i ∈ order) ∧
        order.Pairwise (fun i j => terminalEquivFin tree (chosen i) < terminalEquivFin tree (chosen j)) ∧
      ∃ (nativePresentations : (i : Q) → (terminalData tree (chosen i)).incidence.Definition73AtomBranchPresentationFamily)
        (source : (i : Q) → Kernel
          (Definition73FixedPhaseConfiguration d (terminalData tree (chosen i)).incidence)
          (Definition73AllEdgeRealAssociatedVariables d (terminalData tree (chosen i)).incidence)),
      (∀ i : Q,
        let target := terminalData tree (chosen i)
        let schedule := (terminalWellFormed tree (chosen i)).parentAcyclic.definition73AtomLinearization
        IsSFiniteKernel (source i) ∧
        (∀ test : Definition73FixedPhaseConfiguration d target.incidence ×
            Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
          Measurable test →
          (∫⁻ state, test (definition73RestrictFixedPhase d target.incidence state.1, state)
            ∂schedule.definition73ScheduledRegularJointMeasure (nativePresentations i) epsilon) =
            ∫⁻ fixed, ∫⁻ state, test (fixed, state) ∂source i fixed ∂volume) ∧
        (∀ fixed, ∀ᵐ state ∂source i fixed,
          definition73RestrictFixedPhase d target.incidence state.1 = fixed)) ∧
      ∀ (_small : epsilon ≤ Section14SelectedUniformThreshold.threshold d p.L tau),
      ∀ (Cn Cv Cs : ℝ), (M.data.incidence.atomCount : ℝ) ≤ |Real.log epsilon| ^ Cn →
        speed ≤ |Real.log epsilon| ^ Cv → spatialRadius ≤ |Real.log epsilon| ^ Cs →
      ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
        orderedIntegral tree d chosen epsilon source fixed order
          (fun state => ENNReal.ofReal |qCase branch state|) inputs ≤
          ENNReal.ofReal (epsilon ^ (initialLinkUpsilon d * rho / (10 * (p.recollisionCap : ℝ))) *
            |Real.log epsilon| ^ ((((d : ℝ) + 1) * max 0 Cv + 4) * Fintype.card Q)) := by
  intro data boundary root original Q n wf beta betaNonnegative V schedule tau
    speed spatialRadius nonnegativeSpeed centers q measurableQ sourceSupport gaussian radius edgeCenters
  obtain ⟨blocks, index, first, second, pairs, tally, qCase, start, record, notSame,
      four, shapes, measurableCase, bounded, dominated, caseSupport, localized,
      good, density, terminalShapes, terminalSupport, factory⟩ :=
    noTwo_choice_two_actual_selected_ordered_cases M member hasAtom hd positive noTwo presentations
      beta betaNonnegative V schedule tau speed spatialRadius nonnegativeSpeed
      centers q measurableQ sourceSupport gaussian
  refine ⟨blocks, index, first, second, pairs, tally, qCase, start, record, notSame,
    four, shapes, measurableCase, bounded, dominated, caseSupport, localized, good, density,
    terminalShapes, terminalSupport, ?_⟩
  intro rho
  obtain ⟨refs, families⟩ := factory
  refine ⟨refs, ?_⟩
  intro branch chosen
  obtain ⟨distinct, cardinal, count, order, nodup, covers, ordered,
    nativePresentations, source, sourceLaw, gain⟩ := families branch
  refine ⟨distinct, cardinal, count, order, nodup, covers, ordered,
    nativePresentations, source, sourceLaw, ?_⟩
  intro small Cn Cv Cs atomBound speedBound spatialBound fixed inputs
  have numerical := Section14SelectedUniformThreshold.bounds d p.L tau positive small
  have farSmall : ∀ i, epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
      d (terminalData _ (chosen i)).layers.bounds.ellHi (tau.1 : ℝ) := by
    intro i
    have same : (terminalData _ (chosen i)).layers.bounds.ellHi = p.ell :=
      (terminal_ellHi _ (chosen i)).trans member.2.1
    rw [same]
    exact numerical.2.2.1 p.ell p.ell_le_L
  have radiusWithin := Section14SelectedUniformThreshold.propagated_radius_le d p.L p.ell
    M.data.incidence.atomCount tau positive small p.ell_le_L Cn Cv Cs speed spatialRadius
    nonnegativeSpeed atomBound speedBound spatialBound
  exact gain numerical.1 numerical.2.1 farSmall (max 0 Cn + max 0 Cv + max 0 Cs + 1) Cv
    radiusWithin speedBound fixed inputs

/-- NoTwo-keyed `physical_choice_two_actual_uniform_ordered_cases_log_absorption`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_actual_uniform_ordered_cases_log_absorption
    (d : ℕ) (hd : 2 ≤ d) (Cv : ℝ) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧
    ∀ {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
      (member : MoleculeData.ExactIsTRepresentative p M)
      (hasAtom : Nonempty M.data.incidence.Atom),
    ∀ {epsilon : ℝ} (_positive : 0 < epsilon) (_epsilonSmall : epsilon ≤ epsilon₀)
    (_noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily),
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
    ∀ (schedule : boundary.data.incidence.Definition73AtomLinearization) (tau : PositiveLayerWidth),
      ∀ (speed spatialRadius : ℝ), 0 ≤ speed →
      ∀ (centers : boundary.data.incidence.BottomEnd → Position d)
        (q : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence → ℝ≥0∞), Measurable q →
      (∀ state, q state ≠ 0 → state.2 ∈ definition73RealAssociatedTimeDomain boundary.data.layers tau ∧
        (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
        ∀ edge : boundary.data.incidence.BottomEnd, ‖(state.1 edge.1).1 - centers edge‖ ≤ spatialRadius) →
      (∀ state, q state ≤ ∏ edge : boundary.data.incidence.BottomEnd, ENNReal.ofReal (Real.exp
        (-(if edge.1 ∈ V then Boltzmann.layerBeta p.L beta (p.ell - 1) - (beta / (100000 * (p.L : ℝ))) / 2
          else beta - (beta / (100000 * (p.L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2))) →
    let radius := (M.data.incidence.atomCount : ℝ) * (2 * (((p.ell : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius
    let edgeCenters := fun edge : data.incidence.Edge => centers
      (boundary.wellFormed.lineEndWellFormed.bottomEndOf (boundary.data.incidence.lineOfEdge
        (Section14RootSegment.originalEdge root ((Section14RootSegment.edgeNaming root).symm edge))))
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ pairs : (q : Q) → Section14FirstPairWitness data.incidence (blocks (index q)).steps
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
      (∀ branch state, qCase branch state ≠ 0 → ∀ terminal : TerminalComponent tree,
        let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
        (∀ atom, value ∈ (terminalPresentations tree (Section14RootSegment.presentations root original) terminal atom).definition73RegularContactStateSet epsilon) ∧
        value.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
        ∀ edge : (terminalData tree terminal).incidence.Edge,
          ‖(value.1 edge).1 - edgeCenters (terminalOriginalEdge tree terminal edge)‖ ≤ radius ∧
            ‖(value.1 edge).2‖ ≤ speed) ∧
      let rho := (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ)
      ∃ refs : (i : Q) → Section14FreeReference data.incidence (blocks (index i)).steps,
      ∀ branch : Q → Fin 2,
        let chosen := fun i => terminalOfOriginalAtom tree
          (if branch i = 0 then (refs i).creator else (pairs i).firstAtom)
        Function.Injective chosen ∧ (Finset.univ.image chosen).card = Fintype.card Q ∧
          rho / (10 * (p.recollisionCap : ℝ)) ≤ ((Finset.univ.image chosen).card : ℝ) ∧
      ∃ order : List Q, order.Nodup ∧ (∀ i, i ∈ order) ∧
        order.Pairwise (fun i j => terminalEquivFin tree (chosen i) < terminalEquivFin tree (chosen j)) ∧
      ∃ (nativePresentations : (i : Q) → (terminalData tree (chosen i)).incidence.Definition73AtomBranchPresentationFamily)
        (source : (i : Q) → Kernel
          (Definition73FixedPhaseConfiguration d (terminalData tree (chosen i)).incidence)
          (Definition73AllEdgeRealAssociatedVariables d (terminalData tree (chosen i)).incidence)),
      (∀ i : Q,
        let target := terminalData tree (chosen i)
        let schedule := (terminalWellFormed tree (chosen i)).parentAcyclic.definition73AtomLinearization
        IsSFiniteKernel (source i) ∧
        (∀ test : Definition73FixedPhaseConfiguration d target.incidence ×
            Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
          Measurable test →
          (∫⁻ state, test (definition73RestrictFixedPhase d target.incidence state.1, state)
            ∂schedule.definition73ScheduledRegularJointMeasure (nativePresentations i) epsilon) =
            ∫⁻ fixed, ∫⁻ state, test (fixed, state) ∂source i fixed ∂volume) ∧
        (∀ fixed, ∀ᵐ state ∂source i fixed,
          definition73RestrictFixedPhase d target.incidence state.1 = fixed)) ∧
      ∀ (_small : epsilon ≤ Section14SelectedUniformThreshold.threshold d p.L tau),
      ∀ (Cn Cs : ℝ), (M.data.incidence.atomCount : ℝ) ≤ |Real.log epsilon| ^ Cn →
        speed ≤ |Real.log epsilon| ^ Cv → spatialRadius ≤ |Real.log epsilon| ^ Cs →
      ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
        orderedIntegral tree d chosen epsilon source fixed order
          (fun state => ENNReal.ofReal |qCase branch state|) inputs ≤
          ENNReal.ofReal (epsilon ^ (initialLinkUpsilon d * rho / (10 * (p.recollisionCap : ℝ)))) := by
  obtain ⟨epsilon₀, thresholdPositive, originalGain⟩ :=
    physical_choice_two_selected_ordered_gain_log_absorption d hd Cv
  refine ⟨epsilon₀, thresholdPositive, ?_⟩
  intro p M member hasAtom epsilon positive epsilonSmall noTwo presentations
    data boundary root original Q n wf beta betaNonnegative V schedule tau
    speed spatialRadius nonnegativeSpeed centers q measurableQ sourceSupport gaussian radius edgeCenters
  obtain ⟨blocks, index, first, second, pairs, tally, qCase, start, record, notSame,
      four, shapes, measurableCase, bounded, dominated, caseSupport, localized,
      good, density, terminalShapes, terminalSupport, _oldFactory⟩ :=
    noTwo_choice_two_actual_selected_ordered_cases M member hasAtom hd positive noTwo presentations
      beta betaNonnegative V schedule tau speed spatialRadius nonnegativeSpeed
      centers q measurableQ sourceSupport gaussian
  refine ⟨blocks, index, first, second, pairs, tally, qCase, start, record, notSame,
    four, shapes, measurableCase, bounded, dominated, caseSupport, localized, good, density,
    terminalShapes, terminalSupport, ?_⟩
  intro rho
  have allowed : ∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
      data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
      data.incidence.PieceIsThirtyThreeA entry.1 entry.2 := by
    intro entry occurs
    rcases shapes entry occurs with two | three | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inr pair))
  obtain ⟨refs, families⟩ := originalGain M member hasAtom blocks tally start record allowed
    index first second notSame pairs (Section14RootSegment.presentations root original)
  refine ⟨refs, ?_⟩
  intro branch chosen
  obtain ⟨distinct, cardinal, count, order, nodup, covers, ordered, factory⟩ := families branch
  obtain ⟨nativePresentations, source, sourceLaw, gain⟩ := factory epsilon positive epsilonSmall
  refine ⟨distinct, cardinal, count, order, nodup, covers, ordered,
    nativePresentations, source, sourceLaw, ?_⟩
  intro small Cn Cs atomBound speedBound spatialBound fixed inputs
  have numerical := Section14SelectedUniformThreshold.bounds d p.L tau positive small
  have farSmall : ∀ i, epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
      d (terminalData _ (chosen i)).layers.bounds.ellHi (tau.1 : ℝ) := by
    intro i
    have same : (terminalData _ (chosen i)).layers.bounds.ellHi = p.ell :=
      (terminal_ellHi _ (chosen i)).trans member.2.1
    rw [same]
    exact numerical.2.2.1 p.ell p.ell_le_L
  have radiusWithin := Section14SelectedUniformThreshold.propagated_radius_le d p.L p.ell
    M.data.incidence.atomCount tau positive small p.ell_le_L Cn Cv Cs speed spatialRadius
    nonnegativeSpeed atomBound speedBound spatialBound
  apply gain tau numerical.1 numerical.2.1 farSmall
    (max 0 Cn + max 0 Cv + max 0 Cs + 1)
    (fun i edge => edgeCenters (terminalOriginalEdge _ (chosen i) edge)) (qCase branch)
    (measurableCase branch) (bounded branch) _ _ _ fixed inputs
  · intro i state nonzero
    have support := terminalSupport branch state nonzero (chosen i)
    refine ⟨support.2.1, ?_⟩
    intro edge
    exact ⟨((support.2.2 edge).1).trans radiusWithin, ((support.2.2 edge).2).trans speedBound⟩
  · intro state nonzero
    exact (caseSupport branch state nonzero).1
  · intro i state nonzero
    exact (caseSupport branch state nonzero).2 i

/-- NoTwo-keyed `physical_choice_two_actual_uniform_ordered_case_sum`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_actual_uniform_ordered_case_sum
    (d : ℕ) (hd : 2 ≤ d) (Cv : ℝ) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧
    ∀ {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
      (member : MoleculeData.ExactIsTRepresentative p M)
      (hasAtom : Nonempty M.data.incidence.Atom),
    ∀ {epsilon : ℝ} (_positive : 0 < epsilon) (_epsilonSmall : epsilon ≤ epsilon₀)
    (_noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily),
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
    ∀ (schedule : boundary.data.incidence.Definition73AtomLinearization) (tau : PositiveLayerWidth),
      ∀ (speed spatialRadius : ℝ), 0 ≤ speed →
      ∀ (centers : boundary.data.incidence.BottomEnd → Position d)
        (q : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence → ℝ≥0∞), Measurable q →
      (∀ state, q state ≠ 0 → state.2 ∈ definition73RealAssociatedTimeDomain boundary.data.layers tau ∧
        (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
        ∀ edge : boundary.data.incidence.BottomEnd, ‖(state.1 edge.1).1 - centers edge‖ ≤ spatialRadius) →
      (∀ state, q state ≤ ∏ edge : boundary.data.incidence.BottomEnd, ENNReal.ofReal (Real.exp
        (-(if edge.1 ∈ V then Boltzmann.layerBeta p.L beta (p.ell - 1) - (beta / (100000 * (p.L : ℝ))) / 2
          else beta - (beta / (100000 * (p.L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2))) →
    let radius := (M.data.incidence.atomCount : ℝ) * (2 * (((p.ell : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius
    let edgeCenters := fun edge : data.incidence.Edge => centers
      (boundary.wellFormed.lineEndWellFormed.bottomEndOf (boundary.data.incidence.lineOfEdge
        (Section14RootSegment.originalEdge root ((Section14RootSegment.edgeNaming root).symm edge))))
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ pairs : (q : Q) → Section14FirstPairWitness data.incidence (blocks (index q)).steps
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
      (∀ branch state, qCase branch state ≠ 0 → ∀ terminal : TerminalComponent tree,
        let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
        (∀ atom, value ∈ (terminalPresentations tree (Section14RootSegment.presentations root original) terminal atom).definition73RegularContactStateSet epsilon) ∧
        value.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
        ∀ edge : (terminalData tree terminal).incidence.Edge,
          ‖(value.1 edge).1 - edgeCenters (terminalOriginalEdge tree terminal edge)‖ ≤ radius ∧
            ‖(value.1 edge).2‖ ≤ speed) ∧
      let rho := (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ)
      ∃ refs : (i : Q) → Section14FreeReference data.incidence (blocks (index i)).steps,
      let chosen := fun (branch : Q → Fin 2) i => terminalOfOriginalAtom tree
        (if branch i = 0 then (refs i).creator else (pairs i).firstAtom)
      ∃ (orders : (Q → Fin 2) → List Q)
        (nativePresentations : (branch : Q → Fin 2) → (i : Q) →
          (terminalData tree (chosen branch i)).incidence.Definition73AtomBranchPresentationFamily)
        (source : (branch : Q → Fin 2) → (i : Q) → Kernel
          (Definition73FixedPhaseConfiguration d (terminalData tree (chosen branch i)).incidence)
          (Definition73AllEdgeRealAssociatedVariables d (terminalData tree (chosen branch i)).incidence)),
      (∀ branch : Q → Fin 2,
        Function.Injective (chosen branch) ∧ (Finset.univ.image (chosen branch)).card = Fintype.card Q ∧
          rho / (10 * (p.recollisionCap : ℝ)) ≤ ((Finset.univ.image (chosen branch)).card : ℝ) ∧
        (orders branch).Nodup ∧ (∀ i, i ∈ orders branch) ∧
        (orders branch).Pairwise (fun i j =>
          terminalEquivFin tree (chosen branch i) < terminalEquivFin tree (chosen branch j)) ∧
        (∀ i : Q,
          let target := terminalData tree (chosen branch i)
          let schedule := (terminalWellFormed tree (chosen branch i)).parentAcyclic.definition73AtomLinearization
          IsSFiniteKernel (source branch i) ∧
          (∀ test : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable test →
            (∫⁻ state, test (definition73RestrictFixedPhase d target.incidence state.1, state)
              ∂schedule.definition73ScheduledRegularJointMeasure (nativePresentations branch i) epsilon) =
              ∫⁻ fixed, ∫⁻ state, test (fixed, state) ∂source branch i fixed ∂volume) ∧
          (∀ fixed, ∀ᵐ state ∂source branch i fixed,
            definition73RestrictFixedPhase d target.incidence state.1 = fixed))) ∧
      ∀ (_small : epsilon ≤ Section14SelectedUniformThreshold.threshold d p.L tau),
      ∀ (Cn Cs : ℝ), (M.data.incidence.atomCount : ℝ) ≤ |Real.log epsilon| ^ Cn →
        speed ≤ |Real.log epsilon| ^ Cv → spatialRadius ≤ |Real.log epsilon| ^ Cs →
      ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
        (∑ branch : Q → Fin 2, orderedIntegral tree d (chosen branch) epsilon (source branch) fixed
          (orders branch) (fun state => ENNReal.ofReal |qCase branch state|) inputs) ≤
          ENNReal.ofReal (epsilon ^ (initialLinkUpsilon d * rho / (10 * (p.recollisionCap : ℝ)))) := by
  obtain ⟨epsilon₀, thresholdPositive, originalGain⟩ :=
    physical_choice_two_selected_ordered_gain_branch_payment d hd Cv
  refine ⟨epsilon₀, thresholdPositive, ?_⟩
  intro p M member hasAtom epsilon positive epsilonSmall noTwo presentations
    data boundary root original Q n wf beta betaNonnegative V schedule tau
    speed spatialRadius nonnegativeSpeed centers q measurableQ sourceSupport gaussian radius edgeCenters
  obtain ⟨blocks, index, first, second, pairs, tally, qCase, start, record, notSame,
      four, shapes, measurableCase, bounded, dominated, caseSupport, localized,
      good, density, terminalShapes, terminalSupport, _oldFactory⟩ :=
    noTwo_choice_two_actual_selected_ordered_cases M member hasAtom hd positive noTwo presentations
      beta betaNonnegative V schedule tau speed spatialRadius nonnegativeSpeed
      centers q measurableQ sourceSupport gaussian
  refine ⟨blocks, index, first, second, pairs, tally, qCase, start, record, notSame,
    four, shapes, measurableCase, bounded, dominated, caseSupport, localized, good, density,
    terminalShapes, terminalSupport, ?_⟩
  intro rho
  let tree := q1217ActualNativeCutSpine data wf (tally.steps.map Prod.snd)
  have allowed : ∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
      data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
      data.incidence.PieceIsThirtyThreeA entry.1 entry.2 := by
    intro entry occurs
    rcases shapes entry occurs with two | three | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inr pair))
  obtain ⟨refs, families⟩ := originalGain M member hasAtom blocks tally start record allowed
    index first second notSame pairs (Section14RootSegment.presentations root original)
  refine ⟨refs, ?_⟩
  intro chosen
  choose distinct cardinal count orders nodup covers ordered factory using families
  choose nativePresentations source sourceLaw gain using fun branch => factory branch epsilon positive epsilonSmall
  refine ⟨orders, nativePresentations, source, fun branch =>
    ⟨distinct branch, cardinal branch, count branch, nodup branch, covers branch,
      ordered branch, sourceLaw branch⟩, ?_⟩
  intro small Cn Cs atomBound speedBound spatialBound fixed inputs
  have numerical := Section14SelectedUniformThreshold.bounds d p.L tau positive small
  have radiusWithin := Section14SelectedUniformThreshold.propagated_radius_le d p.L p.ell
    M.data.incidence.atomCount tau positive small p.ell_le_L Cn Cv Cs speed spatialRadius
    nonnegativeSpeed atomBound speedBound spatialBound
  have paid (branch : Q → Fin 2) : (2 : ℝ≥0∞) ^ Fintype.card Q *
      orderedIntegral tree d (chosen branch) epsilon (source branch) fixed (orders branch)
        (fun state => ENNReal.ofReal |qCase branch state|) inputs ≤
      ENNReal.ofReal (epsilon ^ (initialLinkUpsilon d * rho / (10 * (p.recollisionCap : ℝ)))) := by
    have farSmall : ∀ i, epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
        d (terminalData _ (chosen branch i)).layers.bounds.ellHi (tau.1 : ℝ) := by
      intro i
      have same : (terminalData _ (chosen branch i)).layers.bounds.ellHi = p.ell :=
        (terminal_ellHi _ (chosen branch i)).trans member.2.1
      rw [same]
      exact numerical.2.2.1 p.ell p.ell_le_L
    apply gain branch tau numerical.1 numerical.2.1 farSmall
      (max 0 Cn + max 0 Cv + max 0 Cs + 1)
      (fun i edge => edgeCenters (terminalOriginalEdge _ (chosen branch i) edge)) (qCase branch)
      (measurableCase branch) (bounded branch) _ _ _ fixed inputs
    · intro i state nonzero
      have support := terminalSupport branch state nonzero (chosen branch i)
      refine ⟨support.2.1, ?_⟩
      intro edge
      exact ⟨((support.2.2 edge).1).trans radiusWithin, ((support.2.2 edge).2).trans speedBound⟩
    · intro state nonzero
      exact (caseSupport branch state nonzero).1
    · intro i state nonzero
      exact (caseSupport branch state nonzero).2 i
  have sumPaid : (2 : ℝ≥0∞) ^ Fintype.card Q *
      (∑ branch : Q → Fin 2, orderedIntegral tree d (chosen branch) epsilon (source branch) fixed
        (orders branch) (fun state => ENNReal.ofReal |qCase branch state|) inputs) ≤
      (2 : ℝ≥0∞) ^ Fintype.card Q *
        ENNReal.ofReal (epsilon ^ (initialLinkUpsilon d * rho / (10 * (p.recollisionCap : ℝ)))) := by
    calc
      _ = ∑ branch : Q → Fin 2, (2 : ℝ≥0∞) ^ Fintype.card Q *
          orderedIntegral tree d (chosen branch) epsilon (source branch) fixed
            (orders branch) (fun state => ENNReal.ofReal |qCase branch state|) inputs := Finset.mul_sum _ _ _
      _ ≤ ∑ _branch : Q → Fin 2,
          ENNReal.ofReal (epsilon ^ (initialLinkUpsilon d * rho / (10 * (p.recollisionCap : ℝ)))) :=
        Finset.sum_le_sum (fun branch _ => paid branch)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact (ENNReal.mul_le_mul_iff_right (by positivity : (2 : ℝ≥0∞) ^ Fintype.card Q ≠ 0)
    (ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))).mp sumPaid

end Uniform

end
end Boltzmann.Molecule.Section14ClusterPieces
