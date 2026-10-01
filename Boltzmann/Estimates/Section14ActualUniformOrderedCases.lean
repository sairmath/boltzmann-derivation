import Boltzmann.Estimates.Section14ActualSelectedOrderedCases
import Boltzmann.Estimates.Section14SelectedUniformThreshold

/-!
# Fixed-L/width threshold for the actual localized physical ordered cases

The actual SAME qCase/tally/density producer now needs one small-epsilon
threshold fixed by dimension, L and width, before the molecule or ell.
Original exact-T membership bounds ell by L. Actual terminal layers retain
that same original ell, and the propagated radius is bounded internally
using the printed atom/velocity/spatial logarithmic cutoffs. Consumer:
(14.28)/P6.1. The operator still integrates only the selected native factors.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical MeasureTheory ProbabilityTheory RawIncidence HardSphere Kinetic RetainedFixedTopDisintegration
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalAllEdgeOrigin ActualTerminalLocalLaws ActualTerminalAtomPartition
open Section14TerminalTest Section14SelectedNativeIntegration
open scoped NNReal ENNReal
noncomputable section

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

/-- Actual physical cases receive the selected ordered bound under a
threshold fixed before original ell and all molecules, with their printed
logarithmic support cutoffs and original density identity retained. -/
theorem physical_choice_two_actual_uniform_ordered_cases
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) {gamma : RawTrajectory d N} {physicalTime : ℝ≥0}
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
    physical_choice_two_actual_selected_ordered_cases M member hasAtom hd positive reduction presentations
      contacts beta betaNonnegative V schedule tau speed spatialRadius nonnegativeSpeed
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

end
end Boltzmann.Molecule.Section14ClusterPieces
