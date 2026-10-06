module

public import Boltzmann.Estimates.Section14ActualLocalizedNativeCases
public import Boltzmann.Estimates.Section14LocalizedNativeIntegrable

/-!
# Actual Choice 2 cases with genuine finite signed integrals

Use the EXISTING physical localized Choice 2 producer once. The same tally,
same native qCase family, same good count and same original density remain.
The proved compact-finiteness consumer discharges integrability from the
actual producer's amplitude, all-edge support and ORIGINAL time domain.
Its lower-integral density identity becomes an exact finite sum of ordinary
integrals at every observation phase. No integrability, source or target
estimate is supplied by the caller. Consumer: (14.28), P6.1 and Theorem 1.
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

/-- Actual physical Choice 2 subcases have finite signed and absolute
integrals, with the SAME good-count tally and exact original normalized
regularized density. There is no replacement family or assumed L1 input. -/
theorem physical_choice_two_localized_native_integrable_cases
    {d N : ℕ} (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) {gamma : RawTrajectory d N} {physicalTime : ℝ≥0}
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
    physical_choice_two_localized_native_witness_cases M member hasAtom positive reduction presentations contacts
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

end
end Boltzmann.Molecule.Section14ClusterPieces
