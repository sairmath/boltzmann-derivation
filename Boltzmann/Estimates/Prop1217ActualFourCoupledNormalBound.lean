module

public import Boltzmann.Estimates.Prop1217ActualComponentFourMeasurableBound
public import Boltzmann.Estimates.Prop1217ActualThreeCoupledNormalBound

/-!
# Actual Four source and normal estimate for complete coupled joint tests

The complete actual Four terminal produces its native full geometry and
measurable pointwise-amplitude source bound before analytic inputs. The
same native source appears in the genuine original singleton joint law.
Its original rest preserves the complete real test, amplitude and native
support, so the native normal estimate applies with its SAME inverse
epsilon factor. Both atom kinds and any original scheduled index remain.
No whole-source integrability, numeric bound, source law, physical support
or independent canonical fixed-tail identity is supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalAtomPartition ActualCutTreeRegularContact BackwardPrefixSuccessor
open FixedTopLiveLineSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem terminal_bound
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsFour Finset.univ Finset.univ →
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    target.incidence.IsFull ∧ target.incidence.atomCount = 1 ∧
      ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (tau : PositiveLayerWidth) (epsilon : ℝ),
          0 < epsilon →
          epsilon ≤ Real.exp (-(max 1
            (2 * (tau.1 : ℝ) * (collisionSphereMeasure d Set.univ).toReal *
              (Estimates.euclideanBallVolumeConstant d).toReal ^ 3))) →
          ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
            (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
            Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
            (∀ state, Q state ≠ 0 →
              state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
              ∀ edge : target.incidence.Edge,
                ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
            Integrable Q (schedule.definition73ScheduledRegularJointMeasure p epsilon) ∧
              |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure p epsilon| ≤
                (epsilon ^ (d - 1))⁻¹ * B *
                  |Real.log epsilon| ^ ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1) := by
  induction tree with
  | leaf data wellFormed =>
      intro terminal shape
      exact q1217_actual_component_four_measurable_bound data wellFormed terminal
        (terminalWellFormed (.leaf data wellFormed) terminal).parentAcyclic.definition73AtomLinearization shape
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal shape
      cases terminal with
      | inl terminal => exact ihFree terminal shape
      | inr terminal => exact ihFixed terminal shape

/-- The actual Four source retains the full original/native joint law
and estimates its complete coupled real test after the actual rest. -/
theorem q1217_actual_four_coupled_normal_bound
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (originalSchedule : data.incidence.Definition73AtomLinearization)
    (originalP : data.incidence.Definition73AtomBranchPresentationFamily)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsFour Finset.univ Finset.univ) :
    let target := terminalData tree terminal
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    target.incidence.IsFull ∧ target.incidence.atomCount = 1 ∧
    ∃ atom : target.incidence.Atom,
      ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          (let index := originalSchedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
           let owners := actualBottomOwnerPair originalSchedule originalP index
           ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable Q →
            (∫⁻ state, Q (state, terminalState tree d
                (definition73RestrictFixedPhase d data.incidence state.1)
                (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal)
              ∂originalSchedule.definition73ScheduledRegularJointMeasure originalP epsilon) =
              ∫⁻ spectators : Spectators d owners.2 owners.1,
                ∫⁻ native, ∫⁻ state, Q (state, native)
                  ∂q1217ActualNativeRestKernel tree originalSchedule terminal atom originalP
                    (terminalPresentations tree originalP terminal) epsilon
                    (spectators, native)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
          let index := originalSchedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
          let owners := actualBottomOwnerPair originalSchedule originalP index
          ∀ (spectators : Spectators d owners.2 owners.1) (tau : PositiveLayerWidth),
            epsilon ≤ Real.exp (-(max 1
              (2 * (tau.1 : ℝ) * (collisionSphereMeasure d Set.univ).toReal *
                (Estimates.euclideanBallVolumeConstant d).toReal ^ 3))) →
            ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
              (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
              Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ pair, |Q pair| ≤ B) →
              (∀ pair, Q pair ≠ 0 →
                pair.2.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                ∀ edge : target.incidence.Edge,
                  ‖(pair.2.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                  ‖(pair.2.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              let test := fun native => ∫ state, Q (state, native)
                ∂q1217ActualNativeRestKernel tree originalSchedule terminal atom originalP
                    (terminalPresentations tree originalP terminal) epsilon
                  (spectators, native)
              Integrable test (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ native, test native ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon| ≤
                  (epsilon ^ (d - 1))⁻¹ * B *
                    |Real.log epsilon| ^ ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1) := by
  intro target schedule
  obtain ⟨full, one, presentations, normal⟩ := terminal_bound tree terminal shape
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let inherited := terminalPresentations tree originalP terminal
  refine ⟨full, one, atom, presentations, ?_⟩
  intro d hd epsilon he
  constructor
  · intro index owners Q hQ
    have original := q1217_actual_singleton_native_joint_source tree originalSchedule terminal
      one atom originalP hd he hQ
    have same := schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
      (terminalWellFormed tree terminal).linePathWellFormed inherited presentations epsilon (d := d)
    rw [same] at original
    exact original
  · intro index owners spectators tau small Cx Cv centers Q hQ B hB bounded support test
    obtain ⟨measurableTest, testFacts, testSupport⟩ := q1217_actual_native_rest_real_test
      tree originalSchedule terminal atom originalP inherited he hQ hB bounded
    have htest : Measurable test :=
      measurableTest.comp (measurable_const.prodMk measurable_id)
    have testBound : ∀ native, |test native| ≤ B :=
      fun native => (testFacts (spectators, native)).2.1
    have supported : ∀ native, test native ≠ 0 →
        native.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
          ∀ edge : target.incidence.Edge,
            ‖(native.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
            ‖(native.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv := by
      intro native nonzero
      exact testSupport {state | state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
        ∀ edge : target.incidence.Edge,
          ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
          ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv} support (spectators, native) nonzero
    exact normal d hd tau epsilon he small Cx Cv centers test htest B hB testBound supported

end

end Boltzmann.HardSphere
