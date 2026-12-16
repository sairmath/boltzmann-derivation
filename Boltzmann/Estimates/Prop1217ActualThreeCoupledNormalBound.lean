module

public import Boltzmann.Estimates.Prop1217ActualNativeRestRealTest

/-!
# Normal Three estimates for the complete coupled original/native test

The SAME source kernel in the actual original joint law acts on the real
test obtained by integrating its genuine original past/full-future rest.
Every rest input has zero-or-unit mass, so this native test is measurable,
keeps the pointwise amplitude B, and retains the supplied native time and
phase support. The existing normal logarithmic estimate therefore applies
to this complete coupled test at EVERY native ALL-fixed boundary.

No original-state dependence is removed. Native presentation choices
precede dimension and radius, kernels precede tests, and C/O plus both
fixed-side cases remain. The spectator/canonical-tail estimate, physical
support production and original global conclusions remain separate gaps.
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

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
  (p : data.incidence.Definition73AtomBranchPresentationFamily)
  (terminal : TerminalComponent tree)

local notation "target" => terminalData tree terminal
local notation "nativePath" => MoleculeData.WellFormed.linePathWellFormed (terminalWellFormed tree terminal)
local notation "nativeSchedule" => RawIncidence.ParentAcyclic.definition73AtomLinearization
  (MoleculeData.WellFormed.parentAcyclic (terminalWellFormed tree terminal))
local notation "nativeP" => terminalPresentations tree p terminal

/-- Actual original/native joint tests obey the genuine normal Three
bound after their complete original rest, with no loss in amplitude. -/
theorem q1217_actual_three_coupled_normal_bound
    (shape : (target).incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ (atom : (target).incidence.Atom)
      (presentations : (target).incidence.Definition73AtomBranchPresentationFamily),
      (target).incidence.atomCount = 1 ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d (target).incidence)
            (Definition73AllEdgeRealAssociatedVariables d (target).incidence),
          IsSFiniteKernel source ∧
          (∀ T : Definition73FixedPhaseConfiguration d (target).incidence ×
              Definition73AllEdgeRealAssociatedVariables d (target).incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d (target).incidence state.1, state)
                ∂(nativeSchedule).definition73ScheduledRegularJointMeasure presentations epsilon) =
                ∫⁻ fixed : Definition73FixedPhaseConfiguration d (target).incidence,
                  ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          (let index := schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
           let owners := actualBottomOwnerPair schedule p index
           ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
               Definition73AllEdgeRealAssociatedVariables d (target).incidence → ℝ≥0∞,
             Measurable Q →
             (∫⁻ original, Q (original, terminalState tree d
                 (definition73RestrictFixedPhase d data.incidence original.1)
                 (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal)
               ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
               ∫⁻ spectators : Spectators d owners.2 owners.1,
                 ∫⁻ fixed : Definition73FixedPhaseConfiguration d (target).incidence,
                   ∫⁻ native, ∫⁻ original, Q (original, native)
                     ∂q1217ActualNativeRestKernel tree schedule terminal atom p nativeP epsilon
                       (spectators, native) ∂source fixed) ∧
          (let index := schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
           let owners := actualBottomOwnerPair schedule p index
           ∀ (spectators : Spectators d owners.2 owners.1) (tau : PositiveLayerWidth),
            epsilon ≤ Real.exp (-(max 1
              (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
                (Estimates.euclideanBallVolumeConstant d).toReal))) →
            ∀ (Cx Cv : ℝ) (centers : (target).incidence.Edge → Position d)
              (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
                Definition73AllEdgeRealAssociatedVariables d (target).incidence → ℝ),
              Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ pair, |Q pair| ≤ B) →
              (∀ pair, Q pair ≠ 0 →
                pair.2.2 ∈ definition73RealAssociatedTimeDomain (target).layers tau ∧
                ∀ edge : (target).incidence.Edge,
                  ‖(pair.2.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                  ‖(pair.2.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              let test := fun native => ∫ original, Q (original, native)
                ∂q1217ActualNativeRestKernel tree schedule terminal atom p nativeP epsilon
                  (spectators, native)
              Measurable (fun fixed => definition73AssociatedEpsilonFactor d (target).incidence epsilon *
                ∫ native, test native ∂source fixed) ∧
              ∀ fixed, Integrable test (source fixed) ∧
                |definition73AssociatedEpsilonFactor d (target).incidence epsilon *
                  ∫ native, test native ∂source fixed| ≤
                  B * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1)) := by
  obtain ⟨atom, presentations, one, supply⟩ :=
    q1217_actual_three_joint_native_bound tree schedule p terminal shape
  refine ⟨atom, presentations, one, ?_⟩
  intro d hd epsilon he
  obtain ⟨source, finite, joint, original, normal⟩ := supply d hd epsilon he
  refine ⟨source, finite, joint, original, ?_⟩
  intro index owners spectators tau small Cx Cv centers Q hQ B hB bounded support test
  obtain ⟨measurableTest, testFacts, testSupport⟩ :=
    q1217_actual_native_rest_real_test tree schedule terminal atom p nativeP he hQ hB bounded
  have htest : Measurable test :=
    measurableTest.comp (measurable_const.prodMk measurable_id)
  have testBound : ∀ native, |test native| ≤ B :=
    fun native => (testFacts (spectators, native)).2.1
  have supported : ∀ native, test native ≠ 0 →
      native.2 ∈ definition73RealAssociatedTimeDomain (target).layers tau ∧
        ∀ edge : (target).incidence.Edge,
          ‖(native.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
          ‖(native.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv := by
    intro native nonzero
    exact testSupport {state | state.2 ∈ definition73RealAssociatedTimeDomain (target).layers tau ∧
      ∀ edge : (target).incidence.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv} support (spectators, native) nonzero
  exact normal tau small Cx Cv centers test htest B hB testBound supported

end

end Boltzmann.HardSphere
