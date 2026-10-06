module

public import Boltzmann.Estimates.Prop1217ActualSingletonNativeJointSource
public import Boltzmann.Estimates.Prop1217ActualTerminalThreeMeasurableBound
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Actual whole-source Three native kernels with their genuine normal bound

The actual Three component supplies its native ALL-fixed kernel and
pointwise-amplitude normal logarithmic estimate. Its presentation is
chosen before dimension and radius. Actual construction-choice invariance
then puts that SAME native measure into the new singleton whole-source
identity, even when its presentation differs from the inherited family.

The complete original/native joint test is preserved through the actual
rest kernel. Both atom kinds and both fixed sides are covered without an
O-copy, extreme schedule, fullness or source-law premise. The remaining
spectator/rest law is still correlated, so canonical fixed-tail comparison
and the physical good-event estimates are not asserted here.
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

/-- Actual Three geometry chooses the native kernel before tests and
retains its proved normal estimate in the genuine original joint law.
The native presentation is chosen before all analytic parameters. -/
theorem q1217_actual_three_joint_native_bound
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
          ∀ (tau : PositiveLayerWidth),
            epsilon ≤ Real.exp (-(max 1
              (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
                (Estimates.euclideanBallVolumeConstant d).toReal))) →
            ∀ (Cx Cv : ℝ) (centers : (target).incidence.Edge → Position d)
              (Q : Definition73AllEdgeRealAssociatedVariables d (target).incidence → ℝ),
              Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
              (∀ state, Q state ≠ 0 →
                state.2 ∈ definition73RealAssociatedTimeDomain (target).layers tau ∧
                ∀ edge : (target).incidence.Edge,
                  ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                  ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              Measurable (fun fixed => definition73AssociatedEpsilonFactor d (target).incidence epsilon *
                ∫ state, Q state ∂source fixed) ∧
              ∀ fixed, Integrable Q (source fixed) ∧
                |definition73AssociatedEpsilonFactor d (target).incidence epsilon *
                  ∫ state, Q state ∂source fixed| ≤
                  B * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1) := by
  obtain ⟨presentations, supply⟩ :=
    q1217_actual_terminal_three_measurable_bound tree terminal shape
  obtain ⟨atom, whole, _atAtom⟩ := shape
  have one : (target).incidence.atomCount = 1 := by
    have cardinal := congrArg Finset.card whole
    simpa only [Finset.card_univ, Identity.card, Finset.card_singleton] using cardinal
  refine ⟨atom, presentations, one, ?_⟩
  intro d hd epsilon he
  obtain ⟨source, finite, joint, bound⟩ := supply d hd epsilon he
  refine ⟨source, finite, joint, ?_, bound⟩
  intro index owners Q hQ
  have original := q1217_actual_singleton_native_joint_source
    tree schedule terminal one atom p hd he hQ
  have same := (nativeSchedule).definition73ScheduledRegularJointMeasure_eq_of_choices
    nativeSchedule nativePath nativeP presentations epsilon (d := d)
  rw [same] at original
  refine original.trans ?_
  apply lintegral_congr
  intro spectators
  let rest := q1217ActualNativeRestKernel (d := d)
    tree schedule terminal atom p nativeP epsilon
  letI : IsSFiniteKernel rest :=
    q1217_actual_native_rest_kernel_sfinite tree schedule terminal atom p nativeP epsilon
  let L := rest.comap (fun native => (spectators, native))
    (measurable_const.prodMk measurable_id)
  letI : IsSFiniteKernel L := by dsimp only [L]; infer_instance
  have htest : Measurable (fun pair :
      Definition73AllEdgeRealAssociatedVariables d (target).incidence ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence => Q (pair.2, pair.1)) :=
    hQ.comp measurable_swap
  have hrest : Measurable (fun native => ∫⁻ original, Q (original, native)
      ∂rest (spectators, native)) := htest.lintegral_kernel_prod_right' (κ := L)
  exact joint (fun pair => ∫⁻ original, Q (original, pair.2) ∂rest (spectators, pair.2))
    (hrest.comp measurable_snd)

end

end Boltzmann.HardSphere
