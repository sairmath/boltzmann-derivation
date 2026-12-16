module

public import Boltzmann.Estimates.Prop1217ActualComponentSingletonShapes
public import Boltzmann.Estimates.ActualSingleFixedComponentSharpLogBound

/-!
# Original selected Three pieces produce their actual native analytic bound

The original selected-piece shape constructs the endpoint-exact free
output, its sole actual atom and its atom-bearing complete component.
The canonical component shape and schedule are derived, then the existing
native joint-kernel theorem provides source L1 and the logarithmic
bound by the SAME sharp test's own norm. Every choice of component,
presentation and native schedule precedes analytic parameters. Empty
components remain in the original free output. This is one actual piece,
not arbitrary measurable sharp tests or full cut-tree composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular ComponentRestrictionConstruction
open scoped ENNReal

/-- An original selected Three shape produces the actual component law and
its native sharp norm bound; no target shape or analytic bound is assumed. -/
theorem q1217_actual_selected_three_native_bound
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) (shape : data.incidence.PieceIsThree Finset.univ A) :
    let free := generalCutOutputData data wf A true
    let freeWf := generalCutOutputData_wellFormed data wf A true
    ∃ atom : free.incidence.Atom, (Finset.univ : Finset free.incidence.Atom) = {atom} ∧
      let component := free.incidence.moleculeComponentOfAtom freeWf.atomsHaveTwoBottomPorts atom
      let target := componentRestrictionData free freeWf {component}
      let targetWf := (canonicalComponentRestrictionRealization freeWf {component}).targetWellFormed
      let schedule := targetWf.parentAcyclic.definition73AtomLinearization
      target.incidence.PieceIsThree Finset.univ Finset.univ ∧
    ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
          (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                  ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          ∀ (tau : PositiveLayerWidth),
            epsilon ≤ Real.exp (-(max 1
              (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
                (Estimates.euclideanBallVolumeConstant d).toReal))) →
            ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
              (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
              Continuous Q → HasCompactSupport Q →
              (∀ state, Q state ≠ 0 →
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau →
                ∀ edge : target.incidence.Edge,
                  ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                  ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              let rawAmbient :=
                (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
                  (volume : Measure (Definition73RealAtomTimes target.incidence))
              let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
              let output := fun fixed => definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, sharpQ state ∂source fixed
              MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
                (∀ fixed, Integrable sharpQ (source fixed) ∧
                  |output fixed| ≤ lpNorm sharpQ ∞ rawAmbient *
                    |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1)) ∧
                eLpNorm output ∞
                    (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) ≤
                  ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient *
                    |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1)) := by
  intro free freeWf
  have nativeShape := (q1217_actual_native_free_singleton_shapes data wf regular A).2.1 shape
  obtain ⟨atom, whole, atAtom⟩ := nativeShape
  refine ⟨atom, whole, ?_⟩
  intro component target targetWf schedule
  have freeRegular := generalCutOutputData_isRegular data wf A regular true
  have componentShape := (q1217_actual_component_singleton_shapes free freeWf freeRegular atom whole).2.1 ⟨atom, whole, atAtom⟩
  refine ⟨componentShape, ?_⟩
  exact ActualSingleFixedComponentSharpLogBound.exists_actual_joint_kernel_and_sharp_log_bound
    free freeWf component schedule componentShape

end Boltzmann.HardSphere
