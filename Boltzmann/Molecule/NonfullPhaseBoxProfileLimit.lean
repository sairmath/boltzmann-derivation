module

public import Boltzmann.Molecule.NonfullNullFrontierProfileLimit
public import Boltzmann.Molecule.OriginalPhaseBoxFrontierNullity

/-!
# Original all-edge phase boxes in the nonfull joint profile limit


The position and velocity boxes are imposed on every ORIGINAL edge through
the existing inverse star/time/ALL-fixed chart. Their measurability follows
from coordinate continuity, and their frontier nullity is derived for the
SAME actual scheduled regular joint source. The radius is any real number.

The original nonnegative continuous compact test and all nonnegative compact
unit-mass profiles are unchanged. There is one common real scale, all fixed
labels and signed clocks remain, and ordinary volume occurs only on the
approximating side. No ambient AE restriction, fullness, global source
finiteness, supplied integrability or nullity premise is introduced.

This is a joint regular-source profile limit, not an arbitrary Borel limit,
a relative-edge gap cutoff theorem or an every-fixed physical Delta claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NonfullPhaseBoxProfileLimit

open Classical MeasureTheory Filter Set HardSphere
open NonfullFixedCoordinateTransfer
open scoped Topology

noncomputable section

/-- The literal original all-edge phase-box indicator may multiply the
nonnegative compact joint test, with measurability and actual source-null
frontier derived rather than assumed. -/
theorem tendsto_nonnegative_compact_original_phase_box
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (centers : M.Edge → Position d) (R : ℝ)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (nonnegativeQ : ∀ input, 0 ≤ Q input)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    Tendsto (fun scale : ℝ =>
      ∫ input,
        {input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M |
          ∀ edge : M.Edge,
            ‖(((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input).1 edge).1
              - centers edge‖ ≤ R ∧
            ‖(((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input).1 edge).2‖ ≤ R
        }.indicator Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal
        ∂((definition73RealAssociatedLebesgueVolume d M).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M))))
      atTop (𝓝 (∫ input,
        {input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M |
          ∀ edge : M.Edge,
            ‖(((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input).1 edge).1
              - centers edge‖ ≤ R ∧
            ‖(((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input).1 edge).2‖ ≤ R
        }.indicator Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  let box : Set (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) :=
    {input | ∀ edge : M.Edge,
      ‖(((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input).1 edge).1
        - centers edge‖ ≤ R ∧
      ‖(((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input).1 edge).2‖ ≤ R}
  have closedEach (edge : M.Edge) : IsClosed
      {input : Definition73RealAssociatedVariables d M ×
          Definition73FixedPhaseConfiguration d M |
        ‖(((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input).1 edge).1
          - centers edge‖ ≤ R ∧
        ‖(((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input).1 edge).2‖ ≤ R} := by
    have phaseContinuous : Continuous
        (fun input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M =>
          ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input).1 edge) :=
      (continuous_apply edge).comp
        (continuous_nonfullFixedCoordinateMeasurableEquiv_symm (d := d) (M := M)).fst
    exact (isClosed_le (phaseContinuous.fst.sub continuous_const).norm continuous_const).inter
      (isClosed_le phaseContinuous.snd.norm continuous_const)
  have closedBox : IsClosed box := by
    simpa only [box, Set.ofPred_forall] using isClosed_iInter closedEach
  have boundary := OriginalPhaseBoxFrontierNullity.nonfull_joint_original_phase_box_frontier_eq_zero
    schedule hpath presentations hd he centers R
  exact NonfullNullFrontierProfileLimit.tendsto_nonnegative_compact_indicator_of_null_frontier
    schedule hpath presentations hd he box closedBox.measurableSet boundary
    Q continuousQ compactQ nonnegativeQ profiles nonnegative compactProfiles unitMass

end

end Boltzmann.Molecule.NonfullPhaseBoxProfileLimit
