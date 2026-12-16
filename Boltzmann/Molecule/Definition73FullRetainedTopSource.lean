module

public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Boltzmann.Molecule.Definition73FullRegularAssociatedMeasure

/-!
# The actual full regular source is its unique retained-top fiber

For an explicitly full ORIGINAL molecule the literal fixed-top edge
carrier is empty. Its existing native product volume is exactly Dirac at
ANY supplied fixed-top tuple. Thus the proved positive-dimension/radius
joint assembly identifies the genuine retained-top kernel with the
existing scheduled regular joint source, without normalizing its mass.

The original full-real source then equals the literal star/time image of
that fiber, by its already established all-edge chart and exact inverse.
The SAME arbitrary nonnegative test retains every real atom time and all
bottom and empty-line phases. No cut output is assumed full; no new
measure, source identity premise, physical indicator or Delta claim is
introduced. The positivity hypotheses remain those of backward assembly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FullRetainedTopSource

open Classical MeasureTheory
open RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
  (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)

local notation "Raw" => Definition73AllEdgeRealAssociatedVariables d M
local notation "Integrated" => Definition73RealAssociatedVariables d M
local notation "chart" =>
  definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull
local notation "fiber" =>
  retainedFixedTopKernel (M := M) (d := d) schedule hpath presentations epsilon
local notation "source" =>
  schedule.definition73FullRegularAssociatedMeasure (d := d) hfull hpath presentations epsilon

include hfull hd hepsilon

/-- The literal empty fixed-top volume is a unit Dirac at the supplied
tuple. It collapses the established joint assembly to this actual fiber;
neither the fiber nor the resulting source is normalized. -/
theorem retainedFixedTopKernel_eq_joint_of_full
    (fixed : FixedTopPhase d M) :
    fiber fixed = schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  classical
  letI : IsEmpty (FixedTopEdge M) := ⟨fun edge =>
    ((M.isFull_iff_no_fixedEnd).mp hfull edge.val.val)
      ((M.mem_fixedEndEdges edge.val.val).mp edge.property)⟩
  have volumeFixed : (volume : Measure (FixedTopPhase d M)) = Measure.dirac fixed :=
    Measure.volume_pi_eq_dirac fixed
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have joint := lintegral_joint_eq_retainedFixedTop
    schedule hpath presentations hd hepsilon hQ
  rw [volumeFixed, lintegral_dirac] at joint
  exact joint.symm

/-- The original independently constructed full-real source is exactly
the star/time image of its actual retained-top fiber. The inverse full
chart is literal restriction, not a replacement carrier or source law. -/
theorem retainedFixedTopKernel_map_star_of_full
    (fixed : FixedTopPhase d M) :
    (fiber fixed).map (fun state : Raw =>
      (definition73RestrictStarPhase d M state.1, state.2)) = source := by
  rw [retainedFixedTopKernel_eq_joint_of_full
    schedule hfull hpath presentations hd hepsilon fixed]
  change (schedule.definition73ScheduledRegularJointMeasure
    (d := d) presentations epsilon).map (chart).symm = source
  rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge
    hfull hpath presentations epsilon,
    Measure.map_map (chart).symm.measurable (chart).measurable]
  have inverse : (chart).symm ∘ (chart) = id := by
    funext input
    exact (chart).symm_apply_apply input
  rw [inverse, Measure.map_id]

/-- SAME original integrated-coordinate observable of all star phases
and signed real clocks, evaluated against the genuine full-real source
or against its unique retained-top raw fiber. -/
theorem lintegral_fullRegularAssociatedMeasure_eq_retainedFixedTop
    (fixed : FixedTopPhase d M) {Q : Integrated → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ integrated, Q integrated ∂source) =
      ∫⁻ state, Q (definition73RestrictStarPhase d M state.1, state.2) ∂fiber fixed := by
  have hread : Measurable (fun state : Raw =>
      (definition73RestrictStarPhase d M state.1, state.2)) :=
    ((measurable_definition73RestrictStarPhase d M).comp measurable_fst).prodMk measurable_snd
  calc
    _ = ∫⁻ integrated, Q integrated
        ∂(fiber fixed).map (fun state : Raw =>
          (definition73RestrictStarPhase d M state.1, state.2)) :=
      congrArg (fun measure : Measure Integrated => ∫⁻ integrated, Q integrated ∂measure)
        (retainedFixedTopKernel_map_star_of_full
          schedule hfull hpath presentations hd hepsilon fixed).symm
    _ = _ := lintegral_map hQ hread

end

end Boltzmann.Molecule.FullRetainedTopSource
