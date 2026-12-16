module

public import Boltzmann.Molecule.Definition73AssembledCollision
public import Boltzmann.Molecule.Definition73AssembledTrajectoryRegularity

/-!
# Actual assembled velocity continuity at a regular O-atom

Locked source: arXiv:2408.07818v3, Definition 3.7(3), Definition 3.8,
equation (7.4) and Remark 7.4(1), printed pages 27--28 and 64--65.
The original O vector constraints identify the ordered outgoing edge
phases with the incoming phases. The already proved actual assembled
event readers therefore give a right limit equal to the path value.
Actual left continuity completes continuity for each participating label,
including a zero-time event. No two-particle surrogate is introduced.

Every other original particle is continuous by the existing chosen-walk
and port-exhaustivity theorem: injectivity of the entire original time
map excludes a different recorded event at this time. That injectivity
is explicit and is not inferred from partial parent ordering. Other
atom times remain arbitrary real values, and empty lines are retained.

Only the target atom is assumed O and regular. No global C-only law,
positive diameter, dimension lower bound, supplied jump, continuity or
alignment is assumed. This continuity statement alone does not assert
the physical overlap geometry, any maximal-ov-segment correspondence,
an associated reduction, a physical indicator or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Filter Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- At an injectively timed original regular O-atom, every actual assembled
particle has continuous velocity. The two serial labels use their genuine
event values and right germs; other labels use actual incidence exclusion. -/
theorem velocityContinuousAt_definition73AssembledTrajectory_of_regularO_of_injectiveTimes
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    {epsilon : ℝ} (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hinjective : Function.Injective state.2)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom)
    (hO : M.atomKind atom = .O)
    (hregular : state ∈ presentation.definition73RegularContactStateSet epsilon)
    (hzero : 0 ≤ state.2 atom) (particle : Fin M.lineCount) :
    VelocityContinuousAt
      (hpath.definition73AssembledTrajectory labels state.1 state.2)
      particle ⟨state.2 atom, hzero⟩ := by
  let gamma := hpath.definition73AssembledTrajectory labels state.1 state.2
  let time : ℝ≥0 := ⟨state.2 atom, hzero⟩
  let first := labels (M.lineOfEdge (M.portEdge presentation.bottomFirst))
  let second := labels (M.lineOfEdge (M.portEdge presentation.bottomSecond))
  have output : presentation.outgoingPhasePair state.1 =
      presentation.incomingPhasePair state.1 := by
    simpa only [hO, definition73SerialOutput] using hregular.2.2
  have reader := hpath.definition73AssembledTrajectory_presentation_event labels
    state.1 state.2 horder presentation hzero
  have rightPair : ContinuousWithinAt
      (fun query : ℝ≥0 ↦ (gamma query first, gamma query second)) (Ioi time) time := by
    change Tendsto (fun query : ℝ≥0 ↦ (gamma query first, gamma query second))
      (𝓝[Ioi time] time) (𝓝 (gamma time first, gamma time second))
    rw [reader.1]
    simpa only [output] using reader.2
  have glue (current : Fin M.lineCount)
      (right : ContinuousWithinAt (trajectoryVelocity gamma current) (Ioi time) time) :
      VelocityContinuousAt gamma current time := by
    have left := hpath.velocityLeftContinuousAt_definition73AssembledTrajectory
      labels state.1 state.2 current time
    change ContinuousWithinAt (trajectoryVelocity gamma current) (Iic time) time at left
    exact continuousAt_iff_continuous_left_right.mpr
      ⟨left, continuousWithinAt_Ioi_iff_Ici.mp right⟩
  by_cases isFirst : particle = first
  · subst particle
    exact glue first rightPair.fst.snd
  by_cases isSecond : particle = second
  · subst particle
    exact glue second rightPair.snd.snd
  exact hpath.velocityContinuousAt_definition73AssembledTrajectory_of_ne_presentation_of_injectiveTimes
    labels state.1 state.2 hinjective presentation hzero particle isFirst isSecond

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
