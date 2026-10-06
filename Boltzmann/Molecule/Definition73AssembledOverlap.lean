module

public import Boltzmann.Molecule.Definition73AssembledOverlapContinuity

/-!
# Genuine physical overlaps of the actual assembled trajectory

Locked source: arXiv:2408.07818v3, Definition 3.7(3), Definition 3.8,
equation (7.4) and Remark 7.4(1), printed pages 27--28 and 64--65.
At an original regular O-atom the actual incoming trajectory values
have the prescribed contact radius and incoming sign. Positive diameter
normalizes the literal original normal, oriented from the second bottom
branch to the first. The actual normalized bottom-port labels are proved
distinct by the original line-path certificate.

The previously derived velocity continuity gives an actual OverlapAtPair,
not a supplied overlap or a two-particle replacement trajectory. Since
every actual particle is continuous at this time, there is no collision
of any pair at the same time. The latter conclusion needs no positive
diameter assumption. Only the target atom is O and regular; other atoms
may be C or O and their times may be arbitrary real numbers.

Strict parent ordering and injectivity of the original complete time map
remain explicit. In particular, the whole partial-order domain alone is
not asserted to exclude simultaneous events. Zero-time events, original
labels and all empty lines remain. This is not a maximal-segment
equivalence, global admissibility, an associated topological reduction,
prescribed dynamics, a physical indicator or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal InnerProductSpace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- A regular O-atom is a genuine overlap of its actual ordered pair in
the assembled trajectory, with the canonical original contact normal. -/
theorem overlapAtPair_definition73AssembledTrajectory_of_injectiveTimes
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hinjective : Function.Injective state.2)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom)
    (hO : M.atomKind atom = .O)
    (hregular : state ∈ presentation.definition73RegularContactStateSet epsilon)
    (hzero : 0 ≤ state.2 atom) :
    OverlapAtPair epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2)
      ⟨state.2 atom, hzero⟩
      (labels (M.lineOfEdge (M.portEdge presentation.bottomFirst)))
      (labels (M.lineOfEdge (M.portEdge presentation.bottomSecond)))
      (definition73ContactNormal epsilon
        (state.2 atom, presentation.incomingPhasePair state.1)) := by
  let gamma := hpath.definition73AssembledTrajectory labels state.1 state.2
  let time : ℝ≥0 := ⟨state.2 atom, hzero⟩
  let first := labels (M.lineOfEdge (M.portEdge presentation.bottomFirst))
  let second := labels (M.lineOfEdge (M.portEdge presentation.bottomSecond))
  let incoming := presentation.incomingPhasePair state.1
  let omega := definition73ContactNormal epsilon ((time : ℝ), incoming)
  have strict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) := hregular.1
  have radius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon := hregular.2.1
  have reader := hpath.definition73AssembledTrajectory_presentation_event labels
    state.1 state.2 horder presentation hzero
  have firstValue : gamma time first = Kinetic.freeTransport (time : ℝ) incoming.1 :=
    congrArg Prod.fst reader.1
  have secondValue : gamma time second = Kinetic.freeTransport (time : ℝ) incoming.2 :=
    congrArg Prod.snd reader.1
  have normal : ‖omega‖ = 1 :=
    norm_definition73ContactNormal hepsilon ((time : ℝ), incoming) radius
  have coefficient : collisionCoefficient incoming.1.2 incoming.2.2 omega < 0 := by
    change ⟪incoming.1.2 - incoming.2.2,
      epsilon⁻¹ • (incoming.1.1 - incoming.2.1 +
        (time : ℝ) • (incoming.1.2 - incoming.2.2))⟫_ℝ < 0
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hepsilon) strict
  have contact : PrecollisionalAtNormal epsilon (gamma time first)
      (gamma time second) omega := by
    rw [firstValue, secondValue]
    refine ⟨⟨?_, normal⟩, coefficient.le⟩
    change (incoming.1.1 + (time : ℝ) • incoming.1.2) -
        (incoming.2.1 + (time : ℝ) • incoming.2.2) = epsilon • omega
    dsimp only [omega, definition73ContactNormal]
    rw [smul_smul, mul_inv_cancel₀ hepsilon.ne', one_smul]
    module
  exact
    { precollisional :=
        ⟨hpath.definition73AssembledTrajectory_presentation_labels_ne labels presentation,
          contact⟩
      firstContinuous :=
        hpath.velocityContinuousAt_definition73AssembledTrajectory_of_regularO_of_injectiveTimes
          labels state hinjective horder presentation hO hregular hzero first
      secondContinuous :=
        hpath.velocityContinuousAt_definition73AssembledTrajectory_of_regularO_of_injectiveTimes
          labels state hinjective horder presentation hO hregular hzero second }

/-- No actual collision of any particle pair occurs at this regular
O-event: all original assembled velocities are continuous there. -/
theorem not_collisionAt_definition73AssembledTrajectory_of_regularO_of_injectiveTimes
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    {epsilon : ℝ} (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hinjective : Function.Injective state.2)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom)
    (hO : M.atomKind atom = .O)
    (hregular : state ∈ presentation.definition73RegularContactStateSet epsilon)
    (hzero : 0 ≤ state.2 atom) :
    ¬ CollisionAt epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) ⟨state.2 atom, hzero⟩ := by
  rintro ⟨first, second, normal, collision⟩
  exact collision.discontinuities.first
    (hpath.velocityContinuousAt_definition73AssembledTrajectory_of_regularO_of_injectiveTimes
      labels state hinjective horder presentation hO hregular hzero first)

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
