module

public import Boltzmann.Molecule.Definition73AssembledGeneralAdmissibility
public import Boltzmann.Molecule.Definition73RegularClockCoordinates
public import Boltzmann.HardSphere.RegularTrajectory
public import Mathlib.Data.Set.Card

/-!
# Actual finite collision times of complete regular C/O assemblies

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, equations
(7.3)--(7.4), and Remark 7.4(1), printed pages 27--28 and 64--65.
The existing global admissibility and exact discontinuity classification
identify actual collisions with the nonnegative original C-event times.
No O-event is counted. Negative real times are excluded by the literal
preimage under the nonnegative-time inclusion, not clamped to zero.

The original finite atom carrier gives genuine global collision finiteness
and the bound by the number of C-atoms; hence every closed horizon is
regular. This is a bound for this actual assembled trajectory, not a BFK
or Alexander bound for arbitrary trajectories. Zero events and zero-time
collisions retain their original meaning.

The final readers apply to the literal inverse all-edge clock change,
with arbitrary real origin and no new layer, nonnegative-time, or
whole-domain hypothesis. The simultaneous phase/time change is essential.
No governing-property compatibility, prescribed certificate, selected
history oracle, physical indicator, or T-dynamics identification is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The actual global collision set is exactly the nonnegative preimage
of the original real C-event time range, including time zero. -/
theorem collisionTimes_definition73AssembledTrajectory_eq_collisionAtomTimes
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) :
    collisionTimes epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2) =
      (fun query : ℝ≥0 ↦ (query : ℝ)) ⁻¹'
        Set.range (fun atom : M.CollisionAtom ↦ state.2 atom.1) := by
  rw [(hpath.admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
    labels presentations hepsilon state hregular horder hinjective).collisionTimes_eq]
  exact hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_eq_collisionAtomTimes
    labels presentations hepsilon state hregular horder hinjective

/-- Actual collisions form a finite global set even without regular
contact assumptions: every collision is an actual velocity jump. -/
theorem collisionTimes_definition73AssembledTrajectory_finite
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (epsilon : ℝ) :
    (collisionTimes epsilon
      (hpath.definition73AssembledTrajectory labels phases times)).Finite :=
  (hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_finite
    labels phases times).subset collisionTimes_subset_velocityDiscontinuityTimes

/-- The complete regular C/O assembly has at most one actual collision
per original C-atom; negative-time atoms contribute no collision. -/
theorem collisionTimes_definition73AssembledTrajectory_ncard_le
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) :
    (collisionTimes epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2)).ncard ≤
        Fintype.card M.CollisionAtom := by
  rw [hpath.collisionTimes_definition73AssembledTrajectory_eq_collisionAtomTimes
    labels presentations hepsilon state hregular horder hinjective]
  have timeInjective : Function.Injective (fun atom : M.CollisionAtom ↦ state.2 atom.1) :=
    hinjective.comp Subtype.val_injective
  have bound := Set.ncard_le_ncard_of_injOn
    (s := (fun query : ℝ≥0 ↦ (query : ℝ)) ⁻¹'
      Set.range (fun atom : M.CollisionAtom ↦ state.2 atom.1))
    (t := Set.range (fun atom : M.CollisionAtom ↦ state.2 atom.1))
    (fun query : ℝ≥0 ↦ (query : ℝ)) (fun _ member ↦ member)
    NNReal.coe_injective.injOn (Set.finite_range _)
  rw [Set.ncard_range_of_injective timeInjective, Nat.card_eq_fintype_card] at bound
  exact bound

/-- Every closed horizon of the actual complete regular C/O assembly is
regular; both admissibility and collision finiteness are derived. -/
theorem regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) (horizon : ℝ≥0) :
    RegularTrajectoryOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon where
  admissible := hpath.admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
    labels presentations hepsilon state hregular horder hinjective
  collisionTimesFinite :=
    (hpath.collisionTimes_definition73AssembledTrajectory_finite
      labels state.1 state.2 epsilon).inter_of_left (Set.Iic horizon)

private theorem inverseClock_regular_order_injective
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon origin : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
    (∀ atom, shifted ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
      (∀ parent child, M.Parent parent child → shifted.2 child < shifted.2 parent) ∧
        Function.Injective shifted.2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon origin ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state)).mp
    simpa only [MeasurableEquiv.apply_symm_apply] using hregular atom
  · intro parent child relation
    change state.2 child - origin < state.2 parent - origin
    exact sub_lt_sub_right (horder parent child relation) origin
  · intro first second equal
    apply hinjective
    change state.2 first - origin = state.2 second - origin at equal
    linarith

/-- The actual inverse-clock assembly has exactly the shifted original
C-event times that are nonnegative in that same clock. -/
theorem collisionTimes_definition73AssembledTrajectory_clockOrigin_symm
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) (origin : ℝ) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
    collisionTimes epsilon
        (hpath.definition73AssembledTrajectory labels shifted.1 shifted.2) =
      (fun query : ℝ≥0 ↦ (query : ℝ)) ⁻¹'
        Set.range (fun atom : M.CollisionAtom ↦ state.2 atom.1 - origin) := by
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  obtain ⟨regular, ordered, injective⟩ :=
    inverseClock_regular_order_injective presentations epsilon origin state
      hregular horder hinjective
  exact hpath.collisionTimes_definition73AssembledTrajectory_eq_collisionAtomTimes
    labels presentations hepsilon shifted regular ordered injective

/-- Every closed horizon is regular after the actual simultaneous inverse
clock change; the origin is arbitrary real, not necessarily nonnegative. -/
theorem regularTrajectoryOn_definition73AssembledTrajectory_clockOrigin_symm
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) (origin : ℝ) (horizon : ℝ≥0) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
    RegularTrajectoryOn epsilon
      (hpath.definition73AssembledTrajectory labels shifted.1 shifted.2) horizon := by
  obtain ⟨regular, ordered, injective⟩ :=
    inverseClock_regular_order_injective presentations epsilon origin state
      hregular horder hinjective
  exact hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    labels presentations hepsilon _ regular ordered injective horizon

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
