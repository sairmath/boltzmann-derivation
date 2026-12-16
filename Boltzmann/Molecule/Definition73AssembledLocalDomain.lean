module

public import Boltzmann.Molecule.Definition73AssembledAdmissibility
public import Boltzmann.Molecule.Definition73RegularClockCoordinates
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Boltzmann.Molecule.AssociatedTopologicalReduction

/-!
# Original-domain assembly in the actual local associated clock

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Definition 3.22,
Remark 3.24, Definition 7.3 and Remark 7.4(1), printed pages 27--28,
32--33 and 64--67. The original real domain is translated by the exact
origin `(ellLo - 1) * tau`. Its event times then lie strictly inside their
own local layer windows and the actual associated-transport horizon.
The phase coordinates are changed by the inverse of the existing all-edge
clock equivalence, not merely by subtracting a number from the times.

Complete regular C-data with an explicitly injective time tuple produce
the actual assembled trajectory, admissible on the original closed local
window. Parent order comes from the whole domain D; time injectivity does
not. The restriction proof reuses the derived global piecewise-free-flight
break sets and does not introduce a separate FreeFlightTrajectory premise.

These real-coordinate statements need no positive lowest-layer hypothesis:
even when the origin is negative, the translated events have the stated
local bounds. No translation of a negative query on the nonnegative axis,
time-domain invariance, maximal-piece equivalence, prescribed governing
rule, physical indicator, input-weight identification or Proposition 7.5
claim is made. All original labels, edges and empty lines are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d : ℕ}

/-- The exact inverse-clock time reader lies in the strict interior of its
literal local layer window and of the associated-transport window. The
displayed real endpoints are precisely the coerced nonnegative endpoints
of `associatedLayerTimeWindow` and `associatedReductionTimeWindow`. -/
theorem definition73AllEdgeClockOrigin_symm_time_mem_localWindows
    (data : MoleculeData) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (atom : data.incidence.Atom) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    shifted.2 atom ∈ Set.Ioo
        ((((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ) *
          (tau.1 : ℝ))
        (((((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) + 1 : ℕ) : ℝ) *
          (tau.1 : ℝ)) ∧
      shifted.2 atom ∈ Set.Ioo 0 (associatedTransportTime data tau.1 : ℝ) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  change (state.2 atom - origin ∈ Set.Ioo _ _) ∧
    state.2 atom - origin ∈ Set.Ioo 0 (associatedTransportTime data tau.1 : ℝ)
  have hcast : (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ) =
      ((data.layers.atomLayer atom).1 : ℝ) - (data.layers.bounds.ellLo : ℝ) :=
    Nat.cast_sub (AtomLayer.lower_le (data.layers.atomLayer atom))
  have hlower :
      (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ) *
          (tau.1 : ℝ) < state.2 atom - origin := by
    calc
      _ = (((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) - origin := by
        rw [hcast]
        dsimp only [origin]
        ring
      _ < state.2 atom - origin := sub_lt_sub_right (hD.1 atom).1 origin
  have hupper : state.2 atom - origin <
      ((((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) + 1 : ℕ) : ℝ) *
        (tau.1 : ℝ) := by
    calc
      _ < ((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) - origin :=
        sub_lt_sub_right (hD.1 atom).2 origin
      _ = _ := by
        simp only [Nat.cast_add, Nat.cast_one, hcast]
        dsimp only [origin]
        ring
  have hlower_nonnegative : 0 ≤
      (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ) *
        (tau.1 : ℝ) := mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
  have hcount : (data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 ≤
      data.layers.bounds.ellHi - data.layers.bounds.ellLo + 1 := by
    have hupperNat := AtomLayer.le_upper (data.layers.atomLayer atom)
    omega
  have hupper_horizon :
      ((((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) + 1 : ℕ) : ℝ) *
          (tau.1 : ℝ) ≤ (associatedTransportTime data tau.1 : ℝ) := by
    simp only [associatedTransportTime, associatedLayerCount,
      NNReal.coe_mul, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (NNReal.coe_nonneg _)
  exact ⟨⟨hlower, hupper⟩, hlower_nonnegative.trans_lt hlower,
    hupper.trans_le hupper_horizon⟩

private theorem localizeAdmissibleTrajectory
    {N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma) (times : Set ℝ≥0) :
    AdmissibleTrajectoryOn epsilon gamma times where
  piecewiseAffine particle := by
    rcases admissible.piecewiseAffine particle with ⟨breaks, hdiscrete, hflight⟩
    refine ⟨breaks, hdiscrete.mono Set.inter_subset_left, ?_⟩
    intro first last _ _ hlt hdisjoint
    exact hflight first last hlt hdisjoint
  positionContinuous particle := (admissible.positionContinuous particle).continuousOn
  velocityLeftContinuous particle time _ :=
    (admissible.velocityLeftContinuous particle time).mono Set.inter_subset_right
  discontinuityTimesDiscrete :=
    admissible.discontinuityTimesDiscrete.mono Set.inter_subset_left
  collisionLaw _ hdiscontinuous := admissible.collisionLaw hdiscontinuous

namespace RawIncidence.LinePathWellFormed

/-- Actual inverse-clock assembly is admissible on the exact associated
local window. The original whole D supplies parent order, while the
separate time-injectivity hypothesis remains explicit. -/
theorem admissibleTrajectoryOn_definition73AssembledTrajectory_clockOrigin_symm_of_realDomain
    {data : MoleculeData} (hpath : data.incidence.LinePathWellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hC : data.incidence.IsCMolecule)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (hinjective : Function.Injective state.2) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    AdmissibleTrajectoryOn epsilon
      (hpath.definition73AssembledTrajectory labels shifted.1 shifted.2)
      (associatedReductionTimeWindow data tau.1) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  have hshifted_regular : ∀ atom,
      shifted ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon origin shifted).mp
    simpa only [shifted, MeasurableEquiv.apply_symm_apply] using hregular atom
  have hshifted_order : ∀ parent child, data.incidence.Parent parent child →
      shifted.2 child < shifted.2 parent := by
    intro parent child hparent
    change state.2 child - origin < state.2 parent - origin
    exact sub_lt_sub_right (hD.2 parent child hparent) origin
  have hshifted_injective : Function.Injective shifted.2 := by
    intro first second equal
    apply hinjective
    change state.2 first - origin = state.2 second - origin at equal
    linarith
  exact localizeAdmissibleTrajectory
    (hpath.admissibleTrajectory_definition73AssembledTrajectory_of_injectiveTimes
      labels presentations hepsilon shifted hC hshifted_regular hshifted_order
      hshifted_injective) (associatedReductionTimeWindow data tau.1)

end RawIncidence.LinePathWellFormed

end

end Boltzmann.Molecule
