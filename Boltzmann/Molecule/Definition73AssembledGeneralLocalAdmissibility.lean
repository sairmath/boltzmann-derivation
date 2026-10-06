module

public import Boltzmann.Molecule.Definition73AssembledGeneralAdmissibility
public import Boltzmann.Molecule.Definition73AssembledLocalDomain

/-!
# General regular assembly on the original local associated window

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Definition 3.22,
Remark 3.24, Definition 7.3 and Remark 7.4(1), printed pages 27--28,
32--33 and 64--67. Complete regular data of either original atom kind
produce an actually admissible assembled trajectory on the literal closed
associated window after the exact inverse all-edge clock transformation.
The phase coordinates are transformed together with the original times.

The original whole domain D supplies strict parent order. Injectivity of
the original time tuple remains an explicit, separate hypothesis. The
global C/O admissibility theorem supplies all five local fields by
restriction, including the actual piecewise-free-flight break sets.
No independent FreeFlightTrajectory premise or C-only premise is added.

All original edges, labels and empty lines are retained. There is no
positive lowest-layer requirement, clamping of negative real event times,
replacement of D by a total-order sector, time-domain invariance claim,
supplied phase alignment, piece equivalence, prescribed governing rule,
physical indicator, input-weight identification or Proposition 7.5 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d : ℕ}

private theorem localizeGeneralAdmissibleTrajectory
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

/-- Actual inverse-clock assembly from complete regular C/O data is
admissible on the original closed associated window. Parent order is
derived from the whole real domain; time injectivity is not inferred
from that domain and is retained explicitly. -/
theorem admissibleTrajectoryOn_definition73AssembledTrajectory_clockOrigin_symm_of_allRegular_realDomain
    {data : MoleculeData} (hpath : data.incidence.LinePathWellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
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
  exact localizeGeneralAdmissibleTrajectory
    (hpath.admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon shifted hshifted_regular hshifted_order
      hshifted_injective) (associatedReductionTimeWindow data tau.1)

end RawIncidence.LinePathWellFormed

end

end Boltzmann.Molecule
