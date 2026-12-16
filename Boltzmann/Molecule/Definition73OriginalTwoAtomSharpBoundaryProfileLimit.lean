module

public import Boltzmann.Molecule.Definition73OriginalTwoAtomTimeDomainBoundary
public import Boltzmann.Molecule.Definition73NonfullSharpDomainProfileLimit

/-!
# Every original two-atom bond configuration retains the sharp profile pairing


Locked Definition7.3/Remark7.4, printed64--65, and Proposition9.3(2),
printed79--82. Actual unwindowed frontier nullity is derived for arbitrary
genuine bond slots, then used in the existing joint sharp-domain limit.
The original continuous compact raw base, SAME strict-time indicator,
ALL-fixed continuous test, native volume and one common profile scale
remain unchanged. No inner limit exchange or supplied source identity,
profile-limit law, nullity or integrability is used.

The arbitrary-slot result covers all four original serial configurations
without a graph reflection or a fixed-label permutation. It is not an
arbitrary measurable-input or every-prescribed physical-fiber limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoAtomSharpBoundaryProfileLimit

open Classical MeasureTheory Filter Set NonfullFixedCoordinateTransfer
open scoped Topology

noncomputable section

/-- The original sharp-time test paired with ALL fixed parameters has the
same common-profile limit and original raw-source integral. -/
theorem tendsto_sharp_profile_boundary_pairing
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (firstSlot secondSlot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot firstSlot = bond)
    (secondBond : (presentations G).topEdgeAtSlot secondSlot = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousPhi : Continuous phi)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator Q
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    Tendsto (fun scale : ℝ => factor *
      ∫ input : Definition73RealAssociatedVariables d data.incidence ×
          Definition73FixedPhaseConfiguration d data.incidence,
        (sharpQ (definition73GlueFixedPhase d data.incidence input.2 input.1.1,
            input.1.2) * phi input.2) *
          (definition73AllEdgeProfileFluxProduct presentations epsilon
            (definition73ScaledLocalResidualProfiles profiles scale)
            (definition73GlueFixedPhase d data.incidence input.2 input.1.1,
              input.1.2)).toReal
        ∂((definition73RealAssociatedLebesgueVolume d data.incidence).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))))
      atTop (𝓝 (factor * ∫ state,
        sharpQ state * phi (definition73RestrictFixedPhase d data.incidence state.1)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) := by
  let X := Definition73RealAssociatedVariables d data.incidence ×
    Definition73FixedPhaseConfiguration d data.incidence
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)
  let rawEvent := {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
    state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}
  let event : Set X := {input |
    input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}
  let sharpQ := rawEvent.indicator Q
  let jointTest : X → ℝ := fun input => Q (chart.symm input) * phi input.2
  have jointContinuous : Continuous jointTest :=
    (continuousQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv_symm).mul
      (continuousPhi.comp continuous_snd)
  have pullbackCompact : HasCompactSupport (fun input => Q (chart.symm input)) :=
    compactQ.comp_homeomorph
      (nonfullFixedCoordinateHomeomorph (d := d) (M := data.incidence)).symm
  have jointCompact : HasCompactSupport jointTest := pullbackCompact.mul_right
  have sameTest (input : X) :
      event.indicator jointTest input = sharpQ (chart.symm input) * phi input.2 := by
    by_cases member : input ∈ event
    · have rawMember : chart.symm input ∈ rawEvent := member
      simp only [Set.indicator_of_mem member, sharpQ, Set.indicator_of_mem rawMember, jointTest]
    · have rawOutside : chart.symm input ∉ rawEvent := member
      simp only [Set.indicator_of_notMem member, sharpQ,
        Set.indicator_of_notMem rawOutside, zero_mul]
  have target :
      (∫ input, event.indicator jointTest input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
      ∫ state, sharpQ state * phi (definition73RestrictFixedPhase d data.incidence state.1)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    rw [nonfullFixedRegularJointMeasure, integral_map_equiv]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun state => by
      dsimp only
      rw [sameTest, chart.symm_apply_apply]
      rfl
  have boundary := OriginalTwoAtomTimeDomainBoundary.nonfull_time_frontier_preimage_eq_zero
    data wellFormed F G different exhaustive presentations firstSlot secondSlot bond bondForm
    uniqueBond firstBond secondBond noEmpty schedule tau hd he
  have convergence := NonfullSharpDomainProfileLimit.tendsto_compact_sharp_domain_of_boundary_null
    schedule wellFormed.linePathWellFormed presentations data.layers tau hd he boundary
    jointTest jointContinuous jointCompact profiles nonnegative compactProfiles unitMass
  change Tendsto (fun scale : ℝ =>
    ∫ input, event.indicator jointTest input *
      (definition73AllEdgeProfileFluxProduct presentations epsilon
        (definition73ScaledLocalResidualProfiles profiles scale)
        (definition73GlueFixedPhase d data.incidence input.2 input.1.1,
          input.1.2)).toReal
      ∂((definition73RealAssociatedLebesgueVolume d data.incidence).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))))
    atTop (𝓝 (∫ input, event.indicator jointTest input
      ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) at convergence
  rw [target] at convergence
  apply (convergence.const_mul
    (definition73AssociatedEpsilonFactor d data.incidence epsilon)).congr'
  apply Filter.Eventually.of_forall
  intro scale
  dsimp only
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun input => by
    dsimp only
    rw [sameTest]
    rfl

end

end Boltzmann.Molecule.OriginalTwoAtomSharpBoundaryProfileLimit
