module

public import Boltzmann.Molecule.Definition93ActualThirtyThreeASharpDomainRNPairing
public import Boltzmann.Molecule.Definition93ActualThirtyThreeASignedSharpDomainLimit

/-!
# Sharp-domain profile regularization converges to the native signed output



Locked Definition7.3/Remark7.4 printed64--65, Remark8.15 printed73 and
Proposition9.3(1) printed78--79. A compact signed joint test multiplied by
a compact continuous test of ALL fixed labels remains compact. The proved
single-scale sharp-D limit and the complete native weighted-marginal RN
pairing identify its limit with the SAME normalized output function.
No new source law, absolute continuity, L1 or limit premise is assumed.
The literal D, original real times, fixed flags, Q and epsilon factor stay.
This is a compact distributional identity for the actual regular source,
not unrestricted physical Delta or equality at every prescribed fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeAProfileLimitRNOutput

open Classical MeasureTheory Filter Set NonfullFixedCoordinateTransfer
open scoped Topology ENNReal

noncomputable section

/-- The original normalized regularized sharp-D integral tends, in every
compact boundary-test pairing, to the actual native ALL-fixed RN output. -/
theorem tendsto_compact_sharp_domain_native_output
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (W : Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousW : Continuous W) (compactW : HasCompactSupport W)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let boundaryVolume : Measure (Definition73FixedPhaseConfiguration d data.incidence) := volume
    let event := {input : Definition73RealAssociatedVariables d data.incidence ×
        Definition73FixedPhaseConfiguration d data.incidence |
      input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}
    let q := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      event.indicator Q (nonfullFixedCoordinateMeasurableEquiv state)
    let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1
    let positive := (source.withDensity (fun state => ENNReal.ofReal (q state))).map reader
    let negative := (source.withDensity (fun state => ENNReal.ofReal (-q state))).map reader
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let RQ := fun fixed => factor *
      ((positive.rnDeriv boundaryVolume fixed).toReal -
        (negative.rnDeriv boundaryVolume fixed).toReal)
    Tendsto (fun scale : ℝ => factor * ∫ input,
      (event.indicator Q input * W input.2) *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73GlueFixedPhase d data.incidence input.2 input.1.1, input.1.2)).toReal
      ∂((definition73RealAssociatedLebesgueVolume d data.incidence).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))))
      atTop (𝓝 (∫ fixed, W fixed * RQ fixed ∂boundaryVolume)) := by
  let M := data.incidence
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let test : X → ℝ := fun input => Q input * W input.2
  have continuousTest : Continuous test := continuousQ.mul (continuousW.comp continuous_snd)
  have compactTest : HasCompactSupport test := compactQ.mul_right
  have limit := ActualThirtyThreeASignedSharpDomainLimit.tendsto_compact_sharp_domain
    data wellFormed regular shape seven presentations schedule tau hd he test
    continuousTest compactTest profiles nonnegative compactProfiles unitMass
  have sharpTest :
      {input : X | input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator test =
        fun input =>
          {input : X | input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator Q input *
            W input.2 := by
    funext input
    exact Set.indicator_mul_left _ Q (fun point => W point.2)
  rw [sharpTest] at limit
  have normalized := limit.const_mul (definition73AssociatedEpsilonFactor d M epsilon)
  have pairing := ActualThirtyThreeASharpDomainRNPairing.integrable_and_integral_compact_sharp_domain
    data wellFormed regular shape seven presentations schedule tau hd he
    Q continuousQ compactQ W continuousW compactW
  dsimp only at pairing ⊢
  rw [pairing.2]
  exact normalized

end

end Boltzmann.Molecule.ActualThirtyThreeAProfileLimitRNOutput
