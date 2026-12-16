module

public import Boltzmann.Molecule.Definition93OriginalCrossBottomBoundarySource
public import Boltzmann.Molecule.Definition93OriginalCrossBottomIncidenceFixedReadback

/-!
# The original cross-bottom source with a joint native boundary test


Locked arXiv:2408.07818v3, Definition 7.3, printed pages 64--65, and
Proposition 9.3(2), Case 2, printed page 81, (9.39)--(9.40).
An arbitrary measurable test retains both the ORIGINAL ALL-fixed tuple
and the SAME complete raw state. The fixed labels are F.top0/G.bottom1,
read by the existing kind-independent native fixed-pair chart.

The proved normalized whole-source identity supplies the native pair,
both signed clocks, alpha, the exact height sphere and first native
perpendicular integral. Only the test's fixed-coordinate argument is
replaced, by the actual decoder readback on the strict radial cutoff.
Unequal clocks are obtained under ordinary real time volume, never by
restricting an ambient AE statement to a singular contact fiber.

The original normalization and its one remaining radius factor are
unchanged. Infinite tests are allowed. No measurable-profile, source,
alignment, finite-mass or prescribed-physical-boundary law is assumed.
This is a weighted joint-test identity, not yet a marginal/RN theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossBottomBoundaryWeightedTest

open MeasureTheory FixedTopContactSurface SlotZeroOutputJoint
open OpposedCCJointPairSource OpposedCCCrossBottomResidual
open HardSphere.ActualOutputNormal HardSphere.NativeSphereExactHeightLaw
open scoped ENNReal

noncomputable section

/-- The original normalized scheduled C/C source preserves the complete
joint boundary/raw-state test in the actual native incidence formula. -/
theorem normalized_lintegral_joint_fixed_boundary_test
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d)
    {H : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hH : Measurable H) :
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart
      data wellFormed F G presentations fixed_shape d
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, H (definition73RestrictFixedPhase d data.incidence state.1, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ pair : PhasePoint d × PhasePoint d,
          (∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ alpha : ℝ,
            let z1 := pair.1
            let z7 := pair.2
            let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
            if epsilon < ‖zeta‖ then
              (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
                (ENNReal.ofReal (max alpha 0) *
                  (ENNReal.ofReal (‖zeta‖⁻¹) *
                    ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^
                      (((d : ℝ) - 3) / 2)) *
                      ∫⁻ theta : Metric.sphere
                          (0 : (Submodule.span ℝ
                            {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
                        let eta := heightChart (outputNormal omega0 0 zeta)
                          (epsilon / ‖zeta‖) theta
                        let sigma := (timeF - timeG)⁻¹ •
                          (epsilon • (eta : Velocity d) - zeta)
                        let jointG := forwardJoint epsilon z7 timeG eta
                          (z7.2 + alpha • (eta : Velocity d) + sigma)
                        let shared := jointG.2.2.1
                        (ENNReal.ofReal (‖shared.2 - z1.2‖ ^ (-((d : ℝ) - 2))) *
                          ∫⁻ w : (Submodule.span ℝ
                              {(outputNormal omega0 z1.2 shared.2 : Velocity d)})ᗮ,
                            H (chart.symm pair,
                              terminalPairDecoder data wellFormed F G different exhaustive
                                presentations bond bondForm uniqueBond secondBond noEmpty
                                schedule (outputJoint epsilon z1 timeF
                                  (outputNormal omega0 z1.2 shared.2)
                                  (shared.2 + (w : Velocity d)) shared.2, jointG)))
                        ∂((volume : Measure (Submodule.span ℝ
                          {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)))
            else 0)
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    fun state => H (definition73RestrictFixedPhase d data.incidence state.1, state)
  have readerMeasurable : Measurable (fun state :
      Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1) :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  have hT : Measurable T := hH.comp (readerMeasurable.prodMk measurable_id)
  have source := OriginalCrossBottomBoundarySource.normalized_lintegral_joint_eq_native_boundary
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he omega0 hT
  refine source.trans ?_
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
  apply lintegral_congr
  intro pair
  apply lintegral_congr
  intro timeF
  apply lintegral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne timeF] with timeG clockDifferent
  apply lintegral_congr
  intro alpha
  dsimp only
  by_cases radial : epsilon < ‖pair.2.1 - pair.1.1 + timeF • (pair.2.2 - pair.1.2)‖
  · simp only [ite_eq_left radial]
    let zeta := pair.2.1 - pair.1.1 + timeF • (pair.2.2 - pair.1.2)
    apply congrArg (fun value : ℝ≥0∞ =>
      (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ * value)
    apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (max alpha 0) * value)
    apply congrArg (fun value : ℝ≥0∞ =>
      (ENNReal.ofReal (‖zeta‖⁻¹) *
        ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2))) * value)
    apply lintegral_congr
    intro theta
    let eta := heightChart (outputNormal omega0 0 zeta) (epsilon / ‖zeta‖) theta
    let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
    let jointG := forwardJoint epsilon pair.2 timeG eta
      (pair.2.2 + alpha • (eta : Velocity d) + sigma)
    let shared := jointG.2.2.1
    apply congrArg (fun value : ℝ≥0∞ =>
      ENNReal.ofReal (‖shared.2 - pair.1.2‖ ^ (-((d : ℝ) - 2))) * value)
    apply lintegral_congr
    intro w
    let jointF := outputJoint epsilon pair.1 timeF
      (outputNormal omega0 pair.1.2 shared.2) (shared.2 + (w : Velocity d)) shared.2
    let state := terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
    change H (definition73RestrictFixedPhase d data.incidence state.1, state) =
      H (chart.symm pair, state)
    have reads := OriginalCrossBottomIncidenceFixedReadback.terminalPairDecoder_incidence_fixed_readbacks
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule omega0 omega0 he pair.1 pair.2
      timeF timeG clockDifferent.symm radial theta alpha w
    exact congrArg (fun fixed => H (fixed, state)) reads.1
  · simp only [ite_eq_right radial]

end

end Boltzmann.Molecule.OriginalCrossBottomBoundaryWeightedTest
