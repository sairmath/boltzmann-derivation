module

public import Boltzmann.Molecule.Definition93OriginalCrossTopReversedSource
public import Boltzmann.Molecule.Definition93CrossTopReflectedReadbacks
public import Boltzmann.Molecule.Definition93SerialContactNativeBoundarySource
public import Boltzmann.Molecule.Definition93ActualCrossBottomIncidenceFiber
public import Boltzmann.Molecule.Definition93IncomingOMixedNormalization

/-!
# The original cross-top source with its literal native fixed-boundary test


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed79--81,
(9.35)--(9.40), including the stated symmetry of the cases. The genuine
auxiliary G presentation is chosen before every analytic parameter. The
SAME measurable joint test of the original ALL-fixed tuple and complete
raw state is transported through the proved whole two-contact source.

The native serial boundary pair is exchanged and velocity-reversed only
when read in the ORIGINAL F.top0/G.bottom1 chart. On the actual incidence
fiber, sharing and this fixed-reader identity are derived pointwise.
Both signed clocks remain inside the complete reversed decoder. One
original normalization factor cancels exactly one of the two native
radius factors. Equal clocks are removed only under ordinary time volume.

Infinite tests are allowed. There is no supplied support, source law,
measurable-profile, finite-mass, positive reflected-domain or physical
fixed-fiber premise. This is a weighted whole-source identity, not a
marginal or Radon--Nikodym theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossTopBoundarySource

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface SlotZeroOutputJoint
open CollisionJointReversal TwoContactJointReversal OpposedCCJointPairSource
open OpposedCCCrossBottomResidual HardSphere.ActualOutputNormal
open HardSphere.NativeSphereExactHeightLaw
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

private theorem reflected_fixed_reader_of_sharing
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (swapped : data.incidence.Definition73AtomBranchPresentationFamily)
    (sameFirst : swapped F = presentations F)
    (exchanged : SimultaneouslySwapped (presentations G) (swapped G))
    (swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond)
    (jointF jointG : ContactJoint d) (sharing : jointF.2.1.1 = jointG.2.2.1) :
    let state := terminalPairDecoder data wellFormed F G different exhaustive swapped
      bond bondForm uniqueBond swappedSecondBond noEmpty schedule
      (reverseSwapJoint jointG, orientJoint 0 (reverseSwapJoint jointF))
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart
      data wellFormed F G presentations fixed_shape d
    definition73RestrictFixedPhase d data.incidence state.1 =
      chart.symm ((jointG.2.1.2.1, -jointG.2.1.2.2),
        (jointF.2.2.1.1, -jointF.2.2.1.2)) := by
  have sharedTop : (jointF.2.1.1, jointG.2.2.2) = jointG.2.2 :=
    Prod.ext sharing rfl
  let rebuiltG : ContactJoint d :=
    (jointG.1, (jointG.2.1, (jointF.2.1.1, jointG.2.2.2)))
  have rebuiltG_eq : rebuiltG = jointG := by
    dsimp only [rebuiltG]
    rw [sharedTop]
  have reads := CrossTopReflectedReadbacks.terminalPairDecoder_reflected_readbacks
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond fixed_shape noEmpty schedule swapped sameFirst exchanged swappedSecondBond
    jointG.2.2.2 jointF.2.2 (jointF.1, jointF.2.1) (jointG.1, jointG.2.1)
  rcases reads with ⟨_, _, _, _, _, _, _, _, _, _, fixedRead, _⟩
  change definition73RestrictFixedPhase d data.incidence
      (terminalPairDecoder data wellFormed F G different exhaustive swapped
        bond bondForm uniqueBond swappedSecondBond noEmpty schedule
        (reverseSwapJoint rebuiltG, orientJoint 0 (reverseSwapJoint jointF))).1 = _ at fixedRead
  rw [rebuiltG_eq] at fixedRead
  exact fixedRead

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- A genuine presentation is chosen once, before all analytic parameters.
The complete original fixed/raw test has the exact normalized reflected
native boundary representation, retaining arbitrary infinite tests. -/
theorem exists_swapped_presentation_and_normalized_lintegral_joint_fixed_boundary_test
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C) :
    ∃ swapped : data.incidence.Definition73AtomBranchPresentationFamily,
      (∀ atom : data.incidence.Atom, atom ≠ G → swapped atom = presentations atom) ∧
      SimultaneouslySwapped (presentations G) (swapped G) ∧
      (swapped F).bottomEdgeAtSlot 1 = bond ∧
      ∃ swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond,
        ∀ (d : ℕ) (_hd : 2 ≤ d)
          (schedule : data.incidence.Definition73AtomLinearization)
          (epsilon : ℝ) (_he : 0 < epsilon) (omega0 : HardSphere.CollisionNormal d)
          (H : Definition73FixedPhaseConfiguration d data.incidence ×
            Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
          Measurable H →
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
                                  let jointF := outputJoint epsilon z1 timeF
                                    (outputNormal omega0 z1.2 shared.2)
                                    (shared.2 + (w : Velocity d)) shared.2
                                  H (chart.symm ((z7.1, -z7.2), (z1.1, -z1.2)),
                                    terminalPairDecoder data wellFormed F G different exhaustive
                                      swapped bond bondForm uniqueBond swappedSecondBond
                                      noEmpty schedule (reverseSwapJoint jointG,
                                        orientJoint 0 (reverseSwapJoint jointF))))
                              ∂((volume : Measure (Submodule.span ℝ
                                {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)))
                  else 0)
                ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  obtain ⟨swapped, sameAway, exchanged, swappedFirstBond, swappedSecondBond, sourceLaw⟩ :=
    OriginalCrossTopReversedSource.exists_swapped_presentation_and_lintegral_joint_eq_reversed_serial
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond noEmpty hCF hCG
  refine ⟨swapped, sameAway, exchanged, swappedFirstBond, swappedSecondBond, ?_⟩
  intro d hd schedule epsilon he omega0 H hH
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    fun state => H (definition73RestrictFixedPhase d data.incidence state.1, state)
  have readerMeasurable : Measurable (fun state :
      Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1) :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  have hT : Measurable T := hH.comp (readerMeasurable.prodMk measurable_id)
  let decoded : ContactJoint d × ContactJoint d →
      Definition73AllEdgeRealAssociatedVariables d data.incidence := fun joints =>
    terminalPairDecoder data wellFormed F G different exhaustive swapped
      bond bondForm uniqueBond swappedSecondBond noEmpty schedule
      (reverseSwapJoint joints.2, orientJoint 0 (reverseSwapJoint joints.1))
  have reversalMeasurable : Measurable (fun joints : ContactJoint d × ContactJoint d =>
      (reverseSwapJoint joints.2, orientJoint 0 (reverseSwapJoint joints.1))) := by
    unfold reverseSwapJoint orientJoint reversePair
    simp only [ite_true]
    fun_prop
  have decodedMeasurable : Measurable decoded :=
    (measurable_terminalPairDecoder data wellFormed F G different exhaustive swapped
      bond bondForm uniqueBond swappedSecondBond noEmpty schedule).comp reversalMeasurable
  have source := (sourceLaw d (by omega) schedule epsilon he T hT).trans
    (SerialContactNativeBoundarySource.lintegral_two_reverse_contacts_eq_native_boundary
      hd he omega0 (hT.comp decodedMeasurable))
  let c : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
  have normalization := IncomingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow
    d data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    fixed_shape noEmpty epsilon
  have cNonzero : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos he (d - 1))).ne'
  have cFinite : c ≠ ∞ := ENNReal.ofReal_ne_top
  have cancel : ENNReal.ofReal
      (definition73AssociatedEpsilonFactor d data.incidence epsilon) * c = 1 := by
    rw [normalization, ENNReal.ofReal_inv_of_pos (pow_pos he (d - 1))]
    exact ENNReal.inv_mul_cancel cNonzero cFinite
  have normalize (value : ℝ≥0∞) :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ((c * c) * value) = c * value := by
    rw [← mul_assoc, ← mul_assoc, cancel, one_mul]
  have normalized := congrArg (fun value : ℝ≥0∞ =>
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) * value) source
  rw [normalize] at normalized
  refine normalized.trans ?_
  apply congrArg (fun value : ℝ≥0∞ => c * value)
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
    let state := terminalPairDecoder data wellFormed F G different exhaustive swapped
      bond bondForm uniqueBond swappedSecondBond noEmpty schedule
      (reverseSwapJoint jointG, orientJoint 0 (reverseSwapJoint jointF))
    change H (definition73RestrictFixedPhase d data.incidence state.1, state) =
      H (chart.symm ((pair.2.1, -pair.2.2), (pair.1.1, -pair.1.2)), state)
    have fiber := ActualCrossBottomIncidenceFiber.forwardJoint_prescribed_anchor_readbacks
      omega0 he pair.1 pair.2 timeF timeG clockDifferent.symm radial theta alpha
    have anchorPosition : shared.1 + timeF • (shared.2 - pair.1.2) = pair.1.1 :=
      congrArg (fun phase : PhasePoint d => phase.1) fiber.2.2.2
    have sharing : jointF.2.1.1 = jointG.2.2.1 := by
      change (pair.1.1 - timeF • (shared.2 - pair.1.2), shared.2) = shared
      apply Prod.ext
      · calc
          pair.1.1 - timeF • (shared.2 - pair.1.2) =
              (shared.1 + timeF • (shared.2 - pair.1.2)) - timeF • (shared.2 - pair.1.2) :=
            congrArg (fun position : Position d => position - timeF • (shared.2 - pair.1.2))
              anchorPosition.symm
          _ = shared.1 := add_sub_cancel_right _ _
      · rfl
    have fixedRead := reflected_fixed_reader_of_sharing data wellFormed F G different
      exhaustive presentations bond bondForm uniqueBond firstBond fixed_shape noEmpty schedule
      swapped (sameAway F different) exchanged swappedSecondBond jointF jointG sharing
    exact congrArg (fun fixed => H (fixed, state)) fixedRead
  · simp only [ite_eq_right radial]

end

end Boltzmann.Molecule.OriginalCrossTopBoundarySource
