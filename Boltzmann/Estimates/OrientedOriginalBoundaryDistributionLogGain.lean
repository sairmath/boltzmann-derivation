module

public import Boltzmann.Estimates.OrientedActualOriginalLogMarginalDomination
public import Boltzmann.Molecule.Definition73NonfullJointProfileLimit
public import Boltzmann.Molecule.Definition73CanonicalResidualProfile

/-!
# Original compact boundary distributional logarithmic gain

Locked arXiv:2408.07818v3, Definition 7.3(4),
equations (7.3)--(7.6), and Proposition 9.3(1), printed pages 64--65 and 78--79.

The actual COMMON-SCALE positive canonical residual profiles are tested
against the SAME original continuous compact Q and a continuous compact
test of ALL original fixed-end phases. Their normalized joint limit is
the actual original regular-source integral. Domination of the original
|Q|-weighted fixed marginal gives the native L1 boundary-test estimate.
In particular, Q times the boundary test is NOT supplied to the unit-bound
gain theorem: the marginal domination is applied to Q itself.

The profiles are constructed compact unit-mass bumps in the unchanged local
residual volume. Both required real integrability statements are derived,
not assumed. No source law, every-fixed-fiber equality, independent cut
input, ambient AE restriction or density identification is added.

This is an actual compact-test distributional estimate for the literal
printed residual and flux approximation in the explicit oriented (9.22)
case. It does not assert convergence with discontinuous physical/domain
indicators inserted into the approximants, different regularization rates,
other orientations, or complete Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedOriginalBoundaryDistributionLogGain

open Classical MeasureTheory Filter
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open OrientedActualOriginalLogMarginalDomination
open scoped ENNReal Topology

noncomputable section

/-- The literal normalized common-scale profile integrals converge, and
their exact limit has the coefficient-one native boundary L1-test bound.
All original fixed phases, clocks, support conditions and epsilon factors
remain; the canonical profiles introduce no profile-existence premise. -/
theorem tendsto_normalized_profile_and_abs_boundary_test_le_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let q : ℝ := 1 + 1 / Real.log 2
      let Kbox : ℝ := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * (tau.1 : ℝ)) +
          4 * (tau.1 : ℝ) * (16 : ℝ) ^ (d - 1) +
          (tau.1 : ℝ) * (3 + T) * (2 * (3 + T)) ^ d)
      epsilon ≤ Real.exp (-(max 1 Kbox)))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (bound : ∀ state, |Q state| ≤ 1)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      (epsilon ^ (1 - upsilon) ≤
          max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).1‖
            ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
        epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|))
    (phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousPhi : Continuous phi) (compactPhi : HasCompactSupport phi) :
    let limitValue := definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ state, Q state * phi (definition73RestrictFixedPhase d data.incidence state.1)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    Tendsto (fun scale : ℝ =>
      definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ input : Definition73RealAssociatedVariables d data.incidence ×
            Definition73FixedPhaseConfiguration d data.incidence,
          (Q (definition73GlueFixedPhase d data.incidence input.2 input.1.1, input.1.2) *
            phi input.2) *
            (definition73AllEdgeProfileFluxProduct presentations epsilon
              (definition73ScaledLocalResidualProfiles
                (fun _ => definition73CanonicalLocalResidualProfile d) scale)
              (definition73GlueFixedPhase d data.incidence input.2 input.1.1,
                input.1.2)).toReal
          ∂((definition73RealAssociatedLebesgueVolume d data.incidence).prod
            (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))))
      atTop (𝓝 limitValue) ∧
    |limitValue| ≤
      (epsilon ^ upsilon * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)) *
        ∫ fixed : Definition73FixedPhaseConfiguration d data.incidence, |phi fixed| := by
  let source := schedule.definition73ScheduledRegularJointMeasure
    (d := d) presentations epsilon
  let boundaryVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let gain := epsilon ^ upsilon *
    |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)
  let test := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    Q state * phi (reader state)
  let jointTest := fun input : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence =>
    Q (chart.symm input) * phi input.2
  have readerContinuous : Continuous reader :=
    continuous_nonfullFixedCoordinateMeasurableEquiv.snd
  have testContinuous : Continuous test :=
    continuousQ.mul (continuousPhi.comp readerContinuous)
  have testCompact : HasCompactSupport test := compactQ.mul_right
  have pullbackCompact : HasCompactSupport (fun input => Q (chart.symm input)) :=
    compactQ.comp_homeomorph
      (nonfullFixedCoordinateHomeomorph (d := d) (M := data.incidence)).symm
  have jointContinuous : Continuous jointTest :=
    (continuousQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv_symm).mul
      (continuousPhi.comp continuous_snd)
  have jointCompact : HasCompactSupport jointTest := pullbackCompact.mul_right
  have testL1 : Integrable test source :=
    integrable_definition73ScheduledRegularJointMeasure_compact schedule
      wellFormed.linePathWellFormed presentations epsilon test testContinuous testCompact
  have phiL1 : Integrable phi boundaryVolume :=
    continuousPhi.integrable_of_hasCompactSupport compactPhi
  have target :
      (∫ input, jointTest input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
      ∫ state, test state ∂source := by
    rw [nonfullFixedRegularJointMeasure, integral_map_equiv]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun state => by
      change Q (chart.symm (chart state)) * phi ((chart state).2) = test state
      rw [chart.symm_apply_apply]
      rfl
  have convergence := tendsto_integral_scaledProfileFluxProduct_nonfull_joint_compact
    schedule wellFormed.linePathWellFormed presentations (by omega) he
    jointTest jointContinuous jointCompact
    (fun _ => definition73CanonicalLocalResidualProfile d)
    (fun _ => definition73CanonicalLocalResidualProfile_nonneg d)
    (fun _ => hasCompactSupport_definition73CanonicalLocalResidualProfile d)
    (fun _ => integral_definition73CanonicalLocalResidualProfile d)
  rw [target] at convergence
  change Tendsto _ atTop (𝓝 (factor * ∫ state, test state ∂source)) ∧
    |factor * ∫ state, test state ∂source| ≤ gain * ∫ fixed, |phi fixed| ∂boundaryVolume
  constructor
  · exact convergence.const_mul factor
  · have marginal := normalized_weighted_joint_fixed_le_volume
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd2 he tau hsmall upsilon hupsilon
      Cstar Q continuousQ.measurable bound support
    change ENNReal.ofReal factor •
        ((source.withDensity (fun state => ENNReal.ofReal |Q state|)).map reader) ≤
      ENNReal.ofReal gain • boundaryVolume at marginal
    have phiMeasurable : Measurable (fun fixed => ENNReal.ofReal |phi fixed|) :=
      ENNReal.measurable_ofReal.comp continuousPhi.measurable.abs
    have weightMeasurable : Measurable (fun state => ENNReal.ofReal |Q state|) :=
      ENNReal.measurable_ofReal.comp continuousQ.measurable.abs
    have marginalTest :
        (∫⁻ fixed, ENNReal.ofReal |phi fixed|
          ∂(source.withDensity (fun state => ENNReal.ofReal |Q state|)).map reader) =
        ∫⁻ state, ENNReal.ofReal |test state| ∂source := by
      rw [lintegral_map phiMeasurable readerContinuous.measurable]
      rw [lintegral_withDensity_eq_lintegral_mul source weightMeasurable
        (show Measurable (fun state => ENNReal.ofReal |phi (reader state)|) from
          phiMeasurable.comp readerContinuous.measurable)]
      apply lintegral_congr
      intro state
      change ENNReal.ofReal |Q state| * ENNReal.ofReal |phi (reader state)| =
        ENNReal.ofReal |Q state * phi (reader state)|
      rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg (Q state))]
    have lowerBound :
        ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |test state| ∂source) ≤
        ENNReal.ofReal gain * (∫⁻ fixed, ENNReal.ofReal |phi fixed| ∂boundaryVolume) := by
      have comparison := lintegral_mono' marginal
        (le_refl (fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
          ENNReal.ofReal |phi fixed|))
      rw [lintegral_smul_measure, lintegral_smul_measure] at comparison
      simpa only [smul_eq_mul, marginalTest] using comparison
    have factorNonnegative : 0 ≤ factor :=
      (zpow_pos he (definition73AssociatedEpsilonExponent d data.incidence)).le
    have gainNonnegative : 0 ≤ gain :=
      mul_nonneg (Real.rpow_nonneg he.le _)
        (Real.rpow_nonneg (abs_nonneg _) _)
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg gainNonnegative (integral_nonneg (fun _ => abs_nonneg _)))).mp
    calc
      ENNReal.ofReal |factor * ∫ state, test state ∂source| =
          ENNReal.ofReal factor * ENNReal.ofReal |∫ state, test state ∂source| := by
        rw [abs_mul, abs_of_nonneg factorNonnegative,
          ENNReal.ofReal_mul factorNonnegative]
      _ ≤ ENNReal.ofReal factor * ENNReal.ofReal (∫ state, |test state| ∂source) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs) _
      _ = ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |test state| ∂source) := by
        rw [ofReal_integral_eq_lintegral_ofReal testL1.abs
          (Filter.Eventually.of_forall (fun _ => abs_nonneg _))]
      _ ≤ ENNReal.ofReal gain * (∫⁻ fixed, ENNReal.ofReal |phi fixed| ∂boundaryVolume) :=
        lowerBound
      _ = ENNReal.ofReal (gain * ∫ fixed, |phi fixed| ∂boundaryVolume) := by
        rw [ENNReal.ofReal_mul gainNonnegative,
          ofReal_integral_eq_lintegral_ofReal phiL1.abs
            (Filter.Eventually.of_forall (fun _ => abs_nonneg _))]

end

end Boltzmann.Molecule.OrientedOriginalBoundaryDistributionLogGain
