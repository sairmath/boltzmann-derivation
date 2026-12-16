module

public import Boltzmann.Molecule.NativeTerminalPositionJointExactDensity
public import Boltzmann.Molecule.OriginalNonserialCCJointParameterSource
public import Boltzmann.Molecule.NativeJointBoundaryReordering
public import Boltzmann.Molecule.OriginalNonserialCCJointWeightRestriction
public import Boltzmann.Molecule.Definition93IncomingOMixedFixedPairVolume
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The explicit original nonserial single-branch native boundary density


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.42)--(9.45), with the original lower gaps in (9.23).
The dimension-only inverse/Jacobian tolerance is chosen first. The
epsilon threshold is then obtained at that SAME tolerance, before all
original geometry, tests, reference choices and integration variables.

The actual original raw strict-positive/nonpositive branch remains inside
the complete scalar-flux-integrated source weight. Its exact pointwise
support permits restriction to the proved separated domain. The SAME
joint inverse supplies its true-image indicator and the literal inverse
clock-gap and residual-determinant factors. Native Tonelli and the exact
F.top0/G.bottom1 chart then give the ALL-fixed marginal density.

Both original surface-radius factors remain outside the ordered density.
There is no four-branch sum or associated-epsilon normalization here.
Neither the test nor the marginal is assumed finite or globally L1.
The RN statement is native-volume AE, not an every-prescribed physical
fiber identity. Native dimension-two sphere masses are not normalized.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCJointBoundaryDensity

open MeasureTheory HardSphere NativeEquatorHemispherePartition FixedTopContactSurface
open HardSphere.NativePositionResidualDerivative
open NativeTerminalPositionJointInverse NativeTerminalPositionJointExactDensity
open OpposedCCJointPairSource OriginalNonserialCCRawHemispherePartition
open OriginalNonserialCCJointParameterSource NativeJointBoundaryReordering
open OriginalNonserialCCJointWeightRestriction
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 800000 in
/-- The actual original single raw branch has the explicit native
ALL-fixed density obtained from its true joint image and inverse
Jacobian, and the same density is its native RN derivative AE. -/
theorem exists_positive_scale_original_joint_boundary_density (d : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
      ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
        ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
        ∀ (data : MoleculeData) (wellFormed : data.WellFormed)
          (F G : data.incidence.Atom) (different : F ≠ G)
          (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
          (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
          (bond : data.incidence.Edge)
          (bondForm : data.incidence.edgeForm bond = .bond)
          (uniqueBond : ∀ edge : data.incidence.Edge,
            data.incidence.edgeForm edge = .bond → edge = bond)
          (_firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
          (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
          (fixed_shape : ∀ edge : data.incidence.Edge,
            edge ∈ data.incidence.fixedEndEdges ↔
              edge = (presentations F).topEdgeAtSlot 0 ∨
              edge = (presentations G).bottomEdgeAtSlot 1)
          (noEmpty : ∀ edge : data.incidence.Edge,
            data.incidence.edgeForm edge ≠ .emptyEnd)
          (schedule : data.incidence.Definition73AtomLinearization)
          (_hCF : data.incidence.atomKind F = .C)
          (_hCG : data.incidence.atomKind G = .C) (_hd : 2 ≤ d)
          (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
          (_hQ : Measurable Q)
          (_support : ∀ originalState, Q originalState ≠ 0 →
            epsilon ^ RawIncidence.upsilon d ≤ |originalState.2 F - originalState.2 G| ∧
            (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
              edge ≠ edge' →
              (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
              (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
              epsilon ^ RawIncidence.upsilon d ≤
                ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
          (n0 : CollisionNormal d) (choice : Bool × Bool),
          let refF := if choice.1 then collisionNormalNeg n0 else n0
          let refG := if choice.2 then collisionNormalNeg n0 else n0
          let branch := rawHemisphereBranch data F G presentations bond n0 choice
          let J := fun joints : ContactJoint d × ContactJoint d => branch.indicator Q
            (terminalPairDecoder data wellFormed F G different exhaustive presentations
              bond bondForm uniqueBond secondBond noEmpty schedule joints)
          let W := parameterWeight epsilon n0 refF refG J
          let f := fun p : Parameters refF refG =>
            nativeResidualMap n0 refF refG epsilon p.2.1.1 p.2.1.2 p.1 (0, p.2.2.1)
              ((p.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
              ((p.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
          let psi := fun q : Parameters refF refG × Velocity d =>
            (q.1, positionFamily epsilon n0 refF refG q.1 q.2)
          let A := separatedDomain epsilon (epsilon ^ RawIncidence.upsilon d)
            delta refF refG
          let B := psi '' A
          let chart := IncomingOMixedFixedPairVolume.fixedPairChart
            data wellFormed F G presentations fixed_shape d
          let c := ENNReal.ofReal (epsilon ^ (d - 1))
          let marginal := Measure.map
            (fun state => definition73RestrictFixedPhase d data.incidence state.1)
            ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity
              (branch.indicator Q))
          let boundaryVolume :=
            (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
          Measurable psi ∧ MeasurableSet A ∧ MeasurableSet B ∧
            ∃ inverse : Parameters refF refG × Position d → Velocity d,
              Measurable inverse ∧
              (∀ (p : Parameters refF refG) (v : Velocity d), (p, v) ∈ A →
                inverse (p, positionFamily epsilon n0 refF refG p v) = v) ∧
              (∀ (p : Parameters refF refG) (x : Position d), (p, x) ∈ B →
                (p, inverse (p, x)) ∈ A ∧
                  positionFamily epsilon n0 refF refG p (inverse (p, x)) = x) ∧
              let D := B.indicator (fun q =>
                (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹ *
                  (ENNReal.ofReal |(fderiv ℝ (f q.1) (inverse q)).det|)⁻¹ *
                    W (q.1, inverse q))
              let ordered := fun pair => c * c * orderedBoundaryDensity refF refG D pair
              let native := fun fixed => ordered (chart fixed)
              Measurable D ∧ Measurable native ∧
                marginal = boundaryVolume.withDensity native ∧
                marginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume] native := by
  classical
  obtain ⟨delta, deltaPositive, deltaSmall, jointDensity⟩ :=
    exists_positive_threshold_joint_weighted_terminalPositionMap_density d
  obtain ⟨epsilon0, epsilonPositive, epsilonSmall, restriction⟩ :=
    exists_positive_scale_parameterWeight_eq_indicator d delta deltaPositive
  refine ⟨delta, deltaPositive, deltaSmall, epsilon0, epsilonPositive, epsilonSmall, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule
    hCF hCG hd Q hQ support n0 choice
  let refF := if choice.1 then collisionNormalNeg n0 else n0
  let refG := if choice.2 then collisionNormalNeg n0 else n0
  let branch := rawHemisphereBranch data F G presentations bond n0 choice
  let J := fun joints : ContactJoint d × ContactJoint d => branch.indicator Q
    (terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule joints)
  let W := parameterWeight epsilon n0 refF refG J
  let f := fun p : Parameters refF refG =>
    nativeResidualMap n0 refF refG epsilon p.2.1.1 p.2.1.2 p.1 (0, p.2.2.1)
      ((p.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
      ((p.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
  let psi := fun q : Parameters refF refG × Velocity d =>
    (q.1, positionFamily epsilon n0 refF refG q.1 q.2)
  let A := separatedDomain epsilon (epsilon ^ RawIncidence.upsilon d) delta refF refG
  let B := psi '' A
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  have hReader : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  have hBranch : MeasurableSet branch :=
    (raw_hemisphere_partition data F G presentations bond n0 Q source).1 choice
  have hRaw : Measurable (branch.indicator Q) := hQ.indicator hBranch
  have packedZero := measurable_weight_and_lintegral_joint_eq_parameter_source
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd n0 refF refG he
    choice Q hQ (fun _ => 0) measurable_const
  have hW : Measurable W := packedZero.1
  have gammaPositive : 0 < epsilon ^ RawIncidence.upsilon d := Real.rpow_pos_of_pos he _
  obtain ⟨hPsi, hA, hB, inverse, hInverse, inverseLeft, inverseRight, densityLaw⟩ :=
    jointDensity epsilon (epsilon ^ RawIncidence.upsilon d) gammaPositive n0 refF refG
  refine ⟨hPsi, hA, hB, inverse, hInverse, inverseLeft, inverseRight, ?_⟩
  let D := B.indicator (fun q : Parameters refF refG × Position d =>
    (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹ *
      (ENNReal.ofReal |(fderiv ℝ (f q.1) (inverse q)).det|)⁻¹ * W (q.1, inverse q))
  let ordered := fun pair : PhasePoint d × PhasePoint d =>
    c * c * orderedBoundaryDensity refF refG D pair
  let native := fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ordered (chart fixed)
  obtain ⟨hD, restrictedPushforward⟩ := densityLaw W hW
  have restricted := (restriction epsilon he small data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape
    noEmpty schedule Q support n0 choice).2
      ((parameterMeasure refF refG).prod (volume : Measure (Velocity d)))
  have weightedPushforward : Measure.map psi
      (((parameterMeasure refF refG).prod (volume : Measure (Velocity d))).withDensity W) =
      ((parameterMeasure refF refG).prod (volume : Measure (Position d))).withDensity D := by
    rw [restricted]
    exact restrictedPushforward (parameterMeasure refF refG)
  have reordered := measurable_orderedBoundaryDensity_and_pairing refF refG hD
  have hOrdered : Measurable ordered := measurable_const.mul reordered.1
  have hNative : Measurable native := hOrdered.comp chart.measurable
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have preserving : MeasurePreserving chart
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
    IncomingOMixedFixedPairVolume.measurePreserving_fixedPairChart
      data wellFormed F G presentations fixed_shape d
  have cFinite : c * c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have boundaryPairing (H : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞)
      (hH : Measurable H) :
      (∫⁻ state, branch.indicator Q state * H (reader state) ∂source) =
        ∫⁻ fixed, native fixed * H fixed
          ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
    let test := fun q : Parameters refF refG × Position d =>
      H (chart.symm (q.1.1, (q.2, q.1.2.2.1)))
    have hTest : Measurable test :=
      hH.comp (chart.symm.measurable.comp (by fun_prop))
    have jointPairing :
        (∫⁻ q, W q * test (psi q)
          ∂(parameterMeasure refF refG).prod (volume : Measure (Velocity d))) =
        ∫⁻ q, D q * test q
          ∂(parameterMeasure refF refG).prod (volume : Measure (Position d)) := by
      calc
        _ = ∫⁻ q, test q ∂Measure.map psi
            (((parameterMeasure refF refG).prod (volume : Measure (Velocity d))).withDensity W) :=
          ((lintegral_map hTest hPsi).trans
            (lintegral_withDensity_eq_lintegral_mul _ hW (hTest.comp hPsi))).symm
        _ = ∫⁻ q, test q
            ∂((parameterMeasure refF refG).prod (volume : Measure (Position d))).withDensity D :=
          congrArg (fun μ : Measure (Parameters refF refG × Position d) =>
            ∫⁻ q, test q ∂μ) weightedPushforward
        _ = _ := lintegral_withDensity_eq_lintegral_mul _ hD hTest
    have sourceTest := measurable_weight_and_lintegral_joint_eq_parameter_source
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd n0 refF refG he
      choice Q hQ H hH
    have sourcePairing := sourceTest.2
    change (∫⁻ state, branch.indicator Q state * H (reader state) ∂source) =
      c * c * (∫⁻ p, ∫⁻ v : Velocity d, W (p, v) * test (psi (p, v))
        ∂(volume : Measure (Velocity d)) ∂parameterMeasure refF refG) at sourcePairing
    calc
      _ = c * c * (∫⁻ p, ∫⁻ v : Velocity d, W (p, v) * test (psi (p, v))
          ∂(volume : Measure (Velocity d)) ∂parameterMeasure refF refG) := sourcePairing
      _ = c * c * (∫⁻ q, W q * test (psi q)
          ∂(parameterMeasure refF refG).prod (volume : Measure (Velocity d))) :=
        congrArg (fun z : ℝ≥0∞ => c * c * z)
          (lintegral_prod _ (hW.mul (hTest.comp hPsi)).aemeasurable).symm
      _ = c * c * (∫⁻ q, D q * test q
          ∂(parameterMeasure refF refG).prod (volume : Measure (Position d))) :=
        congrArg (fun z : ℝ≥0∞ => c * c * z) jointPairing
      _ = c * c * (∫⁻ pair : PhasePoint d × PhasePoint d,
          orderedBoundaryDensity refF refG D pair * H (chart.symm pair)
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))) :=
        congrArg (fun z : ℝ≥0∞ => c * c * z)
          (reordered.2 (fun pair => H (chart.symm pair)) (hH.comp chart.symm.measurable))
      _ = ∫⁻ pair : PhasePoint d × PhasePoint d, ordered pair * H (chart.symm pair)
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
        rw [← lintegral_const_mul' _ _ cFinite]
        apply lintegral_congr
        intro pair
        exact (mul_assoc (c * c) (orderedBoundaryDensity refF refG D pair)
          (H (chart.symm pair))).symm
      _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          ordered (chart fixed) * H (chart.symm (chart fixed)) :=
        MeasurePreserving.lintegral_map_equiv
          (fun pair => ordered pair * H (chart.symm pair)) chart preserving
      _ = _ := by simp only [native, chart.symm_apply_apply]
  have marginalLaw : Measure.map reader (source.withDensity (branch.indicator Q)) =
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)).withDensity native := by
    apply Measure.ext_of_lintegral
    intro H hH
    calc
      _ = ∫⁻ state, branch.indicator Q state * H (reader state) ∂source :=
        (lintegral_map hH hReader).trans
          (lintegral_withDensity_eq_lintegral_mul _ hRaw (hH.comp hReader))
      _ = ∫⁻ fixed, native fixed * H fixed := boundaryPairing H hH
      _ = _ := (lintegral_withDensity_eq_lintegral_mul _ hNative hH).symm
  change Measurable D ∧ Measurable native ∧
    Measure.map reader (source.withDensity (branch.indicator Q)) = volume.withDensity native ∧
    (Measure.map reader (source.withDensity (branch.indicator Q))).rnDeriv volume =ᵐ[volume] native
  refine ⟨hD, hNative, marginalLaw, ?_⟩
  rw [marginalLaw]
  exact Measure.rnDeriv_withDensity volume hNative

end

end Boltzmann.Molecule.OriginalNonserialCCJointBoundaryDensity
