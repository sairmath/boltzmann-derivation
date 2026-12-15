module

public import Boltzmann.Molecule.OriginalNonserialCCFixedFrameVelocitySource
public import Boltzmann.Molecule.OriginalNonserialCCRawHemispherePartition
public import Boltzmann.Molecule.NativeTerminalPositionJointInverse
public import Boltzmann.Molecule.OriginalNonserialCCFixedFrameBoundaryReadback

/-!
# The original nonserial source on the joint terminal-position parameters


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.43)--(9.45). Six ordinary Tonelli swaps put terminal
velocity before the two native reference spheres, and shared velocity
before the two scalar fluxes. The latter are integrated into one jointly
measurable weight on the actual terminal-position parameter carrier.

The complete original raw decoder, its disjoint raw hemisphere indicator,
both signed clocks, both reciprocal speeds and both scalar fluxes are
retained. Only the ALL-fixed boundary reader is replaced by its proved
literal position-chart readback, which is independent of the scalar fluxes.
The actual two radius factors remain c*c. No normalization, sphere mass,
four-branch factor, density or physical prescribed-fiber assertion is made.
Both tests may be infinite; no integrated-profile measurability or finite
mass is assumed. The native spheres include their atomic d=2 case.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCJointParameterSource

open MeasureTheory HardSphere FixedTopContactSurface OpposedCCJointPairSource
open NativeTwoPartnerFixedFrameSource NativeTerminalPositionJointInverse
open OriginalNonserialCCRawHemispherePartition OriginalNonserialCCFixedFrameBoundaryReadback
open scoped ENNReal

noncomputable section

/-- The literal native outer measure, with terminal velocity before the
two intrinsic reference spheres and shared velocity left for the inner integral. -/
def parameterMeasure {d : ℕ} (refF refG : CollisionNormal d) :
    Measure (Parameters refF refG) :=
  (volume : Measure (PhasePoint d)).prod
    (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
      ((volume : Measure (Velocity d)).prod
        (((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere).prod
          ((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere))))

/-- The SAME complete-joint test with both scalar fluxes integrated out;
the two actual relative-speed factors remain explicit. -/
def parameterWeight {d : ℕ} (epsilon : ℝ) (n0 refF refG : CollisionNormal d)
    (J : ContactJoint d × ContactJoint d → ℝ≥0∞)
    (q : Parameters refF refG × Velocity d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖q.2 - q.1.1.2‖⁻¹) * ENNReal.ofReal (‖q.1.2.2.1 - q.2‖⁻¹) *
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, ENNReal.ofReal a * ENNReal.ofReal b *
      J (fixedFrameJoints epsilon n0 refF refG
        (q.1.1, q.1.2.1, (q.2 - q.1.1.2, q.1.2.2.1 - q.2), q.1.2.2.2, (a, b)))
      ∂(volume : Measure ℝ) ∂(volume : Measure ℝ))

private theorem frame_flux_velocity_order {d : ℕ} (refF refG : CollisionNormal d)
    (K : (Parameters refF refG × Velocity d) × (ℝ × ℝ) → ℝ≥0∞)
    (hK : Measurable K) (anchor : PhasePoint d) (timeF timeG : ℝ) :
    (∫⁻ thetaF, ∫⁻ thetaG, ∫⁻ a : ℝ, ∫⁻ b : ℝ,
      ∫⁻ w : Velocity d, ∫⁻ v : Velocity d,
        K (((anchor, (timeF, timeG), w, (thetaF, thetaG)), v), (a, b))
        ∂(volume : Measure (Velocity d)) ∂(volume : Measure (Velocity d))
        ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)
        ∂((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere)
        ∂((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere)) =
      ∫⁻ w : Velocity d, ∫⁻ thetaF, ∫⁻ thetaG, ∫⁻ v : Velocity d,
        ∫⁻ a : ℝ, ∫⁻ b : ℝ,
          K (((anchor, (timeF, timeG), w, (thetaF, thetaG)), v), (a, b))
          ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)
          ∂(volume : Measure (Velocity d))
          ∂((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere)
          ∂((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere)
          ∂(volume : Measure (Velocity d)) := by
  let SF := Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1
  let SG := Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1
  let muF : Measure SF := (volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere
  let muG : Measure SG := (volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere
  let k := fun (thetaF : SF) (thetaG : SG) (a b : ℝ) (w v : Velocity d) =>
    K (((anchor, (timeF, timeG), w, (thetaF, thetaG)), v), (a, b))
  change (∫⁻ thetaF, ∫⁻ thetaG, ∫⁻ a : ℝ, ∫⁻ b : ℝ,
    ∫⁻ w : Velocity d, ∫⁻ v : Velocity d, k thetaF thetaG a b w v
      ∂volume ∂volume ∂volume ∂volume ∂muG ∂muF) = _
  calc
    _ = ∫⁻ thetaF, ∫⁻ thetaG, ∫⁻ a : ℝ, ∫⁻ w : Velocity d,
        ∫⁻ b : ℝ, ∫⁻ v : Velocity d, k thetaF thetaG a b w v
          ∂volume ∂volume ∂volume ∂volume ∂muG ∂muF := by
      apply lintegral_congr; intro thetaF
      apply lintegral_congr; intro thetaG
      apply lintegral_congr; intro a
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, k]
      fun_prop
    _ = ∫⁻ thetaF, ∫⁻ thetaG, ∫⁻ w : Velocity d, ∫⁻ a : ℝ,
        ∫⁻ b : ℝ, ∫⁻ v : Velocity d, k thetaF thetaG a b w v
          ∂volume ∂volume ∂volume ∂volume ∂muG ∂muF := by
      apply lintegral_congr; intro thetaF
      apply lintegral_congr; intro thetaG
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, k]
      fun_prop
    _ = ∫⁻ thetaF, ∫⁻ w : Velocity d, ∫⁻ thetaG, ∫⁻ a : ℝ,
        ∫⁻ b : ℝ, ∫⁻ v : Velocity d, k thetaF thetaG a b w v
          ∂volume ∂volume ∂volume ∂muG ∂volume ∂muF := by
      apply lintegral_congr; intro thetaF
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, k]
      fun_prop
    _ = ∫⁻ w : Velocity d, ∫⁻ thetaF, ∫⁻ thetaG, ∫⁻ a : ℝ,
        ∫⁻ b : ℝ, ∫⁻ v : Velocity d, k thetaF thetaG a b w v
          ∂volume ∂volume ∂volume ∂muG ∂muF ∂volume := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, k]
      fun_prop
    _ = ∫⁻ w : Velocity d, ∫⁻ thetaF, ∫⁻ thetaG, ∫⁻ a : ℝ,
        ∫⁻ v : Velocity d, ∫⁻ b : ℝ, k thetaF thetaG a b w v
          ∂volume ∂volume ∂volume ∂muG ∂muF ∂volume := by
      apply lintegral_congr; intro w
      apply lintegral_congr; intro thetaF
      apply lintegral_congr; intro thetaG
      apply lintegral_congr; intro a
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, k]
      fun_prop
    _ = _ := by
      apply lintegral_congr; intro w
      apply lintegral_congr; intro thetaF
      apply lintegral_congr; intro thetaG
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, k]
      fun_prop

private theorem lintegral_parameterMeasure {d : ℕ} (refF refG : CollisionNormal d)
    (L : Parameters refF refG → ℝ≥0∞) (hL : Measurable L) :
    (∫⁻ p, L p ∂parameterMeasure refF refG) =
      ∫⁻ anchor : PhasePoint d, ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ,
      ∫⁻ w : Velocity d, ∫⁻ thetaF, ∫⁻ thetaG,
        L (anchor, (timeF, timeG), w, (thetaF, thetaG))
        ∂((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere)
        ∂((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere)
        ∂(volume : Measure (Velocity d)) ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)
        ∂(volume : Measure (PhasePoint d)) := by
  haveI : SFinite ((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere) :=
    inferInstance
  haveI : SFinite ((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere) :=
    inferInstance
  unfold parameterMeasure
  rw [lintegral_prod _ hL.aemeasurable]
  apply lintegral_congr; intro anchor
  rw [lintegral_prod _ (by fun_prop)]
  rw [lintegral_prod _ (by fun_prop)]
  apply lintegral_congr; intro timeF
  apply lintegral_congr; intro timeG
  rw [lintegral_prod _ (by fun_prop)]
  apply lintegral_congr; intro w
  exact lintegral_prod _ (by fun_prop)

/-- Exact packing of one original disjoint raw branch paired with the
literal ALL-fixed boundary test. Both scalar fluxes are integrated into a
jointly measurable weight; no support, finite test or profile law is supplied. -/
theorem measurable_weight_and_lintegral_joint_eq_parameter_source
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔ edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) (n0 refF refG : CollisionNormal d) {epsilon : ℝ} (he : 0 < epsilon)
    (choice : Bool × Bool)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q)
    (H : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞)
    (hH : Measurable H) :
    let branch := rawHemisphereBranch data F G presentations bond n0 choice
    let J := fun joints => branch.indicator Q
      (terminalPairDecoder data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty schedule joints)
    let W := parameterWeight epsilon n0 refF refG J
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart
      data wellFormed F G presentations fixed_shape d
    Measurable W ∧
      (∫⁻ state, branch.indicator Q state *
        H (definition73RestrictFixedPhase d data.incidence state.1)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
        (∫⁻ p, ∫⁻ v : Velocity d, W (p, v) *
          H (chart.symm (p.1, (positionFamily epsilon n0 refF refG p v, p.2.2.1)))
          ∂(volume : Measure (Velocity d)) ∂parameterMeasure refF refG) := by
  classical
  let branch := rawHemisphereBranch data F G presentations bond n0 choice
  let decode := terminalPairDecoder data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty schedule (d := d)
  let J := fun joints => branch.indicator Q (decode joints)
  let W := parameterWeight epsilon n0 refF refG J
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  let coordinates : ((Parameters refF refG × Velocity d) × (ℝ × ℝ)) →
      FixedFrameParameters refF refG := fun q =>
    (q.1.1.1, q.1.1.2.1, (q.1.2 - q.1.1.1.2, q.1.1.2.2.1 - q.1.2),
      q.1.1.2.2.2, q.2)
  have hCoordinates : Measurable coordinates := by fun_prop
  have hBranch : MeasurableSet branch :=
    (raw_hemisphere_partition data F G presentations bond n0 Q
      (schedule.definition73ScheduledRegularJointMeasure presentations epsilon)).1 choice
  have hDecode : Measurable decode := measurable_terminalPairDecoder (d := d)
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    secondBond noEmpty schedule
  have hJ : Measurable J := (hQ.indicator hBranch).comp hDecode
  let core := fun q : (Parameters refF refG × Velocity d) × (ℝ × ℝ) =>
    ENNReal.ofReal q.2.1 * ENNReal.ofReal q.2.2 *
      J (fixedFrameJoints epsilon n0 refF refG (coordinates q))
  have hCore : Measurable core := by
    have tested := (measurable_fixedFrame_test_and_weighted_test epsilon n0 refF refG hJ).1
    have composed := tested.comp hCoordinates
    have scalars : Measurable
        (fun q : (Parameters refF refG × Velocity d) × (ℝ × ℝ) =>
          ENNReal.ofReal q.2.1 * ENNReal.ofReal q.2.2) := by fun_prop
    exact scalars.mul composed
  have measurableInner : Measurable (fun q : Parameters refF refG × Velocity d =>
      ∫⁻ a : ℝ, ∫⁻ b : ℝ, core (q, (a, b))) := by
    have regroup : Measurable
        (fun r : ((Parameters refF refG × Velocity d) × ℝ) × ℝ =>
          (r.1.1, (r.1.2, r.2))) := by fun_prop
    have expanded := hCore.comp regroup
    have integratedB := expanded.lintegral_prod_right' (ν := (volume : Measure ℝ))
    have integratedA := integratedB.lintegral_prod_right' (ν := (volume : Measure ℝ))
    exact integratedA
  have measurableW : Measurable W := by
    have weights : Measurable (fun q : Parameters refF refG × Velocity d =>
        ENNReal.ofReal (‖q.2 - q.1.1.2‖⁻¹) *
          ENNReal.ofReal (‖q.1.2.2.1 - q.2‖⁻¹)) := by fun_prop
    have weightedInner := weights.mul measurableInner
    exact weightedInner
  refine ⟨measurableW, ?_⟩
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  have hReader : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  let T := fun state => branch.indicator Q state * H (reader state)
  have hT : Measurable T := (hQ.indicator hBranch).mul (hH.comp hReader)
  let K := fun q : (Parameters refF refG × Velocity d) × (ℝ × ℝ) =>
    c * c * ENNReal.ofReal (‖q.1.2 - q.1.1.1.2‖⁻¹) *
      ENNReal.ofReal (‖q.1.1.2.2.1 - q.1.2‖⁻¹) *
      ENNReal.ofReal q.2.1 * ENNReal.ofReal q.2.2 *
      T (decode (fixedFrameJoints epsilon n0 refF refG (coordinates q)))
  have hTD := hT.comp hDecode
  have weighted :=
    (measurable_fixedFrame_test_and_weighted_test epsilon n0 refF refG hTD).2
  have composed := weighted.comp hCoordinates
  have hK : Measurable K := composed
  let boundary := fun q : Parameters refF refG × Velocity d =>
    H (chart.symm (q.1.1,
      (positionFamily epsilon n0 refF refG q.1 q.2, q.1.2.2.1)))
  have fluxIntegral (q : Parameters refF refG × Velocity d) :
      (∫⁻ a : ℝ, ∫⁻ b : ℝ, K (q, (a, b))) = c * c * W q * boundary q := by
    let coefficient := c * c * ENNReal.ofReal (‖q.2 - q.1.1.2‖⁻¹) *
      ENNReal.ofReal (‖q.1.2.2.1 - q.2‖⁻¹)
    have coefficientFinite : coefficient ≠ ∞ := by
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    have same (a b : ℝ) : K (q, (a, b)) = coefficient * (core (q, (a, b)) * boundary q) := by
      have readback : reader (decode (fixedFrameJoints epsilon n0 refF refG
          (coordinates (q, (a, b))))) =
          chart.symm (q.1.1,
            (positionFamily epsilon n0 refF refG q.1 q.2, q.1.2.2.1)) :=
        restrictFixedPhase_decoded_eq_terminalPosition_chart
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule epsilon n0 refF refG
        q.1.1 q.1.2.1.1 q.1.2.1.2 q.2 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 a b
      dsimp only [K, T]
      rw [readback]
      dsimp only [core, J, boundary, coefficient]
      ac_rfl
    have coreAt : Measurable (fun ab : ℝ × ℝ => core (q, ab)) :=
      hCore.comp (measurable_const.prodMk measurable_id)
    have each (a : ℝ) : (∫⁻ b : ℝ, core (q, (a, b)) * boundary q) =
        (∫⁻ b : ℝ, core (q, (a, b))) * boundary q :=
      lintegral_mul_const _ (coreAt.comp (measurable_const.prodMk measurable_id))
    simp_rw [same, lintegral_const_mul' coefficient _ coefficientFinite, each]
    rw [lintegral_mul_const _ coreAt.lintegral_prod_right]
    dsimp only [W, parameterWeight, coefficient, core, coordinates]
    ac_rfl
  have regroupK : Measurable
      (fun r : ((Parameters refF refG × Velocity d) × ℝ) × ℝ =>
        (r.1.1, (r.1.2, r.2))) := by fun_prop
  have expandedK := hK.comp regroupK
  have integratedKB := expandedK.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have integratedKA := integratedKB.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have integratedKV := integratedKA.lintegral_prod_right' (ν := (volume : Measure (Velocity d)))
  have source :=
    OriginalNonserialCCFixedFrameVelocitySource.lintegral_joint_eq_clock_frame_terminal_shared
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond noEmpty schedule hCF hCG hd n0 refF refG he hT
  calc
    _ = ∫⁻ anchor : PhasePoint d, ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ,
        ∫⁻ w : Velocity d, ∫⁻ thetaF, ∫⁻ thetaG, ∫⁻ v : Velocity d,
        ∫⁻ a : ℝ, ∫⁻ b : ℝ,
          K (((anchor, (timeF, timeG), w, (thetaF, thetaG)), v), (a, b))
          ∂(volume : Measure ℝ) ∂(volume : Measure ℝ) ∂(volume : Measure (Velocity d))
          ∂((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere)
          ∂((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere)
          ∂(volume : Measure (Velocity d)) ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)
          ∂(volume : Measure (PhasePoint d)) := by
      refine source.trans ?_
      apply lintegral_congr; intro anchor
      apply lintegral_congr; intro timeF
      apply lintegral_congr; intro timeG
      exact frame_flux_velocity_order refF refG K hK anchor timeF timeG
    _ = ∫⁻ p, ∫⁻ v : Velocity d, ∫⁻ a : ℝ, ∫⁻ b : ℝ, K ((p, v), (a, b))
        ∂(volume : Measure ℝ) ∂(volume : Measure ℝ) ∂(volume : Measure (Velocity d))
        ∂parameterMeasure refF refG :=
      (lintegral_parameterMeasure refF refG _ integratedKV).symm
    _ = ∫⁻ p, ∫⁻ v : Velocity d, c * c * W (p, v) * boundary (p, v)
        ∂(volume : Measure (Velocity d)) ∂parameterMeasure refF refG := by
      apply lintegral_congr; intro p
      apply lintegral_congr; intro v
      exact fluxIntegral (p, v)
    _ = _ := by
      simp_rw [mul_assoc, lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
      rfl

end

end Boltzmann.Molecule.OriginalNonserialCCJointParameterSource
