module

public import Boltzmann.Molecule.OriginalNonserialCCTwoEquatorSource
public import Boltzmann.Molecule.NativeTwoPartnerFixedFrameSource

/-!
# The original nonserial C/C whole source on two fixed native spheres


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.43)--(9.45). The existing original whole scheduled
source is transported from its two moving native equators to arbitrary
fixed intrinsic reference spheres. The SAME complete raw test is read
through the existing original terminal decoder and the literal two
dependent output joints. The second anchor is first.bottomSecond.

The original nested order is unchanged: anchor, first clock, first
relative velocity, first sphere, first scalar flux, second clock,
second relative velocity, second sphere, second scalar flux. Both
radius coefficients remain in their original positions. Neither a
Tonelli rearrangement nor a scalar extraction is used, and all inverse
norms, scalar weights, signed clocks, edges and fixed flags are retained.

The only new step is coefficient-one transport by the actual native
perpendicular-sphere measurable equivalences. No profile measurability,
finiteness, contact, alignment or source-law premise is supplied. This
does not assert a hemisphere partition, a gain, or an every-fixed
physical conditional law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCFixedFrameSource

open MeasureTheory FixedTopContactSurface SlotZeroOutputJoint
open OpposedCCJointPairSource HardSphere ActualOutputNormal
open NativePerpendicularSphereProfile NativePositionResidualReadback
open NativeTwoPartnerFixedFrameSource
open scoped ENNReal

noncomputable section

private theorem lintegral_native_equator_eq_fixed_reference
    {d : ℕ} (omega0 reference : CollisionNormal d) (u : Velocity d)
    (H : CollisionNormal d → ℝ≥0∞) :
    (∫⁻ theta : Metric.sphere
        (0 : (Submodule.span ℝ {(outputNormal omega0 0 u : Velocity d)})ᗮ) 1,
      H ⟨((theta : (Submodule.span ℝ
        {(outputNormal omega0 0 u : Velocity d)})ᗮ) : Velocity d), by
        simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
          using theta.property⟩
      ∂((volume : Measure
        (Submodule.span ℝ {(outputNormal omega0 0 u : Velocity d)})ᗮ).toSphere)) =
      ∫⁻ theta : Metric.sphere (0 : (Submodule.span ℝ {(reference : Velocity d)})ᗮ) 1,
        H (frameNormal omega0 reference u theta)
        ∂((volume : Measure (Submodule.span ℝ {(reference : Velocity d)})ᗮ).toSphere) := by
  exact MeasurePreserving.lintegral_map_equiv
    (fun theta : Metric.sphere
        (0 : (Submodule.span ℝ {(outputNormal omega0 0 u : Velocity d)})ᗮ) 1 =>
      H ⟨((theta : (Submodule.span ℝ
        {(outputNormal omega0 0 u : Velocity d)})ᗮ) : Velocity d), by
        simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
          using theta.property⟩)
    (perpendicularSphereReflection reference (outputNormal omega0 0 u))
    (measurePreserving_perpendicularSphereReflection reference (outputNormal omega0 0 u))

/-- The actual original scheduled source on two fixed native reference
spheres, preserving the complete decoded test and the original nested order. -/
theorem lintegral_joint_eq_two_fixed_partner_frames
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
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) (omega0 refF refG : CollisionNormal d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hT : Measurable T) :
    (∫⁻ state, T state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ anchor : PhasePoint d,
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          (∫⁻ timeF : ℝ,
            ∫⁻ uF : Velocity d, ENNReal.ofReal (‖uF‖⁻¹) *
              (∫⁻ thetaF : Metric.sphere
                  (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1,
                ∫⁻ aF : ℝ, ENNReal.ofReal aF *
                  (ENNReal.ofReal (epsilon ^ (d - 1)) *
                    (∫⁻ timeG : ℝ,
                      ∫⁻ uG : Velocity d, ENNReal.ofReal (‖uG‖⁻¹) *
                        (∫⁻ thetaG : Metric.sphere
                            (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1,
                          ∫⁻ aG : ℝ, ENNReal.ofReal aG *
                            T (terminalPairDecoder data wellFormed F G different exhaustive
                              presentations bond bondForm uniqueBond secondBond noEmpty schedule
                              (fixedFrameJoints epsilon omega0 refF refG
                                (anchor, (timeF, timeG), (uF, uG),
                                  (thetaF, thetaG), (aF, aG))))
                            ∂(volume : Measure ℝ)
                          ∂((volume : Measure
                            (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere))
                        ∂(volume : Measure (Velocity d))
                      ∂(volume : Measure ℝ)))
                  ∂(volume : Measure ℝ)
                ∂((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere))
              ∂(volume : Measure (Velocity d))
            ∂(volume : Measure ℝ))
        ∂(volume : Measure (PhasePoint d)) := by
  rw [OriginalNonserialCCTwoEquatorSource.lintegral_joint_eq_two_partner_equators
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond noEmpty schedule hCF hCG hd omega0 he hT]
  apply lintegral_congr
  intro anchor
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
  apply lintegral_congr
  intro timeF
  apply lintegral_congr
  intro uF
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (‖uF‖⁻¹) * value)
  let outerTest : CollisionNormal d → ℝ≥0∞ := fun omegaF =>
    ∫⁻ aF : ℝ, ENNReal.ofReal aF *
      (let jointF := outputJoint epsilon anchor timeF omegaF
         (anchor.2 + aF • (omegaF : Velocity d) + uF)
         (anchor.2 + aF • (omegaF : Velocity d))
       ENNReal.ofReal (epsilon ^ (d - 1)) *
         (∫⁻ timeG : ℝ, ∫⁻ uG : Velocity d, ENNReal.ofReal (‖uG‖⁻¹) *
           (∫⁻ thetaG : Metric.sphere
               (0 : (Submodule.span ℝ {(outputNormal omega0 0 uG : Velocity d)})ᗮ) 1,
             let omegaG : CollisionNormal d :=
               ⟨((thetaG : (Submodule.span ℝ
                 {(outputNormal omega0 0 uG : Velocity d)})ᗮ) : Velocity d), by
                 simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
                   using thetaG.property⟩
             ∫⁻ aG : ℝ, ENNReal.ofReal aG *
               T (terminalPairDecoder data wellFormed F G different exhaustive presentations
                 bond bondForm uniqueBond secondBond noEmpty schedule
                 (jointF, outputJoint epsilon jointF.2.1.2 timeG omegaG
                   (jointF.2.1.2.2 + aG • (omegaG : Velocity d) + uG)
                   (jointF.2.1.2.2 + aG • (omegaG : Velocity d))))
                 ∂(volume : Measure ℝ)
             ∂((volume : Measure
               (Submodule.span ℝ {(outputNormal omega0 0 uG : Velocity d)})ᗮ).toSphere))
           ∂(volume : Measure (Velocity d)) ∂(volume : Measure ℝ)))
      ∂(volume : Measure ℝ)
  have outerTransport :=
    lintegral_native_equator_eq_fixed_reference omega0 refF uF outerTest
  refine outerTransport.trans ?_
  apply lintegral_congr
  intro thetaF
  apply lintegral_congr
  intro aF
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal aF * value)
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
  apply lintegral_congr
  intro timeG
  apply lintegral_congr
  intro uG
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (‖uG‖⁻¹) * value)
  let omegaF := frameNormal omega0 refF uF thetaF
  let jointF := outputJoint epsilon anchor timeF omegaF
    (anchor.2 + aF • (omegaF : Velocity d) + uF)
    (anchor.2 + aF • (omegaF : Velocity d))
  exact lintegral_native_equator_eq_fixed_reference omega0 refG uG
    (fun omegaG => ∫⁻ aG : ℝ, ENNReal.ofReal aG *
      T (terminalPairDecoder data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty schedule
        (jointF, outputJoint epsilon jointF.2.1.2 timeG omegaG
          (jointF.2.1.2.2 + aG • (omegaG : Velocity d) + uG)
          (jointF.2.1.2.2 + aG • (omegaG : Velocity d))))
      ∂(volume : Measure ℝ))

end

end Boltzmann.Molecule.OriginalNonserialCCFixedFrameSource
