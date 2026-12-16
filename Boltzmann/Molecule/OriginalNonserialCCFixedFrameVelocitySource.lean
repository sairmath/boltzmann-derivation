module

public import Boltzmann.Molecule.OriginalNonserialCCFixedFrameSource
public import Boltzmann.Molecule.NativeTwoPartnerFixedFrameVelocityIntegral

/-!
# The original nonserial source with terminal velocity before shared velocity


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.43)--(9.45). Ordinary nonnegative Tonelli puts the
two signed clocks, two fixed native sphere vectors and two scalar
fluxes before the two velocity variables. The proved native velocity
shear then puts terminal velocity before shared velocity. The SAME
complete raw test, original terminal decoder and dependent second
bottom-second anchor are retained, together with both radius factors,
both inverse norms and both scalar weights.

Every integrated-profile measurability fact is derived from the joint
fixed-frame test. The spheres carry their actual native toSphere
measures, which are finite also in dimension two. Only finite ofReal
coefficients are extracted; the test and all integrals may be infinite.
There is no hemisphere partition, support estimate, supplied source
law or physical fixed-boundary conditional assertion in this identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCFixedFrameVelocitySource

open MeasureTheory HardSphere FixedTopContactSurface OpposedCCJointPairSource
open NativeTwoPartnerFixedFrameSource NativeTwoPartnerFixedFrameVelocityIntegral
open scoped ENNReal

noncomputable section

private theorem clock_frame_order {d : ℕ} (refF refG : CollisionNormal d)
    (H : FixedFrameParameters refF refG → ℝ≥0∞) (hH : Measurable H)
    (anchor : PhasePoint d) (timeF : ℝ) :
    (∫⁻ uF : Velocity d,
      ∫⁻ thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1,
      ∫⁻ a : ℝ, ∫⁻ timeG : ℝ, ∫⁻ uG : Velocity d,
      ∫⁻ thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1,
      ∫⁻ b : ℝ, H (anchor, (timeF, timeG), (uF, uG), (thetaF, thetaG), (a, b))
        ∂(volume : Measure ℝ)
        ∂((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere)
        ∂(volume : Measure (Velocity d)) ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)
        ∂((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere)
        ∂(volume : Measure (Velocity d))) =
      ∫⁻ timeG : ℝ,
      ∫⁻ thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1,
      ∫⁻ thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1,
      ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ uF : Velocity d, ∫⁻ uG : Velocity d,
        H (anchor, (timeF, timeG), (uF, uG), (thetaF, thetaG), (a, b))
          ∂(volume : Measure (Velocity d)) ∂(volume : Measure (Velocity d))
          ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)
          ∂((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere)
          ∂((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere)
          ∂(volume : Measure ℝ) := by
  let SF := Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1
  let SG := Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1
  let muF : Measure SF :=
    (volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere
  let muG : Measure SG :=
    (volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere
  let f := fun (uF : Velocity d) (thetaF : SF) (a timeG : ℝ)
      (uG : Velocity d) (thetaG : SG) (b : ℝ) =>
    H (anchor, (timeF, timeG), (uF, uG), (thetaF, thetaG), (a, b))
  change (∫⁻ uF : Velocity d, ∫⁻ thetaF : SF, ∫⁻ a : ℝ, ∫⁻ timeG : ℝ,
    ∫⁻ uG : Velocity d, ∫⁻ thetaG : SG, ∫⁻ b : ℝ, f uF thetaF a timeG uG thetaG b
      ∂(volume : Measure ℝ) ∂muG ∂(volume : Measure (Velocity d))
      ∂(volume : Measure ℝ) ∂(volume : Measure ℝ) ∂muF
      ∂(volume : Measure (Velocity d))) =
    ∫⁻ timeG : ℝ, ∫⁻ thetaF : SF, ∫⁻ thetaG : SG, ∫⁻ a : ℝ, ∫⁻ b : ℝ,
      ∫⁻ uF : Velocity d, ∫⁻ uG : Velocity d, f uF thetaF a timeG uG thetaG b
        ∂(volume : Measure (Velocity d)) ∂(volume : Measure (Velocity d))
        ∂(volume : Measure ℝ) ∂(volume : Measure ℝ) ∂muG ∂muF
        ∂(volume : Measure ℝ)
  calc
    _ = ∫⁻ uF : Velocity d, ∫⁻ thetaF : SF, ∫⁻ timeG : ℝ, ∫⁻ a : ℝ,
        ∫⁻ uG : Velocity d, ∫⁻ thetaG : SG, ∫⁻ b : ℝ, f uF thetaF a timeG uG thetaG b
          ∂(volume : Measure ℝ) ∂muG ∂(volume : Measure (Velocity d))
          ∂(volume : Measure ℝ) ∂(volume : Measure ℝ) ∂muF
          ∂(volume : Measure (Velocity d)) := by
      apply lintegral_congr
      intro uF
      apply lintegral_congr
      intro thetaF
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, f]
      fun_prop
    _ = ∫⁻ uF : Velocity d, ∫⁻ timeG : ℝ, ∫⁻ thetaF : SF, ∫⁻ a : ℝ,
        ∫⁻ uG : Velocity d, ∫⁻ thetaG : SG, ∫⁻ b : ℝ, f uF thetaF a timeG uG thetaG b
          ∂(volume : Measure ℝ) ∂muG ∂(volume : Measure (Velocity d))
          ∂(volume : Measure ℝ) ∂muF ∂(volume : Measure ℝ)
          ∂(volume : Measure (Velocity d)) := by
      apply lintegral_congr
      intro uF
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, f]
      fun_prop
    _ = ∫⁻ timeG : ℝ, ∫⁻ uF : Velocity d, ∫⁻ thetaF : SF, ∫⁻ a : ℝ,
        ∫⁻ uG : Velocity d, ∫⁻ thetaG : SG, ∫⁻ b : ℝ, f uF thetaF a timeG uG thetaG b
          ∂(volume : Measure ℝ) ∂muG ∂(volume : Measure (Velocity d))
          ∂(volume : Measure ℝ) ∂muF ∂(volume : Measure (Velocity d))
          ∂(volume : Measure ℝ) := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, f]
      fun_prop
    _ = ∫⁻ timeG : ℝ, ∫⁻ thetaF : SF, ∫⁻ uF : Velocity d, ∫⁻ a : ℝ,
        ∫⁻ uG : Velocity d, ∫⁻ thetaG : SG, ∫⁻ b : ℝ, f uF thetaF a timeG uG thetaG b
          ∂(volume : Measure ℝ) ∂muG ∂(volume : Measure (Velocity d))
          ∂(volume : Measure ℝ) ∂(volume : Measure (Velocity d)) ∂muF
          ∂(volume : Measure ℝ) := by
      apply lintegral_congr
      intro timeG
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, f]
      fun_prop
    _ = ∫⁻ timeG : ℝ, ∫⁻ thetaF : SF, ∫⁻ uF : Velocity d, ∫⁻ a : ℝ,
        ∫⁻ thetaG : SG, ∫⁻ uG : Velocity d, ∫⁻ b : ℝ, f uF thetaF a timeG uG thetaG b
          ∂(volume : Measure ℝ) ∂(volume : Measure (Velocity d)) ∂muG
          ∂(volume : Measure ℝ) ∂(volume : Measure (Velocity d)) ∂muF
          ∂(volume : Measure ℝ) := by
      apply lintegral_congr
      intro timeG
      apply lintegral_congr
      intro thetaF
      apply lintegral_congr
      intro uF
      apply lintegral_congr
      intro a
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, f]
      fun_prop
    _ = ∫⁻ timeG : ℝ, ∫⁻ thetaF : SF, ∫⁻ uF : Velocity d, ∫⁻ thetaG : SG,
        ∫⁻ a : ℝ, ∫⁻ uG : Velocity d, ∫⁻ b : ℝ, f uF thetaF a timeG uG thetaG b
          ∂(volume : Measure ℝ) ∂(volume : Measure (Velocity d)) ∂(volume : Measure ℝ)
          ∂muG ∂(volume : Measure (Velocity d)) ∂muF ∂(volume : Measure ℝ) := by
      apply lintegral_congr
      intro timeG
      apply lintegral_congr
      intro thetaF
      apply lintegral_congr
      intro uF
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, f]
      fun_prop
    _ = ∫⁻ timeG : ℝ, ∫⁻ thetaF : SF, ∫⁻ thetaG : SG, ∫⁻ uF : Velocity d,
        ∫⁻ a : ℝ, ∫⁻ uG : Velocity d, ∫⁻ b : ℝ, f uF thetaF a timeG uG thetaG b
          ∂(volume : Measure ℝ) ∂(volume : Measure (Velocity d)) ∂(volume : Measure ℝ)
          ∂(volume : Measure (Velocity d)) ∂muG ∂muF ∂(volume : Measure ℝ) := by
      apply lintegral_congr
      intro timeG
      apply lintegral_congr
      intro thetaF
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, f]
      fun_prop
    _ = ∫⁻ timeG : ℝ, ∫⁻ thetaF : SF, ∫⁻ thetaG : SG, ∫⁻ a : ℝ,
        ∫⁻ uF : Velocity d, ∫⁻ uG : Velocity d, ∫⁻ b : ℝ, f uF thetaF a timeG uG thetaG b
          ∂(volume : Measure ℝ) ∂(volume : Measure (Velocity d)) ∂(volume : Measure (Velocity d))
          ∂(volume : Measure ℝ) ∂muG ∂muF ∂(volume : Measure ℝ) := by
      apply lintegral_congr
      intro timeG
      apply lintegral_congr
      intro thetaF
      apply lintegral_congr
      intro thetaG
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, f]
      fun_prop
    _ = ∫⁻ timeG : ℝ, ∫⁻ thetaF : SF, ∫⁻ thetaG : SG, ∫⁻ a : ℝ,
        ∫⁻ uF : Velocity d, ∫⁻ b : ℝ, ∫⁻ uG : Velocity d, f uF thetaF a timeG uG thetaG b
          ∂(volume : Measure (Velocity d)) ∂(volume : Measure ℝ) ∂(volume : Measure (Velocity d))
          ∂(volume : Measure ℝ) ∂muG ∂muF ∂(volume : Measure ℝ) := by
      apply lintegral_congr
      intro timeG
      apply lintegral_congr
      intro thetaF
      apply lintegral_congr
      intro thetaG
      apply lintegral_congr
      intro a
      apply lintegral_congr
      intro uF
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, f]
      fun_prop
    _ = _ := by
      apply lintegral_congr
      intro timeG
      apply lintegral_congr
      intro thetaF
      apply lintegral_congr
      intro thetaG
      apply lintegral_congr
      intro a
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      dsimp only [Function.uncurry, f]
      fun_prop

/-- Exact whole original source with both clocks, fixed sphere vectors
and scalar fluxes before terminal and shared velocity, respectively. -/
theorem lintegral_joint_eq_clock_frame_terminal_shared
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
      ∫⁻ anchor : PhasePoint d, ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ,
      ∫⁻ thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1,
      ∫⁻ thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1,
      ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ terminalVelocity : Velocity d, ∫⁻ shared : Velocity d,
        ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
          ENNReal.ofReal (‖shared - anchor.2‖⁻¹) *
          ENNReal.ofReal (‖terminalVelocity - shared‖⁻¹) *
          ENNReal.ofReal a * ENNReal.ofReal b *
          T (terminalPairDecoder data wellFormed F G different exhaustive presentations
            bond bondForm uniqueBond secondBond noEmpty schedule
            (fixedFrameJoints epsilon omega0 refF refG
              (anchor, (timeF, timeG), (shared - anchor.2, terminalVelocity - shared),
                (thetaF, thetaG), (a, b))))
          ∂(volume : Measure (Velocity d)) ∂(volume : Measure (Velocity d))
          ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)
          ∂((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere)
          ∂((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere)
          ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)
          ∂(volume : Measure (PhasePoint d)) := by
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  let J : ContactJoint d × ContactJoint d → ℝ≥0∞ := fun joints =>
    T (terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule joints)
  have decoderMeasurable := measurable_terminalPairDecoder (d := d)
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    secondBond noEmpty schedule
  have hJ : Measurable J := hT.comp decoderMeasurable
  let W : FixedFrameParameters refF refG → ℝ≥0∞ := fun p =>
    c * c * ENNReal.ofReal (‖p.2.2.1.1‖⁻¹) * ENNReal.ofReal (‖p.2.2.1.2‖⁻¹) *
      ENNReal.ofReal p.2.2.2.2.1 * ENNReal.ofReal p.2.2.2.2.2 *
      J (fixedFrameJoints epsilon omega0 refF refG p)
  have hW : Measurable W :=
    (measurable_fixedFrame_test_and_weighted_test epsilon omega0 refF refG hJ).2
  have nestedWeight (p : FixedFrameParameters refF refG) : W p =
      c * (ENNReal.ofReal (‖p.2.2.1.1‖⁻¹) *
        (ENNReal.ofReal p.2.2.2.2.1 * (c *
          (ENNReal.ofReal (‖p.2.2.1.2‖⁻¹) *
            (ENNReal.ofReal p.2.2.2.2.2 * J (fixedFrameJoints epsilon omega0 refF refG p)))))) := by
    dsimp only [W]
    ac_rfl
  rw [OriginalNonserialCCFixedFrameSource.lintegral_joint_eq_two_fixed_partner_frames
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond noEmpty schedule hCF hCG hd omega0 refF refG he hT]
  apply lintegral_congr
  intro anchor
  calc
    _ = ∫⁻ timeF : ℝ, ∫⁻ uF : Velocity d,
        ∫⁻ thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1,
        ∫⁻ a : ℝ, ∫⁻ timeG : ℝ, ∫⁻ uG : Velocity d,
        ∫⁻ thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1,
        ∫⁻ b : ℝ, W (anchor, (timeF, timeG), (uF, uG), (thetaF, thetaG), (a, b))
          ∂(volume : Measure ℝ)
          ∂((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere)
          ∂(volume : Measure (Velocity d)) ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)
          ∂((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere)
          ∂(volume : Measure (Velocity d)) ∂(volume : Measure ℝ) := by
      simp_rw [nestedWeight]
      dsimp only [c, J]
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ,
        ∫⁻ thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1,
        ∫⁻ thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1,
        ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ uF : Velocity d, ∫⁻ uG : Velocity d,
          W (anchor, (timeF, timeG), (uF, uG), (thetaF, thetaG), (a, b))
          ∂(volume : Measure (Velocity d)) ∂(volume : Measure (Velocity d))
          ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)
          ∂((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere)
          ∂((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere)
          ∂(volume : Measure ℝ) ∂(volume : Measure ℝ) := by
      apply lintegral_congr
      intro timeF
      exact clock_frame_order refF refG W hW anchor timeF
    _ = _ := by
      apply lintegral_congr
      intro timeF
      apply lintegral_congr
      intro timeG
      apply lintegral_congr
      intro thetaF
      apply lintegral_congr
      intro thetaG
      apply lintegral_congr
      intro a
      apply lintegral_congr
      intro b
      exact lintegral_fixedFrame_velocities_eq_terminal_shared
        epsilon omega0 refF refG anchor timeF timeG thetaF thetaG a b hJ

end

end Boltzmann.Molecule.OriginalNonserialCCFixedFrameVelocitySource
