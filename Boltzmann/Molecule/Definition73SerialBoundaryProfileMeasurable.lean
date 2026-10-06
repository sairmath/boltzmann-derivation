module

public import Boltzmann.Molecule.Definition73SerialOutputProfileMeasurable
public import Boltzmann.Molecule.Definition73SerialOutputBoundaryChart

/-!
# Joint measurability of the actual weighted serial boundary profile



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1, printed pages
79--80, (9.33)--(9.34). The original common output is reconstructed from
both signed clocks and the final phase. Composing the proved double
native perpendicular profile with this explicit measurable map retains
the SAME complete joint test and the actual dependent second anchor.
The inverse native time-gap power and both real velocity powers are
included literally.

All expressions are measurable also on the clock diagonal, using their
existing total definitions. This does not assert that the inverse chart
recovers a prescribed boundary on that diagonal. The native profiles and
weights may be infinite. No measurable-family, finite-profile, source-law,
clock-separation, radius-sign, dimension or every-fixed-fiber premise is
introduced; only the supplied anchor and full test are assumed measurable.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SerialBoundaryProfileMeasurable

open MeasureTheory FixedTopContactSurface SlotZeroOutputJoint
open SerialOutputBoundaryChart HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- The literal weighted double native profile is jointly measurable in
arbitrary passive parameters, both signed clocks and the final phase. -/
theorem measurable_serial_boundary_profile
    {P : Type*} [MeasurableSpace P] {d : ℕ} (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d) (anchor : P → PhasePoint d)
    (measurableAnchor : Measurable anchor)
    {Q : P × (ContactJoint d × ContactJoint d) → ℝ≥0∞}
    (measurableQ : Measurable Q) :
    Measurable (fun p : P × ((ℝ × ℝ) × PhasePoint d) =>
      let firstAnchor := anchor p.1
      let yF := recoverFirstOutput p.2.1.1 p.2.1.2 firstAnchor p.2.2.2 p.2.2.1
      (ENNReal.ofReal (|p.2.1.2 - p.2.1.1| ^ d))⁻¹ *
        (ENNReal.ofReal (‖yF - firstAnchor.2‖ ^ (-((d : ℝ) - 2))) *
          ENNReal.ofReal (‖p.2.2.2 - yF‖ ^ (-((d : ℝ) - 2))) *
            ∫⁻ wF : (Submodule.span ℝ
                {(outputNormal omega0 firstAnchor.2 yF : Velocity d)})ᗮ,
              let jointF := outputJoint epsilon firstAnchor p.2.1.1
                (outputNormal omega0 firstAnchor.2 yF) (yF + (wF : Velocity d)) yF
              ∫⁻ wG : (Submodule.span ℝ
                  {(outputNormal omega0 yF p.2.2.2 : Velocity d)})ᗮ,
                Q (p.1, (jointF, outputJoint epsilon jointF.2.1.1 p.2.1.2
                  (outputNormal omega0 yF p.2.2.2)
                  (p.2.2.2 + (wG : Velocity d)) p.2.2.2)))) := by
  let X := P × ((ℝ × ℝ) × PhasePoint d)
  have hAnchor : Measurable (fun p : X => anchor p.1) :=
    measurableAnchor.comp measurable_fst
  have hTimeF : Measurable (fun p : X => p.2.1.1) := measurable_snd.fst.fst
  have hTimeG : Measurable (fun p : X => p.2.1.2) := measurable_snd.fst.snd
  have hPosition : Measurable (fun p : X => p.2.2.1) := measurable_snd.snd.fst
  have hVelocity : Measurable (fun p : X => p.2.2.2) := measurable_snd.snd.snd
  let recovered : X → Velocity d := fun p =>
    recoverFirstOutput p.2.1.1 p.2.1.2 (anchor p.1) p.2.2.2 p.2.2.1
  have hRecovered : Measurable recovered := by
    unfold recovered recoverFirstOutput
    exact (hTimeG.sub hTimeF).inv.smul
      ((hPosition.add (hTimeG.smul hVelocity)).sub
        (hAnchor.fst.add (hTimeF.smul hAnchor.snd)))
  have profileCoordinates : Measurable
      (fun p : X => (p.1, (p.2.1, (recovered p, p.2.2.2)))) :=
    measurable_fst.prodMk
      (measurable_snd.fst.prodMk (hRecovered.prodMk hVelocity))
  have nativeProfile := SerialOutputProfileMeasurable.measurable_serial_output_profile
    epsilon omega0 anchor measurableAnchor measurableQ
  have composed := nativeProfile.comp profileCoordinates
  have gapWeight : Measurable (fun p : X =>
      (ENNReal.ofReal (|p.2.1.2 - p.2.1.1| ^ d))⁻¹) :=
    ((hTimeG.sub hTimeF).abs.pow_const d).ennreal_ofReal.inv
  have firstWeight : Measurable (fun p : X =>
      ENNReal.ofReal (‖recovered p - (anchor p.1).2‖ ^ (-((d : ℝ) - 2)))) :=
    ((hRecovered.sub hAnchor.snd).norm.pow_const (-((d : ℝ) - 2))).ennreal_ofReal
  have secondWeight : Measurable (fun p : X =>
      ENNReal.ofReal (‖p.2.2.2 - recovered p‖ ^ (-((d : ℝ) - 2)))) :=
    ((hVelocity.sub hRecovered).norm.pow_const (-((d : ℝ) - 2))).ennreal_ofReal
  have weighted := gapWeight.mul ((firstWeight.mul secondWeight).mul composed)
  exact weighted

end

end Boltzmann.Molecule.SerialBoundaryProfileMeasurable
