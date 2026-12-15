module

public import Boltzmann.Molecule.Definition73UnrestrictedResidualIntegralTransport
public import Boltzmann.Molecule.Definition73JointCompactTestMeasurability
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Strong measurability of the ORIGINAL ordinary fiber integral

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67. The original ordinary scaled-profile integral retains the
literal residual, printed flux exactly once and every bottom/output/time
coordinate. Its dependence on the bottom configuration is strongly
measurable for any measurable joint test and any profile that is merely
AE strongly measurable in the ORIGINAL atom-output product volume.

A Borel representative is chosen only inside the proof. Nonzero Haar
scaling transfers its AE agreement to the scaled profile in RESIDUAL
coordinates. The exact unrestricted printed-flux change of variables is
then applied for EACH bottom to both profiles. It proves pointwise equality
of the two total fiber integrals without pulling an AE identity through the
nonlinear residual map. Joint measurability of the representative's original
integrand gives strong measurability of its fiber integral; the pointwise
identity returns the statement for the ORIGINAL profile.

No pointwise Borel profile premise, sign, compact support or integrability
of either test is required. The total Bochner convention is unchanged.
There is no assertion of joint inverse measurability, limit interchange,
critical-fiber nullity or physical-indicator identity. Positive epsilon is
used by the proved unrestricted transport, while the scale need only be
nonzero. All dimensions, empty carriers and genuine original volumes remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The actual original ordinary fiber integral is strongly measurable in
the bottom tuple even when the profile is only AE strongly measurable.
No measurability is transported through the nonlinear residual map. -/
theorem stronglyMeasurable_integral_definition73LiteralResidual_scaledPrintedFlux
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) → ℝ)
    (hQ : Measurable Q)
    (profile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hprofile : AEStronglyMeasurable profile
      (Measure.pi fun _ : M.Atom =>
        (volume : Measure (Definition73LocalPhaseTimeOutput d))))
    (scale : ℝ) (hscale : scale ≠ 0) :
    StronglyMeasurable (fun bottom : Definition73BottomEndPhaseConfiguration d M =>
      ∫ outputs,
        (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
          profile (scale • definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon bottom outputs)) *
          (definition73FixedBottomPrintedFluxProduct
            hpath presentations epsilon bottom outputs).toReal * Q (bottom, outputs)
        ∂(Measure.pi fun _ : M.Atom =>
          (volume : Measure (Definition73LocalPhaseTimeOutput d)))) := by
  let originalVolume := Measure.pi fun _ : M.Atom =>
    (volume : Measure (Definition73LocalPhaseTimeOutput d))
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure (Definition73LocalPhaseTimeOutput d)) := by
    change SigmaFinite ((volume : Measure (PhasePoint d × PhasePoint d)).prod
      (volume : Measure ℝ))
    infer_instance
  letI : SigmaFinite originalVolume := by
    change SigmaFinite (Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d)))
    infer_instance
  letI : Measure.IsAddHaarMeasure originalVolume := by
    letI : MeasurableAdd (Definition73LocalPhaseTimeOutput d) := by
      change MeasurableAdd (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
      infer_instance
    exact Measure.pi.isAddHaarMeasure _
  change AEStronglyMeasurable profile originalVolume at hprofile
  let representative := hprofile.mk profile
  have representativeMeasurable : Measurable representative :=
    hprofile.stronglyMeasurable_mk.measurable
  have scaledAgreement :
      (fun residual : M.Atom → Definition73LocalPhaseTimeOutput d =>
        profile (scale • residual)) =ᵐ[originalVolume]
      (fun residual => representative (scale • residual)) :=
    (Measure.quasiMeasurePreserving_smul originalVolume hscale).ae_eq_comp hprofile.ae_eq_mk
  let fiber := fun (currentProfile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
      (bottom : Definition73BottomEndPhaseConfiguration d M) =>
    ∫ outputs,
      (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
        currentProfile (scale • definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon bottom outputs)) *
        (definition73FixedBottomPrintedFluxProduct
          hpath presentations epsilon bottom outputs).toReal * Q (bottom, outputs)
      ∂originalVolume
  have sameAtomEnumeration :
      Fintype.ofFinite M.Atom = (inferInstance : Fintype M.Atom) := Subsingleton.elim _ _
  have sameFiber : ∀ bottom, fiber profile bottom = fiber representative bottom := by
    intro bottom
    let inverseTest := definition73FixedBottomLiteralResidualCompactTest
      schedule hpath presentations epsilon bottom (fun outputs => Q (bottom, outputs))
    have transport (currentProfile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ) :
        fiber currentProfile bottom =
          ∫ residual,
            (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
              currentProfile (scale • residual)) * inverseTest residual ∂originalVolume := by
      have known := integral_definition73LiteralResidual_printedFlux_eq_compactTest_unrestricted
        schedule hpath presentations hepsilon bottom (fun outputs => Q (bottom, outputs))
        (fun residual =>
          scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
            currentProfile (scale • residual))
      simpa only [sameAtomEnumeration] using known
    rw [transport profile, transport representative]
    apply integral_congr_ae
    filter_upwards [scaledAgreement] with residual agreement
    rw [agreement]
  have jointMeasurable : Measurable
      (fun history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) =>
        (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
          representative (scale • definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon history.1 history.2)) *
          (definition73FixedBottomPrintedFluxProduct
            hpath presentations epsilon history.1 history.2).toReal * Q history) :=
    (measurable_definition73LiteralResidual_scaledPrintedFlux_joint
      hpath presentations epsilon Q hQ representative representativeMeasurable).comp
        (measurable_const.prodMk measurable_id)
  have representativeFiberMeasurable : StronglyMeasurable (fiber representative) :=
    jointMeasurable.stronglyMeasurable.integral_prod_right' (ν := originalVolume)
  change StronglyMeasurable (fiber profile)
  have fibersEqual : fiber profile = fiber representative := funext sameFiber
  rw [fibersEqual]
  exact representativeFiberMeasurable

end

end Boltzmann.Molecule
