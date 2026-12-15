module

public import Boltzmann.Molecule.Definition73UnrestrictedResidualIntegralTransport
public import Boltzmann.Molecule.Definition73JointCompactTestMeasurability
public import Boltzmann.Molecule.Definition73JointStrictResidualNullPreimage
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Joint AE strong measurability for the ORIGINAL scaled-profile integrand

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67. The original joint bottom/output coordinates, literal
simultaneous residual and printed flux exactly once are retained.

The profile is only AE strongly measurable in the original atom-output
product volume. A Borel representative is internal to the proof. Nonzero
Haar scaling preserves its AE agreement in residual coordinates. A single
measurable null envelope covers the scaled disagreement set, and the proved
JOINT strict-residual-preimage theorem makes its actual joint preimage null.
Outside this one product-null set, profiles agree on the strict stratum;
off the strict stratum the actual printed flux vanishes at positive epsilon.
Thus the ORIGINAL joint integrand agrees AE with the Borel representative's
joint integrand and is itself AE strongly measurable.

This argument uses an explicit measurable null envelope and joint nullity,
not merely separate fiberwise AE statements or an unjustified nonlinear
AE composition. No sign, compact support, L1, pointwise Borel profile,
solution, dimension bound or nonempty carrier hypothesis is added. The
result is a measurability prerequisite, not a limit interchange, singular
nullity, full paper Delta identity or physical-indicator identification.
No original measure or finite-carrier instance is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The literal original joint scaled-profile/printed-flux integrand is AE
strongly measurable for an AE strongly measurable profile. The exceptional
set is proved null in the full original bottom/output product measure. -/
theorem aestronglyMeasurable_definition73LiteralResidual_scaledPrintedFlux_joint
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
    AEStronglyMeasurable
      (fun history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) =>
        (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
          profile (scale • definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon history.1 history.2)) *
          (definition73FixedBottomPrintedFluxProduct
            hpath presentations epsilon history.1 history.2).toReal * Q history)
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
        (Measure.pi fun _ : M.Atom =>
          (volume : Measure (Definition73LocalPhaseTimeOutput d)))) := by
  let originalVolume := Measure.pi fun _ : M.Atom =>
    (volume : Measure (Definition73LocalPhaseTimeOutput d))
  let jointVolume :=
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod originalVolume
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
  have disagreementNull : originalVolume
      {residual | profile (scale • residual) ≠ representative (scale • residual)} = 0 :=
    ae_iff.mp scaledAgreement
  obtain ⟨nullSet, disagreementSubset, nullSetMeasurable, nullSetNull⟩ :=
    exists_measurable_superset_of_null disagreementNull
  have jointNull : jointVolume
      {history | history.2 ∈ definition73FixedBottomPrintedStrictStratum
          hpath presentations history.1 ∧
        definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon history.1 history.2 ∈ nullSet} = 0 :=
    measure_jointStrictPreimage_definition73LiteralResidual_eq_zero
      schedule hpath presentations epsilon nullSet nullSetMeasurable nullSetNull
  have outsideJointException := measure_eq_zero_iff_ae_notMem.mp jointNull
  let integrand := fun (currentProfile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
      (history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d)) =>
    (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
      currentProfile (scale • definition73FixedBottomLiteralPrintedResidual
        hpath presentations epsilon history.1 history.2)) *
      (definition73FixedBottomPrintedFluxProduct
        hpath presentations epsilon history.1 history.2).toReal * Q history
  have jointAgreement : integrand profile =ᵐ[jointVolume] integrand representative := by
    filter_upwards [outsideJointException] with history outside
    by_cases strict : history.2 ∈ definition73FixedBottomPrintedStrictStratum
        hpath presentations history.1
    · have profilesEqual :
          profile (scale • definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon history.1 history.2) =
          representative (scale • definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon history.1 history.2) := by
        by_contra disagreement
        exact outside ⟨strict, disagreementSubset disagreement⟩
      simp only [integrand, profilesEqual]
    · have zero := definition73FixedBottomPrintedFluxProduct_eq_zero_of_not_strict
        hpath presentations hepsilon history.1 history.2 strict
      simp only [integrand, zero, ENNReal.toReal_zero, mul_zero, zero_mul]
  have representativeJointMeasurable : Measurable (integrand representative) :=
    (measurable_definition73LiteralResidual_scaledPrintedFlux_joint
      hpath presentations epsilon Q hQ representative representativeMeasurable).comp
        (measurable_const.prodMk measurable_id)
  change AEStronglyMeasurable (integrand profile) jointVolume
  exact representativeJointMeasurable.stronglyMeasurable.aestronglyMeasurable.congr
    jointAgreement.symm

end

end Boltzmann.Molecule
