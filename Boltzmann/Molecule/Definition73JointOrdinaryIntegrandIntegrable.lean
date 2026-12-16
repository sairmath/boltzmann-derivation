module

public import Boltzmann.Molecule.Definition73LiteralResidualWeightedIntegrable
public import Boltzmann.Molecule.Definition73JointCompactTestMeasurability
public import Boltzmann.Molecule.Definition73CompactBottomIntegralBound
public import Boltzmann.Molecule.Definition73JointOrdinaryIntegrandAEMeasurable
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Genuine joint L1 for the original ordinary residual approximants

Locked source: arXiv:2408.07818v3, COMPLETE Definition 7.3, Remark 7.4,
the Proposition 7.5 proof and Remarks 7.6--7.7, printed pages 64--67.
The actual ordinary scaled-profile integrand is integrable in the product
of the ORIGINAL bottom volume and the literal atom-output product volume.
The residual, shared incoming phases and single printed-flux factor are
unchanged. The joint test may have either sign.

The profile is nonnegative and has integral one in the same atom-output
volume; this derives its L1 and AE strong measurability. No pointwise Borel
or compact-profile premise is supplied. The actual joint null-preimage
bridge gives AE strong measurability of the original integrand. Each fiber
is genuinely L1 by the proved Jacobian integrability equivalence, not by
an equality of total Bochner integrals. Its norm is the actual integrand
with the absolute value of the joint test. The compact-bottom estimate for
that test then bounds the integral of these norms by a genuine bottom-L1
function. Only after these facts are established is the product L1
criterion applied; no Fubini identity is presumed.

Positive scale and epsilon are explicit. There is no dimension bound,
strict-support cutoff, nonempty carrier, physical-indicator or complete
paper Delta assertion. Empty bottom and atom carriers are retained, and
no original finite-carrier or volume instance is replaced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The exact original joint ordinary approximant is L1. Joint AE strong
measurability, every fiber's L1 property and bottom integrability of the
fiber norms are all derived from the displayed hypotheses. -/
theorem integrable_definition73LiteralResidual_scaledPrintedFlux_joint
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hnonnegative : ∀ residual, 0 ≤ profile residual)
    (hprofileOne : ∫ residual, profile residual ∂(Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) = 1)
    (scale : ℝ) (hscale : 0 < scale) :
    Integrable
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
  letI : BorelSpace (Definition73LocalPhaseTimeOutput d) := by
    change BorelSpace (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : SecondCountableTopology (Definition73LocalPhaseTimeOutput d) := by
    change SecondCountableTopology
      (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : BorelSpace (Definition73BottomEndPhaseConfiguration d M) := by
    change BorelSpace (M.BottomEnd → PhasePoint d)
    infer_instance
  letI : SecondCountableTopology (Definition73BottomEndPhaseConfiguration d M) := by
    change SecondCountableTopology (M.BottomEnd → PhasePoint d)
    infer_instance
  let atomVolume := Measure.pi fun _ : M.Atom =>
    (volume : Measure (Definition73LocalPhaseTimeOutput d))
  let bottomVolume : Measure (Definition73BottomEndPhaseConfiguration d M) := volume
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure (Definition73LocalPhaseTimeOutput d)) := by
    change SigmaFinite ((volume : Measure (PhasePoint d × PhasePoint d)).prod
      (volume : Measure ℝ))
    infer_instance
  letI : SigmaFinite atomVolume := by
    change SigmaFinite (Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d)))
    infer_instance
  let integrand := fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) =>
    (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
      profile (scale • definition73FixedBottomLiteralPrintedResidual
        hpath presentations epsilon history.1 history.2)) *
      (definition73FixedBottomPrintedFluxProduct
        hpath presentations epsilon history.1 history.2).toReal * Q history
  change Integrable integrand (bottomVolume.prod atomVolume)
  have jointMeasurable : AEStronglyMeasurable integrand (bottomVolume.prod atomVolume) :=
    aestronglyMeasurable_definition73LiteralResidual_scaledPrintedFlux_joint
      schedule hpath presentations hepsilon Q hQ.measurable profile
      (integrable_of_integral_eq_one hprofileOne).aestronglyMeasurable scale hscale.ne'
  have fibers : ∀ bottom : Definition73BottomEndPhaseConfiguration d M,
      Integrable (fun outputs => integrand (bottom, outputs)) atomVolume := by
    intro bottom
    have sectionTest := continuous_hasCompactSupport_definition73JointCompactTest_section
      Q hQ hcompact bottom
    exact integrable_definition73LiteralResidual_printedFlux_scaledProfile
      schedule hpath presentations hepsilon bottom (fun outputs => Q (bottom, outputs))
      sectionTest.1 sectionTest.2 profile hprofileOne scale hscale
  let absoluteTest := fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) => |Q history|
  have absoluteContinuous : Continuous absoluteTest := hQ.abs
  have absoluteCompact : HasCompactSupport absoluteTest := hcompact.abs
  obtain ⟨bound, _nonnegative, integrableBound, approximationBound⟩ :=
    exists_integrable_compactBottomBound_definition73LiteralResidual_integral
      schedule hpath presentations hepsilon absoluteTest absoluteContinuous absoluteCompact
  have normIdentity (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
      ‖integrand history‖ =
        (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
          profile (scale • definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon history.1 history.2)) *
          (definition73FixedBottomPrintedFluxProduct
            hpath presentations epsilon history.1 history.2).toReal * absoluteTest history := by
    have kernelNonnegative : 0 ≤
        scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
          profile (scale • definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon history.1 history.2) :=
      mul_nonneg (pow_nonneg hscale.le _) (hnonnegative _)
    change ‖_ * Q history‖ = _ * |Q history|
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg kernelNonnegative ENNReal.toReal_nonneg), Real.norm_eq_abs]
  have normIntegral_eq (bottom : Definition73BottomEndPhaseConfiguration d M) :
      (∫ outputs, ‖integrand (bottom, outputs)‖ ∂atomVolume) =
        ∫ outputs,
          (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
            profile (scale • definition73FixedBottomLiteralPrintedResidual
              hpath presentations epsilon bottom outputs)) *
            (definition73FixedBottomPrintedFluxProduct
              hpath presentations epsilon bottom outputs).toReal * absoluteTest (bottom, outputs)
          ∂atomVolume :=
    integral_congr_ae (Filter.Eventually.of_forall fun outputs => normIdentity (bottom, outputs))
  have normFiberIntegrable : Integrable
      (fun bottom => ∫ outputs, ‖integrand (bottom, outputs)‖ ∂atomVolume) bottomVolume := by
    refine integrableBound.mono' jointMeasurable.norm.integral_prod_right' ?_
    exact Filter.Eventually.of_forall fun bottom => by
      rw [normIntegral_eq bottom]
      exact approximationBound profile hnonnegative hprofileOne scale hscale bottom
  exact (integrable_prod_iff jointMeasurable).mpr
    ⟨Filter.Eventually.of_forall fibers, normFiberIntegrable⟩

end

end Boltzmann.Molecule
