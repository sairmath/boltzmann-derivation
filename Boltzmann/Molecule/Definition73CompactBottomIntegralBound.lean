module

public import Boltzmann.Molecule.Definition73LiteralResidualCompactBottomBound
public import Boltzmann.Molecule.Definition73UnrestrictedResidualIntegralTransport
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A common bottom-integrable bound for the actual ordinary approximants

Locked source: arXiv:2408.07818v3, COMPLETE Definition 7.3, Remark 7.4,
the Proposition 7.5 proof and Remarks 7.6--7.7, printed pages 64--67.
The actual ordinary-volume approximants, with printed flux exactly once,
have a common integrable compact-bottom bound for a continuous compact
joint test. The bound precedes EVERY nonnegative unit-integral profile
and EVERY positive scale. Compact support of the profile is not needed
for this estimate.

The actual inverse test bound is derived from the joint compact test.
Exact ordinary transport and genuine Haar scaling give the estimate;
the profile has integral one in the SAME literal atom-output volume.
No measurability of a nonlinear pullback is assumed, and no joint
integrability or limit interchange is inferred from this integral bound.
All dimensions, original carriers and empty-atom cases remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The actual original ordinary approximants share a derived bottom-L1
bound, independently of the normalized nonnegative profile and scale. -/
theorem exists_integrable_compactBottomBound_definition73LiteralResidual_integral
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
    ∃ bound : ℝ, 0 ≤ bound ∧
      Integrable ((Prod.fst '' tsupport Q).indicator (fun _ => bound))
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) ∧
      ∀ profile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ,
        (∀ residual, 0 ≤ profile residual) →
        (∫ residual, profile residual ∂(Measure.pi fun _ : M.Atom =>
          (volume : Measure (Definition73LocalPhaseTimeOutput d))) = 1) →
        ∀ scale : ℝ, 0 < scale →
          ∀ bottom : Definition73BottomEndPhaseConfiguration d M,
            ‖∫ outputs,
              (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
                profile (scale • definition73FixedBottomLiteralPrintedResidual
                  hpath presentations epsilon bottom outputs)) *
                (definition73FixedBottomPrintedFluxProduct
                  hpath presentations epsilon bottom outputs).toReal * Q (bottom, outputs)
              ∂(Measure.pi fun _ : M.Atom =>
                (volume : Measure (Definition73LocalPhaseTimeOutput d)))‖ ≤
              (Prod.fst '' tsupport Q).indicator (fun _ => bound) bottom := by
  obtain ⟨bound, nonnegative, testBound, integrableBound⟩ :=
    exists_integrable_compactBottomBound_definition73LiteralResidualCompactTest
      schedule hpath presentations hepsilon Q hQ hcompact
  refine ⟨bound, nonnegative, integrableBound, ?_⟩
  intro profile hprofile hprofileOne scale hscale bottom
  let μ := Measure.pi fun _ : M.Atom =>
    (volume : Measure (Definition73LocalPhaseTimeOutput d))
  let kernel := fun residual : M.Atom → Definition73LocalPhaseTimeOutput d =>
    scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
      profile (scale • residual)
  have kernelNonnegative : ∀ residual, 0 ≤ kernel residual := fun residual =>
    mul_nonneg (pow_nonneg hscale.le _) (hprofile _)
  have kernelIntegrable : Integrable kernel μ :=
    ((integrable_of_integral_eq_one hprofileOne).comp_smul hscale.ne').const_mul _
  have kernelOne : ∫ residual, kernel residual ∂μ = 1 := by
    change (∫ residual,
      scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
        profile (scale • residual) ∂μ) = 1
    rw [integral_const_mul,
      Measure.integral_comp_smul_of_nonneg μ profile scale (hR := hscale.le),
      hprofileOne, smul_eq_mul, mul_one,
      mul_inv_cancel₀ (pow_ne_zero _ hscale.ne')]
  let test := definition73FixedBottomLiteralResidualCompactTest
    schedule hpath presentations epsilon bottom (fun outputs => Q (bottom, outputs))
  let boundAtBottom := (Prod.fst '' tsupport Q).indicator (fun _ => bound) bottom
  have boundIntegral :
      ‖∫ residual, kernel residual * test residual ∂μ‖ ≤
        ∫ residual, kernel residual * boundAtBottom ∂μ := by
    apply norm_integral_le_of_norm_le (kernelIntegrable.mul_const boundAtBottom)
    exact Filter.Eventually.of_forall fun residual => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (kernelNonnegative residual)]
      exact mul_le_mul_of_nonneg_left (testBound bottom residual)
        (kernelNonnegative residual)
  have boundValue : (∫ residual, kernel residual * boundAtBottom ∂μ) = boundAtBottom := by
    rw [integral_mul_const, kernelOne, one_mul]
  rw [boundValue] at boundIntegral
  rw [integral_definition73LiteralResidual_printedFlux_eq_compactTest_unrestricted
    schedule hpath presentations hepsilon bottom (fun outputs => Q (bottom, outputs))
    kernel]
  exact boundIntegral

end

end Boltzmann.Molecule
