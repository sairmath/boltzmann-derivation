module

public import Boltzmann.Molecule.Definition73LiteralResidualOrdinaryIntegral
public import Boltzmann.Molecule.Definition73LiteralResidualCompactTest
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exact ordinary integral transport for the printed residual test

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67, especially the printed incoming flux and fixed-bottom
integrations in (7.3)--(7.4), (7.10) and (7.15).

This is an actual ordinary-volume identity before any approximation limit.
The original atom-indexed product of local output-phase/time volumes occurs
on BOTH sides. The literal simultaneous residual and its proved inverse
transport the original test multiplied by the printed incoming flux.
The inverse-coordinate test retains its actual inverse-radial-Jacobian
times printed-flux density. The radial Jacobian cancels only with its own
inverse, using strict positivity and finiteness. In particular it is NEVER
replaced by the printed flux away from contact.

The sole test restriction is topological support inside the original strict
stratum. Neither the test nor the kernel is assumed continuous, compactly
supported, measurable or integrable; the equality uses the existing total
Bochner change-of-variables identity and asserts no separate integrability.
Every real diameter, original bottom tuple, ordered output phase, real clock,
empty atom carrier and empty strict stratum is retained. This does not take
a mollifier limit, remove the support cutoff, identify physical indicators
or complete the unrestricted associated Delta of Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable {M : RawIncidence} {d : ℕ}

/-- Exact ordinary-volume transport of the printed-flux-weighted test
through the ACTUAL literal residual. No off-contact flux/Jacobian equality
or auxiliary analytic premise is supplied. -/
theorem integral_definition73LiteralResidual_printedFlux_eq_compactTest
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (q : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hsupport : tsupport q ⊆ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom)
    (kernel : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ) :
    (∫ outputs,
      kernel (definition73FixedBottomLiteralPrintedResidual
        hpath presentations epsilon bottom outputs) *
        (definition73FixedBottomPrintedFluxProduct
          hpath presentations epsilon bottom outputs).toReal * q outputs
      ∂(Measure.pi fun _ : M.Atom =>
        (volume : Measure (Definition73LocalPhaseTimeOutput d)))) =
      ∫ residual, kernel residual *
        definition73FixedBottomLiteralResidualCompactTest
          schedule hpath presentations epsilon bottom q residual
        ∂(Measure.pi fun _ : M.Atom =>
          (volume : Measure (Definition73LocalPhaseTimeOutput d))) := by
  let stratum := definition73FixedBottomPrintedStrictStratum hpath presentations bottom
  let residual := definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom
  let coordinates := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
    schedule hpath presentations epsilon bottom
  let jacobian := definition73FixedBottomRadialJacobianProduct hpath presentations bottom
  let flux := definition73FixedBottomPrintedFluxProduct hpath presentations epsilon bottom
  let density := fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d =>
    ((jacobian outputs)⁻¹ * flux outputs).toReal
  let inverseTest := definition73FixedBottomLiteralResidualCompactTest
    schedule hpath presentations epsilon bottom q
  let originalVolume := Measure.pi fun _ : M.Atom =>
    (volume : Measure (Definition73LocalPhaseTimeOutput d))
  change (∫ outputs, kernel (residual outputs) * (flux outputs).toReal * q outputs
      ∂originalVolume) = ∫ target, kernel target * inverseTest target ∂originalVolume
  have measurable : MeasurableSet stratum := coordinates.open_source.measurableSet
  have inverseTest_on (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
      (strict : outputs ∈ stratum) :
      inverseTest (residual outputs) = density outputs * q outputs := by
    have member : residual outputs ∈ residual '' stratum := ⟨outputs, strict, rfl⟩
    have inverse : coordinates.symm (residual outputs) = outputs := coordinates.left_inv strict
    change (if residual outputs ∈ residual '' stratum then
      density (coordinates.symm (residual outputs)) * q (coordinates.symm (residual outputs))
      else 0) = density outputs * q outputs
    rw [ite_eq_left member, inverse]
  have cancelDensity (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
      (strict : outputs ∈ stratum) :
      (jacobian outputs).toReal * density outputs = (flux outputs).toReal := by
    have positiveFinite := definition73FixedBottomRadialJacobianProduct_pos_ne_top
      hpath presentations bottom outputs strict
    have nonzero : (jacobian outputs).toReal ≠ 0 :=
      (ENNReal.toReal_pos positiveFinite.1.ne' positiveFinite.2).ne'
    change (jacobian outputs).toReal *
      ((jacobian outputs)⁻¹ * flux outputs).toReal = (flux outputs).toReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
      mul_inv_cancel₀ nonzero, one_mul]
  have transport := schedule.integral_definition73FixedBottomLiteralPrintedResidual_radialJacobian
    hpath presentations epsilon bottom measurable (subset_refl stratum)
    (fun target => kernel target * inverseTest target)
  calc
    _ = ∫ outputs in stratum,
        kernel (residual outputs) * (flux outputs).toReal * q outputs ∂originalVolume := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro outputs outside
      have zero : q outputs = 0 := by
        by_contra nonzero
        exact outside (hsupport (subset_tsupport q nonzero))
      simp only [zero, mul_zero]
    _ = ∫ outputs in stratum,
        (jacobian outputs).toReal *
          (kernel (residual outputs) * inverseTest (residual outputs)) ∂originalVolume := by
      apply setIntegral_congr_fun measurable
      intro outputs strict
      change kernel (residual outputs) * (flux outputs).toReal * q outputs =
        (jacobian outputs).toReal *
          (kernel (residual outputs) * inverseTest (residual outputs))
      rw [inverseTest_on outputs strict]
      calc
        _ = kernel (residual outputs) *
            ((jacobian outputs).toReal * density outputs) * q outputs := by
              rw [cancelDensity outputs strict]
        _ = _ := by ring
    _ = ∫ target in residual '' stratum,
        kernel target * inverseTest target ∂originalVolume := transport.symm
    _ = ∫ target, kernel target * inverseTest target ∂originalVolume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro target outside
      have zero : inverseTest target = 0 := by
        change (if target ∈ residual '' stratum then
          density (coordinates.symm target) * q (coordinates.symm target) else 0) = 0
        exact ite_eq_right outside
      rw [zero, mul_zero]

end

end Boltzmann.Molecule
