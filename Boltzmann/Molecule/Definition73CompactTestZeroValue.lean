module

public import Boltzmann.Molecule.Definition73LiteralResidualCompactTest
public import Boltzmann.Molecule.Definition73ResidualDiracInverseValue

/-!
# The actual compact-test value at zero is the residual-Dirac integral

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4 and Proposition 7.5 proof, printed pages 64--67. The test
and the measure are the existing independently defined objects on the
original atom-output carrier. The same literal residual inverse and its
exact strict image determine both sides.

When zero lies in that image, the actual inverse is strict and its literal
residual vanishes. Each scalar coordinate separately yields its actual
radius equal to epsilon. Only on this solution are the printed flux and
radial Jacobian identified; the proved positive finite Jacobian cancels.
Outside that image the test value and the actual measure integral are both
zero. No solution, contact equation or normalization is assumed.

The statement allows every real epsilon and every real test, without
continuity, compact support, measurability or integrability assumptions.
Those stronger test conditions are needed by a later approximation theorem,
not by this exact point-value identity. Empty atom carriers, empty strict
images and every natural dimension remain included. This identifies neither
the unrestricted paper Delta nor a critical-fiber completion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem fluxRatio_toReal_eq_one_of_literalResidual_zero
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (strict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom)
    (literalZero : definition73FixedBottomLiteralPrintedResidual
      hpath presentations epsilon bottom outputs = 0) :
    ((definition73FixedBottomRadialJacobianProduct hpath presentations bottom outputs)⁻¹ *
      definition73FixedBottomPrintedFluxProduct
        hpath presentations epsilon bottom outputs).toReal = 1 := by
  have contact (atom : M.Atom) :
      let incoming := (presentations atom).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)).1
      ‖incoming.1.1 - incoming.2.1 +
        (outputs atom).2 • (incoming.1.2 - incoming.2.2)‖ = epsilon := by
    let incoming := (presentations atom).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, outputs)).1
    have scalar : ‖incoming.1.1 - incoming.2.1 +
        (outputs atom).2 • (incoming.1.2 - incoming.2.2)‖ - epsilon = 0 :=
      congrArg (fun residual : M.Atom → Definition73LocalPhaseTimeOutput d =>
        (residual atom).2) literalZero
    exact sub_eq_zero.mp scalar
  have sameFlux :=
    definition73FixedBottomRadialJacobianProduct_eq_printedFluxProduct_of_contact
      hpath presentations epsilon bottom outputs contact
  have positiveFinite := definition73FixedBottomRadialJacobianProduct_pos_ne_top
    hpath presentations bottom outputs strict
  rw [← sameFlux, ENNReal.inv_mul_cancel positiveFinite.1.ne' positiveFinite.2,
    ENNReal.toReal_one]

/-- The existing inverse-coordinate test at zero is exactly the integral
against the independently defined actual residual-Dirac measure. No support,
regular-solution or positive-diameter premise is needed for this identity. -/
theorem definition73FixedBottomLiteralResidualCompactTest_zero_eq_integral
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (test : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ) :
    definition73FixedBottomLiteralResidualCompactTest
        schedule hpath presentations epsilon bottom test 0 =
      ∫ outputs, test outputs ∂definition73FixedBottomResidualDiracMeasure
        hpath presentations epsilon bottom := by
  let coordinates := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
    schedule hpath presentations epsilon bottom
  have integralValue :
      (∫ outputs, test outputs ∂definition73FixedBottomResidualDiracMeasure
        hpath presentations epsilon bottom) =
      if (0 : M.Atom → Definition73LocalPhaseTimeOutput d) ∈ coordinates.target then
        test (coordinates.symm 0) else 0 :=
    integral_definition73FixedBottomResidualDiracMeasure_eq_inverse_value
      schedule hpath presentations epsilon bottom test
  rw [integralValue]
  change (if (0 : M.Atom → Definition73LocalPhaseTimeOutput d) ∈ coordinates.target then
      ((definition73FixedBottomRadialJacobianProduct
          hpath presentations bottom (coordinates.symm 0))⁻¹ *
        definition73FixedBottomPrintedFluxProduct
          hpath presentations epsilon bottom (coordinates.symm 0)).toReal *
        test (coordinates.symm 0) else 0) = _
  by_cases zeroIn : (0 : M.Atom → Definition73LocalPhaseTimeOutput d) ∈ coordinates.target
  · simp only [ite_eq_left zeroIn]
    have strict : coordinates.symm 0 ∈
        definition73FixedBottomPrintedStrictStratum hpath presentations bottom :=
      coordinates.map_target zeroIn
    have literalZero : definition73FixedBottomLiteralPrintedResidual
        hpath presentations epsilon bottom (coordinates.symm 0) = 0 :=
      coordinates.right_inv zeroIn
    rw [fluxRatio_toReal_eq_one_of_literalResidual_zero hpath presentations epsilon
      bottom (coordinates.symm 0) strict literalZero, one_mul]
  · simp only [ite_eq_right zeroIn]

end

end Boltzmann.Molecule
