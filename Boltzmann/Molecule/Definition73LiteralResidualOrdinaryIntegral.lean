module

public import Boltzmann.Molecule.Definition73LiteralRadiusResidualPullback
public import Boltzmann.Molecule.Definition73FixedBottomGlobalChangeVariables

/-!
# Ordinary signed integrals in literal printed residual coordinates

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.6),
and Proposition 7.5, especially the fixed-bottom integrations (7.10) and
(7.15). The actual simultaneous residual map has radius MINUS epsilon
in each scalar coordinate. Its exact Jacobian transforms the original
atom-indexed product volume on any measurable subset of the strict stratum.

The right-hand weight is the actual RADIAL Jacobian product, not the
printed epsilon-normal flux. These differ away from contact; a later
ordinary-volume Dirac approximation must retain their ratio explicitly.
Only the residual translation and the already-proved actual determinant
are used. No contact equation, supplied derivative, selected solution,
flux agreement, inverse chart, or integral identity is assumed.

The Bochner formula holds for arbitrary real tests with its usual integral
semantics; it does not separately assert integrability or a finite value.
All real diameters, dimensions, actual bottom phases and empty atom carriers
are retained. This is a genuine ordinary-volume change of variables, not a
singular-fiber limit or an identification of the unrestricted paper Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable {M : RawIncidence} {d : ℕ}

private theorem literalResidual_differentiableAt
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (strict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) :
    DifferentiableAt ℝ
      (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom) outputs := by
  have expression : definition73FixedBottomLiteralPrintedResidual
      hpath presentations epsilon bottom =
      fun current => definition73FixedBottomPrintedResidual
        hpath presentations epsilon bottom current -
          (fun _ : M.Atom => ((0 : PhasePoint d × PhasePoint d), epsilon)) := by
    funext current atom
    exact Prod.ext (sub_zero _).symm rfl
  rw [expression]
  exact (differentiableAt_definition73FixedBottomPrintedResidual
    hpath presentations epsilon bottom outputs strict).sub_const _

namespace RawIncidence.Definition73AtomLinearization

/-- The actual literal residual carries the ORIGINAL product volume with
its exact radial Jacobian. The printed collision flux is not substituted
off contact, and no bottom variable or atom coordinate is discarded. -/
theorem integral_definition73FixedBottomLiteralPrintedResidual_radialJacobian
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    {event : Set (M.Atom → Definition73LocalPhaseTimeOutput d)} (measurable : MeasurableSet event)
    (strict : event ⊆ definition73FixedBottomPrintedStrictStratum hpath presentations bottom)
    (test : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ) :
    ∫ residual in
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom '' event,
        test residual ∂(Measure.pi fun _ : M.Atom =>
          (volume : Measure (Definition73LocalPhaseTimeOutput d))) =
      ∫ outputs in event,
        (definition73FixedBottomRadialJacobianProduct hpath presentations bottom outputs).toReal *
          test (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom outputs)
        ∂(Measure.pi fun _ : M.Atom =>
          (volume : Measure (Definition73LocalPhaseTimeOutput d))) := by
  have derivative := fun outputs (member : outputs ∈ event) =>
    (literalResidual_differentiableAt hpath presentations epsilon bottom outputs
      (strict member)).hasFDerivAt.hasFDerivWithinAt (s := event)
  have injective : Set.InjOn
      (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom) event := by
    intro first firstMember second secondMember equal
    apply (injOn_definition73FixedBottomPrintedResidual
      schedule hpath presentations epsilon bottom) (strict firstMember) (strict secondMember)
    exact (definition73PrintedHistoryRadiusResidualMeasurableEquiv
      (M := M) (d := d) epsilon).injective equal
  calc
    _ = ∫ outputs in event,
        |(fderiv ℝ (definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon bottom) outputs).det| *
          test (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom outputs)
        ∂(Measure.pi fun _ : M.Atom =>
          (volume : Measure (Definition73LocalPhaseTimeOutput d))) := by
      simpa only [smul_eq_mul] using integral_image_eq_integral_abs_det_fderiv_smul
        (Measure.pi fun _ : M.Atom => (volume : Measure (Definition73LocalPhaseTimeOutput d)))
        measurable derivative injective test
    _ = _ := by
      apply setIntegral_congr_fun measurable
      intro outputs member
      have determinant := congrArg ENNReal.toReal
        (ofReal_abs_det_fderiv_definition73FixedBottomLiteralPrintedResidual
          schedule hpath presentations epsilon bottom outputs (strict member))
      have same : |(fderiv ℝ (definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon bottom) outputs).det| =
          (definition73FixedBottomRadialJacobianProduct
            hpath presentations bottom outputs).toReal := by
        simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using determinant
      exact congrArg (fun factor => factor *
        test (definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon bottom outputs)) same

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
