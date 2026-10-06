module

public import Boltzmann.Molecule.Definition73LiteralResidualInverseCoordinates
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The actual residual-Dirac value at the genuine inverse zero coordinate

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4 and Proposition 7.5 proof, printed pages 64--67. The measure
below is the independently defined fixed-bottom residual-Dirac measure,
not an ordinary-volume replacement or a newly normalized measure.

The literal residual's proved partial homeomorphism determines both cases.
If zero belongs to its exact strict image, its SAME inverse gives an actual
strict residual solution. Translating the scalar coordinate back yields
the separate radius target at every atom. The existing measure theorem
then cancels the actual positive finite radial Jacobian against the printed
flux, whose equality is derived term by term ON that contact solution.
If zero is outside the strict image, there is no strict solution and the
existing actual measure is zero. No contact or existence premise is added.

Consequently every real test has the literal inverse-zero value, or zero,
without measurability or integrability assumptions on the test. Native
measurable singletons justify the Bochner Dirac formula. Every real diameter,
natural dimension, original bottom phase and empty atom carrier is retained.
This identifies the actual point value needed by a later compact-test
approximation; it proves no approximation limit, unrestricted critical-
fiber completion, physical indicator or full associated-Delta identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem literalZero_iff_radiusTarget
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) :
    definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom outputs = 0 ↔
      definition73FixedBottomPrintedResidual hpath presentations epsilon bottom outputs =
        fun _ : M.Atom ↦ ((0 : PhasePoint d × PhasePoint d), epsilon) := by
  let translation := definition73PrintedHistoryRadiusResidualMeasurableEquiv
    (M := M) (d := d) epsilon
  have targetZero : translation (fun _ : M.Atom ↦ ((0 : PhasePoint d × PhasePoint d), epsilon)) =
      (0 : M.Atom → Definition73LocalPhaseTimeOutput d) := by
    funext atom
    change ((0 : PhasePoint d × PhasePoint d), epsilon - epsilon) =
      (0 : Definition73LocalPhaseTimeOutput d)
    exact Prod.ext rfl (sub_self epsilon)
  change translation
      (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom outputs) = 0 ↔ _
  constructor
  · intro zero
    apply translation.injective
    exact zero.trans targetZero.symm
  · intro radiusTarget
    rw [radiusTarget]
    exact targetZero

/-- The independent actual measure is exactly the unit Dirac at the SAME
inverse zero coordinate when zero lies in the strict image, and is zero
otherwise. In particular no strict solution is assumed for any bottom tuple. -/
theorem definition73FixedBottomResidualDiracMeasure_eq_if_literal_zero_mem_image
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    let coordinates := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
      schedule hpath presentations epsilon bottom
    definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom =
      if (0 : M.Atom → Definition73LocalPhaseTimeOutput d) ∈
          definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
            definition73FixedBottomPrintedStrictStratum hpath presentations bottom then
        Measure.dirac (coordinates.symm 0)
      else 0 := by
  let coordinates := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
    schedule hpath presentations epsilon bottom
  change definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom =
    if (0 : M.Atom → Definition73LocalPhaseTimeOutput d) ∈
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum hpath presentations bottom then
      Measure.dirac (coordinates.symm 0) else 0
  have readers :
      (coordinates : (M.Atom → Definition73LocalPhaseTimeOutput d) →
          (M.Atom → Definition73LocalPhaseTimeOutput d)) =
          definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ∧
        coordinates.source = definition73FixedBottomPrintedStrictStratum hpath presentations bottom ∧
        coordinates.target = definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon bottom ''
            definition73FixedBottomPrintedStrictStratum hpath presentations bottom :=
    definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph_coordinates
      schedule hpath presentations epsilon bottom
  by_cases zeroIn : (0 : M.Atom → Definition73LocalPhaseTimeOutput d) ∈
      definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
        definition73FixedBottomPrintedStrictStratum hpath presentations bottom
  · rw [ite_eq_left zeroIn]
    have inTarget : (0 : M.Atom → Definition73LocalPhaseTimeOutput d) ∈
        coordinates.target := by
      rw [readers.2.2]
      exact zeroIn
    have strict : coordinates.symm 0 ∈
        definition73FixedBottomPrintedStrictStratum hpath presentations bottom := by
      simpa only [readers.2.1] using coordinates.map_target inTarget
    have literalZero : definition73FixedBottomLiteralPrintedResidual
        hpath presentations epsilon bottom (coordinates.symm 0) = 0 := by
      simpa only [readers.1] using coordinates.right_inv inTarget
    exact definition73FixedBottomResidualDiracMeasure_eq_dirac_of_residual
      schedule hpath presentations epsilon bottom (coordinates.symm 0) strict
      ((literalZero_iff_radiusTarget hpath presentations epsilon bottom
        (coordinates.symm 0)).mp literalZero)
  · rw [ite_eq_right zeroIn]
    apply definition73FixedBottomResidualDiracMeasure_eq_zero_of_no_residual
      schedule hpath presentations epsilon bottom
    rintro ⟨outputs, strict, radiusTarget⟩
    exact zeroIn ⟨outputs, strict,
      (literalZero_iff_radiusTarget hpath presentations epsilon bottom outputs).mpr radiusTarget⟩

/-- Every arbitrary real test integrates against the actual measure to its
literal inverse-zero value, or zero when the strict zero fiber is empty.
No measurable or integrable test hypothesis is needed for a unit Dirac. -/
theorem integral_definition73FixedBottomResidualDiracMeasure_eq_inverse_value
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (test : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ) :
    let coordinates := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
      schedule hpath presentations epsilon bottom
    (∫ outputs, test outputs ∂definition73FixedBottomResidualDiracMeasure
      hpath presentations epsilon bottom) =
      if (0 : M.Atom → Definition73LocalPhaseTimeOutput d) ∈
          definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
            definition73FixedBottomPrintedStrictStratum hpath presentations bottom then
        test (coordinates.symm 0)
      else 0 := by
  letI : MeasurableSingletonClass (PhasePoint d) := by infer_instance
  letI : MeasurableSingletonClass (Definition73LocalPhaseTimeOutput d) := by infer_instance
  letI : MeasurableSingletonClass (M.Atom → Definition73LocalPhaseTimeOutput d) := by
    infer_instance
  dsimp only
  rw [definition73FixedBottomResidualDiracMeasure_eq_if_literal_zero_mem_image
    schedule hpath presentations epsilon bottom]
  split_ifs <;> simp only [integral_dirac, integral_zero_measure]

end

end Boltzmann.Molecule
