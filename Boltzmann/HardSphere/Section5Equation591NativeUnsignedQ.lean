module

public import Boltzmann.HardSphere.Section5Equation591NativeInputFactors
public import Boltzmann.Molecule.Equation593InitialInputShear

/-!
# The actual unsigned Q input in (5.91), including the initial T1 shear

Source: (5.91)--(5.93), printed pages 58--59, and the original unsigned
input in (3.12)--(3.13), arXiv:2408.07818v3. Exact native birth readback
supplies the retained and H0 factors after undoing T1. The initial-link
factor is the original one, with its SAME explicit boundary convention.
No arbitrary weight, flow composition, all-point Alexander premise or
unrestricted Penrose naturality is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588
open Boltzmann.Molecule
open scoped BigOperators NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (data : Equation588ExactRegularPregluingData parameters ell H)

/-- The genuine unsigned associated input after the literal inverse T1
shear is exactly the original (5.91) density product and positive link
factor. Epsilon is positive as in the paper, and all times are NNReal. -/
theorem absoluteInputQ_comp_initialShear_eq_nativeFactors
    {d : ℕ} (tau : PositiveLayerWidth) (epsilon : ℝ) (epsilonPositive : 0 < epsilon)
    (fA : ApproximateOneParticleDensity d)
    (labels : NormalizedLineLabeling
      (equation588CandidateRawIncidence data.toEquation587ExactRegularRepresentativeSequence))
    (boundary : (equation588CandidateRawIncidence
      data.toEquation587ExactRegularRepresentativeSequence).Link → InitialLinkBoundaryConvention)
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence
      data.toEquation587ExactRegularRepresentativeSequence).lineCount) :
    absoluteAssociatedInputQ
      (data := equation588CandidateMoleculeData data.toEquation587ExactRegularRepresentativeSequence)
      (by exact Nat.le_refl 1) labels tau fA
      (AdmissibleInitialLinkFactor.ofBoundary
        (equation588CandidateMoleculeData_wellFormed data.toEquation587ExactRegularRepresentativeSequence)
        labels epsilon boundary)
      ((equation593InitialShearMeasurableEquiv
        (data := equation588CandidateMoleculeData data.toEquation587ExactRegularRepresentativeSequence)
        labels (tau.1 : ℝ)).symm z) =
    initialLinkFactor
      (equation588CandidateMoleculeData_wellFormed data.toEquation587ExactRegularRepresentativeSequence)
      labels boundary epsilon z *
      ((∏ piece : PositiveCumulantLayerIndex ell.1,
        ∏ line : {line : (data.pieces piece).1.data.incidence.Line //
          (data.pieces piece).1.labels line ∉ data.roots (equation587PreviousRootIndex piece)},
          |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
            (z (labels (equation588PieceLineToCandidateRaw
              data.toEquation587ExactRegularRepresentativeSequence piece line.1)))|) *
      ∏ initial : Equation589InitialBoundaryLabel data,
        |fA 0 (z (labels (equation588PieceLineToCandidateRaw
          data.toEquation587ExactRegularRepresentativeSequence (equation588FirstPositiveLayer ell)
          (equation589InitialBoundaryLine data initial))))|) := by
  rw [absoluteAssociatedInputQ,
    associatedInputQ_ofBoundary_comp_equation593InitialShear_symm
      (equation588CandidateMoleculeData_wellFormed data.toEquation587ExactRegularRepresentativeSequence)
      rfl labels tau fA boundary epsilon z,
    abs_mul, abs_of_pos (initialLinkFactor_pos _ _ _ epsilonPositive _), Finset.abs_prod]
  congr 1
  exact inputDensity_product_eq data d tau fA (fun line => z (labels line))

end
end Boltzmann.HardSphere.Section5Equation588
