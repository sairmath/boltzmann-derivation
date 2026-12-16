module

public import Boltzmann.HardSphere.Section5Equation588InitialForestWeight
public import Boltzmann.HardSphere.Section5Equation591NativeUnsignedQ

/-!
# Original literal-L and birth-density input in (5.87)

Source: (5.87), page 57, (5.91), page 58, and initial T1 in (5.93),
page 58, arXiv:2408.07818v3. The literal forest vertex and the H0 density
vertex are proved to be the SAME actual first-piece line before forming
the full source input. Its exact equality with genuine unsigned Q under
inverse T1 uses no arbitrary weight or supplied input-equality premise.
This does not assert the missing prescribed-flow composition or source
class sum identity on the unrestricted independently selected domain.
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
  (forest : Equation571InitialForestSummand (data.roots (equation588ZeroRootIndex ell)))
  (realizes : forest.Realizes (data.pieces (equation588FirstPositiveLayer ell)).1)

/-- The actual forest endpoint and the initial-density coordinate are
the same first-piece line, not merely equal after gluing. -/
theorem forestVertex_eq_initialBoundaryLine (vertex : Equation589InitialBoundaryLabel data) :
    (forest.vertexEmbeddingOfRealizes (data.pieces (equation588FirstPositiveLayer ell)).1
      realizes (equation588Piece_singleLayerAt data.toEquation587ExactRegularRepresentativeSequence
        (equation588FirstPositiveLayer ell)).1 vertex).1 =
      equation589InitialBoundaryLine data vertex := by
  apply (data.pieces (equation588FirstPositiveLayer ell)).1.labels.injective
  rw [forest.vertexEmbeddingOfRealizes_label, equation589InitialBoundaryLine_label]

/-- The literal forest product uses exactly the same H0 coordinates as
the H0 tensor in the original density product. -/
theorem candidateInitialLinkFactor_eq_initialBoundaryForestProduct {d : ℕ}
    (firstLabels : NormalizedLineLabeling
      (data.pieces (equation588FirstPositiveLayer ell)).1.data.incidence)
    (labels : NormalizedLineLabeling
      (equation588CandidateRawIncidence data.toEquation587ExactRegularRepresentativeSequence))
    (boundary : (data.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link →
      InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence
      data.toEquation587ExactRegularRepresentativeSequence).lineCount) :
    initialLinkFactor
        (equation588CandidateMoleculeData_wellFormed data.toEquation587ExactRegularRepresentativeSequence)
        labels (fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink
          data.toEquation587ExactRegularRepresentativeSequence link)) epsilon z =
      ∏ edge : forest.Edge,
        initialLinkDistanceFactor (boundary (forest.linkEquivOfRealizes
          (data.pieces (equation588FirstPositiveLayer ell)).1 realizes edge)) d epsilon
            (literalInitialForestDistance (fun vertex => z (labels
              (equation588FirstPieceLineToCandidateRaw data.toEquation587ExactRegularRepresentativeSequence
                (equation589InitialBoundaryLine data vertex)))) edge.1) := by
  rw [candidateInitialLinkFactor_eq_literalInitialForestProduct
    data.toEquation587ExactRegularRepresentativeSequence forest realizes firstLabels labels boundary epsilon z]
  simp only [forestVertex_eq_initialBoundaryLine]

/-- The complete literal input in (5.87): actual pair-distance forest
factor, actual retained-line densities, and actual H0 density tensor. -/
def literalSourceInput {d : ℕ} (tau : PositiveLayerWidth) (epsilon : ℝ)
    (fA : ApproximateOneParticleDensity d)
    (labels : NormalizedLineLabeling
      (equation588CandidateRawIncidence data.toEquation587ExactRegularRepresentativeSequence))
    (boundary : (data.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link →
      InitialLinkBoundaryConvention)
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence
      data.toEquation587ExactRegularRepresentativeSequence).lineCount) : ℝ :=
    (∏ edge : forest.Edge,
      initialLinkDistanceFactor (boundary (forest.linkEquivOfRealizes
        (data.pieces (equation588FirstPositiveLayer ell)).1 realizes edge)) d epsilon
          (literalInitialForestDistance (fun vertex => z (labels
            (equation588FirstPieceLineToCandidateRaw data.toEquation587ExactRegularRepresentativeSequence
              (equation589InitialBoundaryLine data vertex)))) edge.1)) *
      ((∏ piece : PositiveCumulantLayerIndex ell.1,
        ∏ line : {line : (data.pieces piece).1.data.incidence.Line //
          (data.pieces piece).1.labels line ∉ data.roots (equation587PreviousRootIndex piece)},
          |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
            (z (labels (equation588PieceLineToCandidateRaw
              data.toEquation587ExactRegularRepresentativeSequence piece line.1)))|) *
      ∏ initial : Equation589InitialBoundaryLabel data,
        |fA 0 (z (labels (equation588PieceLineToCandidateRaw
          data.toEquation587ExactRegularRepresentativeSequence (equation588FirstPositiveLayer ell)
          (equation589InitialBoundaryLine data initial))))|)

/-- The full actual (5.87) input is exactly the genuine unsigned Q after
inverse T1, including all pair factors, original times, fA and epsilon. -/
theorem absoluteInputQ_comp_initialShear_eq_literalSourceInput
    {d : ℕ} (tau : PositiveLayerWidth) (epsilon : ℝ) (epsilonPositive : 0 < epsilon)
    (fA : ApproximateOneParticleDensity d)
    (firstLabels : NormalizedLineLabeling
      (data.pieces (equation588FirstPositiveLayer ell)).1.data.incidence)
    (labels : NormalizedLineLabeling
      (equation588CandidateRawIncidence data.toEquation587ExactRegularRepresentativeSequence))
    (boundary : (data.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link →
      InitialLinkBoundaryConvention)
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence
      data.toEquation587ExactRegularRepresentativeSequence).lineCount) :
    absoluteAssociatedInputQ
      (data := equation588CandidateMoleculeData data.toEquation587ExactRegularRepresentativeSequence)
      (by exact Nat.le_refl 1) labels tau fA
      (AdmissibleInitialLinkFactor.ofBoundary
        (equation588CandidateMoleculeData_wellFormed data.toEquation587ExactRegularRepresentativeSequence)
        labels epsilon (fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink
          data.toEquation587ExactRegularRepresentativeSequence link)))
      ((equation593InitialShearMeasurableEquiv
        (data := equation588CandidateMoleculeData data.toEquation587ExactRegularRepresentativeSequence)
        labels (tau.1 : ℝ)).symm z) =
      literalSourceInput data forest realizes tau epsilon fA labels boundary z := by
  rw [absoluteInputQ_comp_initialShear_eq_nativeFactors data tau epsilon epsilonPositive fA,
    candidateInitialLinkFactor_eq_initialBoundaryForestProduct data forest realizes
      firstLabels labels boundary epsilon z]
  rfl

end
end Boltzmann.HardSphere.Section5Equation588
