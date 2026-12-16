module

public import Boltzmann.HardSphere.Section5SourcePieceOperatorMarginal
public import Boltzmann.HardSphere.Section5StructuralSpliceInputDensity
public import Boltzmann.Molecule.Equation593InitialInputShear

/-!
# The original Q input in the actual source-piece operator marginal

The density consists of the original birth factors at (k-1) tau, the
literal H0 factors at time zero, and the actual initial-link factor with
its SAME explicit boundary convention. The true structural birth bijection
and original T1 turn this input into the absolute Q of (3.13).

Applying the genuine operator marginal retains the original nonroot
carrier, epsilon prefactor and root configuration. This works for every
structural sequence, including the permitted exceptional terminal piece;
no regular-terminal condition or target realization record is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceUnsignedQIntegral
open Classical Boltzmann.Molecule MeasureTheory
open Section5SourcePieceOperatorComposition Section5SourcePieceOperatorMarginal Section5SpliceDensity
open scoped NNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The original (5.91) birth and H0 factors times the actual initial-link
factor, before T1 acts. All original piece carriers and times are explicit. -/
def sourcePieceUnsignedBirthInput
    (sequence : Section15StructuralSequence parameters ell H)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    {d : ℕ} (tau : PositiveLayerWidth) (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (boundary : (equation588CandidateMoleculeData sequence).incidence.Link → InitialLinkBoundaryConvention)
    (z : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) : ℝ :=
  let initialLine := ((sequence.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv
    (sequence.roots (equation588ZeroRootIndex ell)) (by
      rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
      exact sequence.previousRoot_subset_labelSet _)).symm
  initialLinkFactor (equation588CandidateMoleculeData_wellFormed sequence) labels boundary epsilon z *
    ((∏ piece : PositiveCumulantLayerIndex ell.1,
      ∏ line : {line : (sequence.pieces piece).1.data.incidence.Line //
        (sequence.pieces piece).1.labels line ∉ sequence.roots (equation587PreviousRootIndex piece)},
        |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
          (z (labels (equation588PieceLineToCandidateRaw sequence piece line.1)))|) *
    ∏ initial : {label : ℕ // label ∈ sequence.roots (equation588ZeroRootIndex ell)},
      |fA 0 (z (labels (equation588PieceLineToCandidateRaw sequence (equation588FirstPositiveLayer ell)
        (initialLine initial).1)))|)

/-- Original T1 changes exactly the original birth/H0/link input into
absolute Q from (3.13), preserving epsilon and the chosen link boundaries.
The structural birth bijection applies also to exceptional terminal pieces. -/
theorem sourcePieceUnsignedBirthInput_comp_initialShear
    (sequence : Section15StructuralSequence parameters ell H)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    {d : ℕ} (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon)
    (fA : ApproximateOneParticleDensity d)
    (boundary : (equation588CandidateMoleculeData sequence).incidence.Link → InitialLinkBoundaryConvention)
    (z : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    sourcePieceUnsignedBirthInput sequence labels tau epsilon fA boundary
        (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) z) =
      absoluteAssociatedInputQ (data := equation588CandidateMoleculeData sequence)
        (by exact Nat.le_refl 1) labels tau fA
        (AdmissibleInitialLinkFactor.ofBoundary (equation588CandidateMoleculeData_wellFormed sequence)
          labels epsilon boundary) z := by
  rw [absoluteAssociatedInputQ,
    associatedInputQ_ofBoundary_eq_equation593InitialShear (equation588CandidateMoleculeData_wellFormed sequence)
      rfl labels tau fA boundary epsilon z,
    abs_mul, abs_of_pos (initialLinkFactor_pos _ _ _ positive _), Finset.abs_prod]
  have reindexed := structuralSplice_inputDensity_product_eq sequence d tau fA
    (fun line => equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) z (labels line))
  exact congrArg (fun value => initialLinkFactor (equation588CandidateMoleculeData_wellFormed sequence)
    labels boundary epsilon (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) z) * value) reindexed.symm

/-- The actual unsigned source-piece product on the ORIGINAL (5.91)
birth/H0/link input has the same original epsilon-weighted nonroot integral
as the actual whole unsigned operator on absolute Q. ONE conull root set
works before ALL fA and boundary choices; real section integrability is
also equivalent. This is the original input/operator/integration consumer,
not a claim about every fixed root or about the remaining outer sums. -/
theorem ae_root_sourcePiece_unsigned_absoluteQ_integral
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let source := equation588CandidateMoleculeData sequence
    ∀ᵐ root : MoleculeRootConfiguration d source ∂volume,
      ∀ (fA : ApproximateOneParticleDensity d)
        (boundary : source.incidence.Link → InitialLinkBoundaryConvention),
      let input := sourcePieceUnsignedBirthInput sequence labels tau epsilon fA boundary
      let absoluteQ := absoluteAssociatedInputQ (data := source) (by exact Nat.le_refl 1) labels tau fA
        (AdmissibleInitialLinkFactor.ofBoundary (equation588CandidateMoleculeData_wellFormed sequence)
          labels epsilon boundary)
      (Integrable (fun nonroot : MoleculeNonrootConfiguration d source =>
        equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau input
          (assembleMoleculeConfiguration labels (root, nonroot))) ↔
        Integrable (fun nonroot : MoleculeNonrootConfiguration d source =>
          equation592WholeUnsignedOperator sequence globalDeleted labels hd positive tau absoluteQ
            (assembleMoleculeConfiguration labels (root, nonroot)))) ∧
      associatedIntegralEpsilonFactor d source epsilon *
        (∫ nonroot : MoleculeNonrootConfiguration d source,
          equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau input
            (assembleMoleculeConfiguration labels (root, nonroot))) =
        associatedIntegralEpsilonFactor d source epsilon *
          (∫ nonroot : MoleculeNonrootConfiguration d source,
            equation592WholeUnsignedOperator sequence globalDeleted labels hd positive tau absoluteQ
              (assembleMoleculeConfiguration labels (root, nonroot))) := by
  filter_upwards [ae_root_sourcePiece_unsigned_integral sequence globalDeleted deleted labels originalLabels hd positive tau]
    with root allDensities
  intro fA boundary
  have result := allDensities (sourcePieceUnsignedBirthInput sequence labels tau epsilon fA boundary)
  have inputEq : (fun initial => sourcePieceUnsignedBirthInput sequence labels tau epsilon fA boundary
      (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial)) =
      absoluteAssociatedInputQ (data := equation588CandidateMoleculeData sequence)
        (by exact Nat.le_refl 1) labels tau fA
        (AdmissibleInitialLinkFactor.ofBoundary (equation588CandidateMoleculeData_wellFormed sequence)
          labels epsilon boundary) := by
    funext initial
    exact sourcePieceUnsignedBirthInput_comp_initialShear sequence labels tau positive fA boundary initial
  rw [inputEq] at result
  exact result

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceUnsignedQIntegral
