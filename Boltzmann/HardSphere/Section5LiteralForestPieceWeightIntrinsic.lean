module

public import Boltzmann.HardSphere.Section5LiteralForestPieceWeightNaturality
public import Boltzmann.HardSphere.Section5StructuralSpliceAllOExistence

/-!
# Intrinsic representative naturality of the original piece-product weight

Only the actual piece deletions used in the original operators are given.
The genuine whole deletions required internally by the comparison are
constructed from those pieces through the proved structural splice theorem.
The original LiteralInitialForestIndex domain and true CoherentIso are
unchanged, and no Full or inherited-label hypothesis is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588
open Classical Boltzmann.Molecule MeasureTheory
open scoped NNReal ENNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The genuine native nonroot coordinate map, chosen from the proved
literal-owner construction. This geometric choice depends only on the
original sequence and dimension, not on epsilon, density or deletion. -/
def literalInitialForestNativeNonrootCoordinates
    (input : LiteralInitialForestIndex parameters ell H) (d : ℕ) :
    (∀ piece : PositiveCumulantLayerIndex ell.1,
      NonrootLine (input.pieces piece).1.data.layers → PhasePoint d) ≃ᵐ
        MoleculeNonrootConfiguration d (equation588CandidateMoleculeData input.toEquation587ExactRegularRepresentativeSequence) :=
  Classical.choose
    (Section15StructuralEngine.Section5SpliceMeasure.structuralSplice_nonrootVolume_epsilon_and_finalShear
      (Section15StructuralSequence.ofRegular input.toEquation587ExactRegularRepresentativeSequence) d 1 zero_lt_one)

/-- The chosen native map reads every original nonroot at its literal line
owner and preserves the complete original product Lebesgue volume. -/
theorem literalInitialForestNativeNonrootCoordinates_spec
    (input : LiteralInitialForestIndex parameters ell H) (d : ℕ) :
    (∀ z piece (line : NonrootLine (input.pieces piece).1.data.layers),
      ∃ target : NonrootLine (equation588CandidateMoleculeData input.toEquation587ExactRegularRepresentativeSequence).layers,
        target.1 = equation588PieceLineToCandidateRaw input.toEquation587ExactRegularRepresentativeSequence piece line.1 ∧
        literalInitialForestNativeNonrootCoordinates input d z target = z piece line) ∧
      MeasurePreserving (literalInitialForestNativeNonrootCoordinates input d) := by
  have spec := Classical.choose_spec
    (Section15StructuralEngine.Section5SpliceMeasure.structuralSplice_nonrootVolume_epsilon_and_finalShear
      (Section15StructuralSequence.ofRegular input.toEquation587ExactRegularRepresentativeSequence) d 1 zero_lt_one)
  exact ⟨spec.1, spec.2.1⟩

/-- The original literal-forest piece weight in its proved native nonroot
coordinates. It includes the full original piece product measure and epsilon
factor, and needs no auxiliary whole deletion or caller-chosen chart. -/
def literalInitialForestIntrinsicPieceWeight
    (input : LiteralInitialForestIndex parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (input.pieces piece).1.data)
    (originalLabels : ∀ piece, NormalizedLineLabeling (input.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : (input.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention)
    (root : LabelConfiguration d H) : ℝ≥0∞ :=
  literalInitialForestPieceUnsignedWeight input deleted originalLabels hd positive tau
    (literalInitialForestNativeNonrootCoordinates input d) fA boundary root

/-- Original piece-product naturality on the SAME H-root configuration,
without a supplied global deletion or nonroot coordinate map on either
representative. Complete whole deletions follow from the pieces' actual
chains; native coordinate maps and their true volumes are constructed.
Each side retains its own original forest and piece labels. The boundary
follows the actual inverse first-piece link map. ONE root conull set
precedes ALL density and boundary choices, including infinite weights. -/
theorem ae_literalInitialForestPieceUnsignedWeight_intrinsic_coherent
    (source target : LiteralInitialForestIndex parameters ell H)
    (iso : CoherentIso source.toEquation587ExactRegularRepresentativeSequence target.toEquation587ExactRegularRepresentativeSequence)
    (sourceDeleted : ∀ piece, AllODeletedCMolecule (source.pieces piece).1.data)
    (targetDeleted : ∀ piece, AllODeletedCMolecule (target.pieces piece).1.data)
    (sourceLabels : ∀ piece, NormalizedLineLabeling (source.pieces piece).1.data.incidence)
    (targetLabels : ∀ piece, NormalizedLineLabeling (target.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      ∀ (fA : ApproximateOneParticleDensity d)
        (boundary : (source.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention),
      literalInitialForestIntrinsicPieceWeight source sourceDeleted sourceLabels hd positive tau fA boundary root =
        literalInitialForestIntrinsicPieceWeight target targetDeleted targetLabels hd positive tau fA
          (fun link => boundary ((iso.pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.linkEquiv.symm link)) root := by
  let first := Classical.choice
    (Section15StructuralEngine.structuralSplice_allODeletedCMolecule_nonempty
      (Section15StructuralSequence.ofRegular source.toEquation587ExactRegularRepresentativeSequence) sourceDeleted)
  let second := Classical.choice
    (Section15StructuralEngine.structuralSplice_allODeletedCMolecule_nonempty
      (Section15StructuralSequence.ofRegular target.toEquation587ExactRegularRepresentativeSequence) targetDeleted)
  exact ae_literalInitialForestPieceUnsignedWeight_coherent source target iso first second
    sourceDeleted targetDeleted sourceLabels targetLabels hd positive tau
    (literalInitialForestNativeNonrootCoordinates source d) (literalInitialForestNativeNonrootCoordinates target d)
    (literalInitialForestNativeNonrootCoordinates_spec source d).2
    (literalInitialForestNativeNonrootCoordinates_spec target d).2

end
end Boltzmann.HardSphere.Section5Equation588
