module

public import Boltzmann.HardSphere.Section5InitialGainErrorSource
public import Boltzmann.HardSphere.Section5InitialGainErrorPaperBound
public import Boltzmann.HardSphere.Section5StructuralSpliceInitialForestWeight
public import Boltzmann.HardSphere.Section5SourcePieceUnsignedQIntegral

/-!
# The same corrected zero input in the actual exceptional splice

Transport the original leaf edges to the first piece and then the whole.
The complete original H0 tensor, including its isolated vertices, is read
through the actual first-piece line map. Births exclude that complete H0.
The isolated gain is the one gain scalar of the actual decorated whole;
ordinary links retain their original boundary convention and distance.
This is a pointwise finite-product identity, before any history integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryInput
open Classical Boltzmann.Molecule
open Section5InitialGainRecursiveSource Section5InitialGainForestWeight
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainErrorPaperBound (prefixLayer)
open Section5InitialGainErrorSource
open Section15StructuralEngine Section5SpliceWeight Section5SourcePieceUnsignedQIntegral
open scoped NNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {N s : ℕ}
  (two : 2 ≤ ell.1)
  (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
    (parameters := parameters.definition57ParametersAt ell))
  (previous : Finset ℕ)
  (included : previous ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
  (choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) previous)

private abbrev S := errorSourceSequence two retained previous included choice
private abbrev prior := sequence (ell := prefixLayer two) (normalizedSections parameters) choice
private abbrev F := forest (ell := prefixLayer two) (normalizedSections parameters) choice
private abbrev whole := Section15StructuralEngine.equation588CandidateMoleculeData
  (S two retained previous included choice)
private abbrev firstMolecule :=
  ((S two retained previous included choice).pieces (equation588FirstPositiveLayer ell)).1

private theorem zero_roots :
    (S two retained previous included choice).roots (equation588ZeroRootIndex ell) =
      (prior two previous choice).roots (equation588ZeroRootIndex (prefixLayer two)) :=
  errorSourceSequence_roots two retained previous included choice (equation588ZeroRootIndex ell) (Nat.zero_le _)

private def zeroLabelEquiv :
    Equation571InitialVertex ((prior two previous choice).roots (equation588ZeroRootIndex (prefixLayer two))) ≃
      Equation571InitialVertex ((S two retained previous included choice).roots (equation588ZeroRootIndex ell)) :=
  Equiv.subtypeEquivRight (fun _ => by rw [zero_roots])

private def initialLine :=
  ((firstMolecule two retained previous included choice).labels.linesLabeledByEquiv
    ((S two retained previous included choice).roots (equation588ZeroRootIndex ell)) (by
      rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
      exact (S two retained previous included choice).previousRoot_subset_labelSet _)).symm

/-- Read every label of the original complete zero leaf in the actual
exceptional whole. Isolated labels are retained in the coordinate domain. -/
def errorSourceInitialConfiguration {d : ℕ}
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    LabelConfiguration d ((prior two previous choice).roots (equation588ZeroRootIndex (prefixLayer two))) :=
  fun label => z (Section15StructuralEngine.equation588PieceLineToCandidateRaw
    (S two retained previous included choice) (equation588FirstPositiveLayer ell)
    (initialLine two retained previous included choice (zeroLabelEquiv two retained previous included choice label)).1).val

variable (boundary : (F two previous choice).Edge → InitialLinkBoundaryConvention)

private def firstBoundary :
    (firstMolecule two retained previous included choice).data.incidence.Link → InitialLinkBoundaryConvention :=
  fun link => boundary ((F two previous choice).linkEdgeEquiv.symm
    (((F two previous choice).linkForest.linkEquivOfRealizes
      (firstMolecule two retained previous included choice)
      (errorSourceForest_realizes two retained previous included choice)).symm link))

/-- The unchanged original forest edge convention on the actual whole
links. The isolated gains introduce no extra ordinary link. -/
def errorSourceInitialBoundary :
    (whole two retained previous included choice).incidence.Link → InitialLinkBoundaryConvention :=
  fun link => firstBoundary two retained previous included choice boundary
    (Section15StructuralEngine.equation588CandidateRawLinkEquivFirstPieceLink
      (S two retained previous included choice) link)

variable {d : ℕ} {epsilon : ℝ}

private theorem linkFactor_read
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    initialLinkFactor
        (Section15StructuralEngine.equation588CandidateMoleculeData_wellFormed (S two retained previous included choice))
        Identity.equivFin (errorSourceInitialBoundary two retained previous included choice boundary) epsilon z =
      ∏ edge : (F two previous choice).Edge,
        initialLinkDistanceFactor (boundary edge) d epsilon
          (Section5Equation588.literalInitialForestDistance
            (errorSourceInitialConfiguration two retained previous included choice z) edge.1) := by
  let forest := F two previous choice
  let first := equation588FirstPositiveLayer ell
  let M := firstMolecule two retained previous included choice
  let realizes : forest.linkForest.Realizes M := errorSourceForest_realizes two retained previous included choice
  let lowest := (Section15StructuralEngine.equation588Piece_singleLayerAt
    (S two retained previous included choice) first).1
  let embed : Equation571InitialVertex forest.linkSupport →
      Equation571InitialVertex ((prior two previous choice).roots (equation588ZeroRootIndex (prefixLayer two))) :=
    fun label => ⟨label.1, (Finset.mem_sdiff.mp label.2).1⟩
  let phases : Equation571InitialVertex forest.linkSupport → PhasePoint d := fun label =>
    z (Section15StructuralEngine.equation588PieceLineToCandidateRaw
      (S two retained previous included choice) first
      (forest.linkForest.vertexEmbeddingOfRealizes M realizes lowest label).1).val
  have vertex (label : Equation571InitialVertex forest.linkSupport) :
      phases label = errorSourceInitialConfiguration two retained previous included choice z (embed label) := by
    have lines : (forest.linkForest.vertexEmbeddingOfRealizes M realizes lowest label).1 =
        (initialLine two retained previous included choice
          (zeroLabelEquiv two retained previous included choice (embed label))).1 := by
      apply M.labels.injective
      exact (forest.linkForest.vertexEmbeddingOfRealizes_label M realizes lowest label).trans
        (M.labels.linesLabeledByEquiv_symm_label _ _
          (zeroLabelEquiv two retained previous included choice (embed label))).symm
    exact congrArg (fun line : M.data.incidence.Line =>
      z (Section15StructuralEngine.equation588PieceLineToCandidateRaw
        (S two retained previous included choice) first line).val) lines
  have pairRead (edge : forest.Edge) : Sym2.map embed (forest.linkEdgeEquiv edge).1 = edge.1 := by
    apply Sym2.map.injective Subtype.val_injective
    rw [Sym2.map_map]
    exact forest.linkEdgeEquiv_labelPair edge
  have distanceRead (edge : forest.Edge) :
      Section5Equation588.literalInitialForestDistance phases (forest.linkEdgeEquiv edge).1 =
        Section5Equation588.literalInitialForestDistance
          (errorSourceInitialConfiguration two retained previous included choice z) edge.1 := by
    rw [← pairRead edge]
    have phaseRead : phases = fun label =>
        errorSourceInitialConfiguration two retained previous included choice z (embed label) := funext vertex
    rw [phaseRead]
    obtain ⟨⟨left, right⟩, read⟩ := Sym2.mk_surjective (forest.linkEdgeEquiv edge).1
    rw [← read]
    rfl
  refine (structuralSplice_initialLinkFactor_eq_firstPieceFactor (S two retained previous included choice)
    Identity.equivFin Identity.equivFin (firstBoundary two retained previous included choice boundary) epsilon z).trans ?_
  refine (Section5Equation588.initialLinkFactor_eq_literalInitialForestProduct
    forest.linkForest M realizes lowest Identity.equivFin (firstBoundary two retained previous included choice boundary)
    epsilon (fun label => z (Section15StructuralEngine.equation588FirstPieceLineToCandidateRaw
      (S two retained previous included choice) (Identity.equivFin.symm label)).val)).trans ?_
  change (∏ edge : forest.linkForest.Edge,
    initialLinkDistanceFactor
      (firstBoundary two retained previous included choice boundary (forest.linkForest.linkEquivOfRealizes M realizes edge))
      d epsilon (Section5Equation588.literalInitialForestDistance phases edge.1)) = _
  rw [← forest.linkEdgeEquiv.prod_comp]
  apply Finset.prod_congr rfl
  intro edge _
  have boundaryRead : firstBoundary two retained previous included choice boundary
      (forest.linkForest.linkEquivOfRealizes M realizes (forest.linkEdgeEquiv edge)) = boundary edge := by
    change boundary (forest.linkEdgeEquiv.symm
      ((forest.linkForest.linkEquivOfRealizes M realizes).symm
        (forest.linkForest.linkEquivOfRealizes M realizes (forest.linkEdgeEquiv edge)))) = boundary edge
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [boundaryRead, distanceRead]

/-- The actual complete H0 tensor and unchanged links, together with all
births outside each previous set, equal the original structural input
times exactly the one gain factor of the decorated exceptional whole. -/
theorem errorSourceInitialInput_eq (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    initialGainForestInput (F two previous choice) epsilon fA boundary
        (errorSourceInitialConfiguration two retained previous included choice z) *
      (∏ piece : PositiveCumulantLayerIndex ell.1,
        ∏ line : {line : ((S two retained previous included choice).pieces piece).1.data.incidence.Line //
          ((S two retained previous included choice).pieces piece).1.labels line ∉
            (S two retained previous included choice).roots (equation587PreviousRootIndex piece)},
          |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
            (z (Section15StructuralEngine.equation588PieceLineToCandidateRaw
              (S two retained previous included choice) piece line.1).val)|) =
      (decoratedErrorSource two retained previous included choice).gain.factor d epsilon *
        sourcePieceUnsignedBirthInput (S two retained previous included choice) Identity.equivFin tau epsilon fA
          (errorSourceInitialBoundary two retained previous included choice boundary) z := by
  have tensorRead :
      (∏ label : Equation571InitialVertex
          ((S two retained previous included choice).roots (equation588ZeroRootIndex ell)),
        |fA 0 (z (Section15StructuralEngine.equation588PieceLineToCandidateRaw
          (S two retained previous included choice) (equation588FirstPositiveLayer ell)
          (initialLine two retained previous included choice label).1).val)|) =
      ∏ label : Equation571InitialVertex
          ((prior two previous choice).roots (equation588ZeroRootIndex (prefixLayer two))),
        |fA 0 (errorSourceInitialConfiguration two retained previous included choice z label)| :=
    ((zeroLabelEquiv two retained previous included choice).prod_comp
      (fun label => |fA 0 (z (Section15StructuralEngine.equation588PieceLineToCandidateRaw
        (S two retained previous included choice) (equation588FirstPositiveLayer ell)
        (initialLine two retained previous included choice label).1).val)|)).symm
  rw [decoratedErrorSource_gain_factor]
  unfold sourcePieceUnsignedBirthInput
  let birthProduct : ℝ :=
    ∏ piece : PositiveCumulantLayerIndex ell.1,
      ∏ line : {line : ((S two retained previous included choice).pieces piece).1.data.incidence.Line //
        ((S two retained previous included choice).pieces piece).1.labels line ∉
          (S two retained previous included choice).roots (equation587PreviousRootIndex piece)},
        |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
          (z (Section15StructuralEngine.equation588PieceLineToCandidateRaw
            (S two retained previous included choice) piece line.1).val)|
  change initialGainForestInput (F two previous choice) epsilon fA boundary
      (errorSourceInitialConfiguration two retained previous included choice z) * birthProduct =
    initialLinkFarFactor d epsilon ^ (F two previous choice).gainSet.card *
      (initialLinkFactor _ Identity.equivFin
        (errorSourceInitialBoundary two retained previous included choice boundary) epsilon z *
        (birthProduct *
          ∏ label : Equation571InitialVertex
              ((S two retained previous included choice).roots (equation588ZeroRootIndex ell)),
            |fA 0 (z (Section15StructuralEngine.equation588PieceLineToCandidateRaw
              (S two retained previous included choice) (equation588FirstPositiveLayer ell)
              (initialLine two retained previous included choice label).1).val)|))
  rw [tensorRead, linkFactor_read]
  unfold initialGainForestInput initialGainForestWeight
  ring

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryInput
