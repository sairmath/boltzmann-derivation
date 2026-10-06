module

public import Boltzmann.HardSphere.Section5ActualFullSourcePaperSum
public import Boltzmann.HardSphere.Section5ActualEmptyMarkedClass
public import Boltzmann.HardSphere.Section5ActualNextCoherentCumulant

/-!
# The actual empty first-layer PAPER source

The original regular particle bound makes a first-layer representative at
empty roots genuinely empty. Its original PAPER operator, epsilon factor,
initial forest input and nonroot integral all equal one. An actual original
source is constructed, and positivity of the other sources gives the only
sum statement needed for startup: the full source sum is at least one.
No uniqueness of the complete source carrier or nonempty-root startup
estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualEmptyFirstSource
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalRecursiveRealization Section5FullSourcePaperHistory
open Section5ActualFullSourcePaperSum Section5GeometricCSourceWeight
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section

private theorem no_lines {caps : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactFAtRoot caps ell ∅) : IsEmpty M.1.data.incidence.Line := by
  have bound := definition57ExactFAtRoot_particleLineNumber_le M
  simp only [Finset.card_empty, zero_mul, Nat.le_zero,
    RawIncidence.particleLineNumber_eq_lineCount] at bound
  refine ⟨fun line => ?_⟩
  have range := line.val.isLt
  omega

private instance no_edges (M : LabeledMolecule) [IsEmpty M.data.incidence.Line] :
    IsEmpty M.data.incidence.Edge := ⟨fun edge => isEmptyElim (M.data.incidence.lineOfEdge edge)⟩

private instance no_atoms (M : LabeledMolecule) [IsEmpty M.data.incidence.Line] :
    IsEmpty M.data.incidence.Atom := by
  refine ⟨fun atom => ?_⟩
  have positive : 0 < (M.data.incidence.topPortsAt atom).card := by
    rw [M.wellFormed.atomsHaveTwoTopPorts atom]
    decide
  obtain ⟨port, _⟩ := Finset.card_pos.mp positive
  exact isEmptyElim (M.data.incidence.portEdge port)

private instance no_links (M : LabeledMolecule) [IsEmpty M.data.incidence.Line] :
    IsEmpty M.data.incidence.Link := by
  refine ⟨fun link => ?_⟩
  induction M.data.links.linkEnds link using Sym2.inductionOn with
  | _ first second => exact isEmptyElim first.1

private theorem no_line_full (M : LabeledMolecule) [IsEmpty M.data.incidence.Line] : M.data.IsFull :=
  Finset.eq_empty_of_isEmpty _

private theorem empty_paper {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    [IsEmpty M.molecule.data.incidence.Line]
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (index : Definition57ExactPaperOAtomIndexing M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    (initial : Configuration d M.molecule.data.incidence.lineCount) :
    canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma tau index initial = 1 := by
  letI : IsEmpty (Definition57ExactCluster M.molecule) := ⟨fun cluster => by
    induction cluster using Quotient.inductionOn with
    | _ edge => exact isEmptyElim edge⟩
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds
    M.molecule.labels.injective
  let physical := (canonicalProductCoordinates M bounds d).symm (initial, 0)
  unfold canonicalNativePaperWeight
  change clusterSupportIndicator M boundary hd positive Lambda Gamma tau.1 physical *
    definition57PropositionIndicator (paperOrderedContactEvent M boundary hd positive Lambda Gamma tau.1 index physical) = 1
  have contacts : paperOrderedContactEvent M boundary hd positive Lambda Gamma tau.1 index physical := by
    refine ⟨{
      interaction := fun atom => isEmptyElim atom
      overlapTime := fun atom => isEmptyElim atom
      actualPrecollision := fun atom => isEmptyElim atom }, ?_⟩
    intro atom
    exact isEmptyElim atom
  rw [(definition57PropositionIndicator_eq_one_iff _).mpr contacts]
  simp only [clusterSupportIndicator, Fintype.prod_empty, mul_one]

private theorem empty_step {d N ell : ℕ} {caps : Definition57Parameters} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot caps ell Q)
    [IsEmpty marked.molecule.1.data.incidence.Line]
    (deleted : AllODeletedCMolecule marked.molecule.1.data)
    (bounds : ∀ line, marked.molecule.1.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (factor : PhasePoint d → ℝ) (prior : Definition514MarkedLabelConfiguration d marked → ℝ)
    (prior_one : ∀ root, prior root = 1)
    (root : Definition514RootLabelConfiguration d Q) :
    (∫ nonroot, markedPaperStepKernel marked deleted bounds hd positive tau factor prior root nonroot) = 1 := by
  letI : IsEmpty (Fin marked.molecule.1.data.incidence.lineCount) :=
    ⟨fun particle => isEmptyElim
      (Identity.equivFin.symm particle : marked.molecule.1.data.incidence.Line)⟩
  letI : IsEmpty (definition514MarkedOneLayerMolecule marked).molecule.data.incidence.Line :=
    (inferInstance : IsEmpty marked.molecule.1.data.incidence.Line)
  letI : IsEmpty (NonrootLine marked.molecule.1.data.layers) := ⟨fun line => isEmptyElim line.1⟩
  letI (line : NonrootLine marked.molecule.1.data.layers) :
      IsProbabilityMeasure (volume : Measure (PhasePoint d)) := isEmptyElim line
  haveI : IsProbabilityMeasure (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)) :=
    inferInstance
  have scale : associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon = 1 := by
    have empty : marked.molecule.1.data.layers.nonrootLines = ∅ := Finset.eq_empty_of_isEmpty _
    simp only [associatedIntegralEpsilonFactor, associatedIntegralEpsilonExponent,
      LayerData.nonrootLineNumber, empty, Finset.card_empty, mul_zero, Nat.cast_zero, neg_zero, zpow_zero]
  have flow : (fun initial : Configuration d marked.molecule.1.data.incidence.lineCount =>
      geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1) = id :=
    funext (fun _ => Subsingleton.elim _ _)
  have input (initial : Configuration d marked.molecule.1.data.incidence.lineCount) :
      definition514MarkedEquation542Input d marked factor prior initial = 1 := by
    simp only [definition514MarkedEquation542Input, Fintype.prod_empty, one_mul, prior_one]
  have kernel (nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data) :
      markedPaperStepKernel marked deleted bounds hd positive tau factor prior root nonroot = 1 := by
    unfold markedPaperStepKernel
    rw [scale, one_mul, flow, phaseFiberSumReal_id,
      empty_paper (definition514MarkedOneLayerMolecule marked) deleted bounds _ hd positive caps.Lambda caps.Gamma tau,
      input, mul_one]
  simp only [kernel, integral_const, probReal_univ, one_smul]

private def firstLayer (parameters : Proposition325Parameters) (active : 1 ≤ parameters.L) :
    PositiveCumulantLayerIndex parameters.L := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, active⟩⟩

private abbrev FullFirstSource (parameters : Proposition325Parameters) (active : 1 ≤ parameters.L) :=
  {choice : SourceChoice (normalizedSections parameters) 1 ∅ //
    ∀ piece, ((sequence (ell := firstLayer parameters active) (normalizedSections parameters) choice).pieces piece).1.data.IsFull}

private def emptyForest (Q : Finset ℕ) (empty : Q = ∅) : Equation571InitialForestSummand Q := by
  letI : IsEmpty (Equation571InitialVertex Q) := ⟨fun label => by
    have member : (label.val : ℕ) ∈ (∅ : Finset ℕ) := by simpa only [empty] using label.2
    exact Finset.notMem_empty _ member⟩
  refine ⟨∅, ?_, fun vertex => isEmptyElim vertex⟩
  constructor
  · intro vertex
    exact isEmptyElim vertex
  · intro target
    rcases target with edge | component
    · exact (Finset.notMem_empty _ edge.2).elim
    · induction component using Quotient.inductionOn with
      | _ vertex => exact isEmptyElim vertex

variable (parameters : Proposition325Parameters) (active : 1 ≤ parameters.L)
  (two : 2 ≤ parameters.Lambda 1)

private def emptyClass : Definition511FAtRoot (layerCaps parameters 1) 1 ∅ :=
  definition511FAtRootClass (layerCaps parameters 1) 1 ∅
    (actualEmptyMarkedRepresentative (layerCaps parameters 1) (by omega) two).molecule

private abbrev selected := (normalizedSections parameters 1 ∅).choose (emptyClass parameters two)

private def emptyChoice : Choice (normalizedSections parameters 1 ∅) := by
  letI := no_lines (selected parameters two)
  exact ⟨emptyClass parameters two, ∅, fun line _ => isEmptyElim line⟩

private theorem emptyChoice_previous :
    (choiceLiteralEquiv (normalizedSections parameters 1 ∅) (emptyChoice parameters two)).2.1 = ∅ := by
  change Finset.image (selected parameters two).1.labels
    (∅ : Finset (selected parameters two).1.data.incidence.Line) = ∅
  exact Finset.image_empty (selected parameters two).1.labels

private def firstSource : SourceChoice (normalizedSections parameters) 1 ∅ := by
  let upper := emptyChoice parameters two
  let leaf := emptyForest _ (emptyChoice_previous parameters two)
  refine ⟨⟨upper, leaf⟩, ?_⟩
  change leaf.Realizes (selected parameters two).1
  letI := no_lines (selected parameters two)
  have links : (selected parameters two).1.data.incidence.linkFinset = ∅ := Finset.eq_empty_of_isEmpty _
  change Finset.image _ _ = Finset.image _ ∅
  simp only [links, Finset.image_empty]

private theorem first_piece (choice : SourceChoice (normalizedSections parameters) 1 ∅)
    (piece : PositiveCumulantLayerIndex 1) :
    ((sequence (ell := firstLayer parameters active) (normalizedSections parameters) choice).pieces piece).1 =
      ((normalizedSections parameters 1 ∅).choose choice.1.1.1).1 := by
  change (if lower : piece.1 ≤ 0 then _ else _) = _
  rw [dif_neg (by have bounds := Finset.mem_Icc.mp piece.2; omega)]

private theorem first_piece_no_lines (choice : SourceChoice (normalizedSections parameters) 1 ∅)
    (piece : PositiveCumulantLayerIndex 1) :
    IsEmpty ((sequence (ell := firstLayer parameters active) (normalizedSections parameters) choice).pieces piece).1.data.incidence.Line := by
  rw [first_piece parameters active choice piece]
  exact no_lines _

private def fullFirstSource : FullFirstSource parameters active :=
  ⟨firstSource parameters two, fun piece => by
    letI := first_piece_no_lines parameters active (firstSource parameters two) piece
    exact no_line_full _⟩

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)

private theorem first_initial_one (choice : FullFirstSource parameters active)
    (boundary : (forest (ell := firstLayer parameters active) (normalizedSections parameters) choice.1).Edge →
      InitialLinkBoundaryConvention)
    (previous : LabelConfiguration d
      ((sequence (ell := firstLayer parameters active) (normalizedSections parameters) choice.1).roots
        (equation588ZeroRootIndex (firstLayer parameters active)))) :
    initialForestInput (forest (ell := firstLayer parameters active) (normalizedSections parameters) choice.1)
      epsilon fA boundary previous = 1 := by
  let source := sequence (ell := firstLayer parameters active) (normalizedSections parameters) choice.1
  let piece : PositiveCumulantLayerIndex 1 := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
  letI : IsEmpty (source.pieces piece).1.data.incidence.Line :=
    first_piece_no_lines parameters active choice.1 piece
  have labels : (source.pieces piece).1.labels.labelSet = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro label member
    obtain ⟨line, _⟩ := ((source.pieces piece).1.labels.mem_labelSet label).mp member
    exact isEmptyElim line
  have zeroRoots : source.roots (equation588ZeroRootIndex (firstLayer parameters active)) = ∅ := by
    apply Finset.subset_empty.mp
    exact (source.previousRoot_subset_labelSet piece).trans (by rw [labels])
  letI : IsEmpty (Equation571InitialVertex
      (source.roots (equation588ZeroRootIndex (firstLayer parameters active)))) := ⟨fun label => by
    have member : (label.val : ℕ) ∈ (∅ : Finset ℕ) := by simpa only [zeroRoots] using label.2
    exact Finset.notMem_empty _ member⟩
  let leaf := forest (ell := firstLayer parameters active) (normalizedSections parameters) choice.1
  letI : IsEmpty leaf.Edge := ⟨fun edge => isEmptyElim
    (leaf.linkEquivOfRealizes (source.pieces piece).1
      (forest_realizes (ell := firstLayer parameters active) (normalizedSections parameters) choice.1) edge)⟩
  change initialForestInput leaf epsilon fA boundary previous = 1
  simp only [initialForestInput, Fintype.prod_empty, mul_one]

private theorem first_nested_one (choice : FullFirstSource parameters active)
    (positiveEmpty : ∀ label ∈ (∅ : Finset ℕ), 1 ≤ label)
    (boundary : (forest (ell := firstLayer parameters active) (normalizedSections parameters) choice.1).Edge →
      InitialLinkBoundaryConvention)
    (root : LabelConfiguration d
      ((sequence (ell := firstLayer parameters active) (normalizedSections parameters) choice.1).roots
        (equation587CurrentRootIndex (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ : PositiveCumulantLayerIndex 1)))) :
    paperNestedWeight (ell := firstLayer parameters active) choice.1 choice.2 positiveEmpty
      hd positive tau fA boundary 1 le_rfl root = 1 := by
  let piece : PositiveCumulantLayerIndex 1 := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
  unfold paperNestedWeight
  refine @empty_step d _ _ _ _ _ ?_ _ _ hd epsilon positive tau _ _ ?_ _
  · exact first_piece_no_lines parameters active choice.1 piece
  · intro previous
    change initialForestInput
      (forest (ell := firstLayer parameters active) (normalizedSections parameters) choice.1)
      epsilon fA boundary previous = 1
    exact first_initial_one parameters active (epsilon := epsilon) fA choice boundary previous

/-- Every original full first source at empty roots has its actual PAPER
weight equal to one. This evaluates its native operator and empty volume. -/
theorem fullSourcePaperValue_first_empty_eq_one (choice : FullFirstSource parameters active)
    (positiveEmpty : ∀ label ∈ (∅ : Finset ℕ), 1 ≤ label)
    (boundary : (forest (ell := firstLayer parameters active) (normalizedSections parameters) choice.1).Edge →
      InitialLinkBoundaryConvention)
    (root : LabelConfiguration d ∅) :
    fullSourcePaperValue (layer := firstLayer parameters active) choice positiveEmpty hd positive tau fA boundary root = 1 := by
  change paperNestedWeight (ell := firstLayer parameters active) choice.1 choice.2 positiveEmpty
    hd positive tau fA boundary 1 le_rfl _ = 1
  exact first_nested_one parameters active hd positive tau fA choice positiveEmpty boundary _

include two in
private theorem one_le_sum
    (boundaries : ∀ H0 (leaf : Equation571InitialForestSummand H0), leaf.Edge → InitialLinkBoundaryConvention)
    (root : LabelConfiguration d ∅) :
    1 ≤ fullSourcePaperSum parameters (firstLayer parameters active) hd positive tau fA boundaries
      ∅ (by simp) root := by
  letI : Finite (SourceChoice (normalizedSections parameters) 1 ∅) := sourceChoice_finite _ _ _
  letI : Fintype (FullFirstSource parameters active) := Fintype.ofFinite _
  let value := fun choice : FullFirstSource parameters active =>
    fullSourcePaperValue (layer := firstLayer parameters active) choice (by simp) hd positive tau fA
      (boundaries _ (forest (ell := firstLayer parameters active) (normalizedSections parameters) choice.1)) root
  have each (choice : FullFirstSource parameters active) : 0 ≤ value choice :=
    fullSourcePaperValue_nonnegative (layer := firstLayer parameters active) choice (by simp)
      hd positive tau fA
      (boundaries _ (forest (ell := firstLayer parameters active) (normalizedSections parameters) choice.1)) root
  have selectedOne : value (fullFirstSource parameters active two) = 1 :=
    fullSourcePaperValue_first_empty_eq_one parameters active hd positive tau fA
      (fullFirstSource parameters active two) (by simp) _ root
  change 1 ≤ ∑ choice : FullFirstSource parameters active, value choice
  rw [← selectedOne]
  exact Finset.single_le_sum (fun choice _ => each choice) (Finset.mem_univ _)

/-- The actual coherent first-layer cumulant satisfies the empty-root
PAPER startup bound. Only a genuine source of weight one and positivity of
the other sources are needed; nonempty-root startup is a separate case. -/
theorem actualFirstLayerCoherent_empty_le_fullSourcePaperSum
    (boundaries : ∀ H0 (leaf : Equation571InitialForestSummand H0), leaf.Edge → InitialLinkBoundaryConvention)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (root : LabelConfiguration d ∅) :
    |(actualNextLayerCoherentCumulant (parameters := layerCaps parameters 1) (ell := 1)
      two hd positive tau (fA 0) cumulant).coherent.value ∅ root| ≤
      fullSourcePaperSum parameters (firstLayer parameters active) hd positive tau fA boundaries
        ∅ (by simp) root := by
  rw [(actualNextLayerCoherentCumulant (parameters := layerCaps parameters 1) (ell := 1)
    two hd positive tau (fA 0) cumulant).empty_eq_one root, abs_one]
  exact one_le_sum parameters active two hd positive tau fA boundaries root

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualEmptyFirstSource
