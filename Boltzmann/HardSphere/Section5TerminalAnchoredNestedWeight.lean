module

public import Boltzmann.HardSphere.Section5TerminalAnchoredCoordinates
public import Boltzmann.HardSphere.Section5InitialForestRelabeling

/-!
# Complete original source weight under actual terminal anchoring

Every original regular sequence is covered, with no original label-kernel
assumption. The actual original forest, edgewise boundary conventions and
all previous integrals are transported along the proved boundary maps.
At the terminal original H the complete nested terms agree pointwise.
This does not identify original source classes or evaluate their fibers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5TerminalAnchoredNestedWeight
open Classical Boltzmann.Molecule
open Section5TerminalAnchoredRegularSequence Section5TerminalAnchoredSourceStep
open Section5TerminalAnchoredCoordinates Section5InitialForestRelabeling
open Section5GeometricCSourceWeight
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)

private abbrev firstPiece := equation588FirstPositiveLayer ell

private theorem initialLines :
    ((anchoredSequence sequence).pieces (firstPiece (ell := ell))).1.labels.linesLabeledBy
        ((anchoredSequence sequence).roots (equation588ZeroRootIndex ell)) =
      (sequence.pieces (firstPiece (ell := ell))).1.labels.linesLabeledBy
        (sequence.roots (equation588ZeroRootIndex ell)) := by
  change ((Section15StructuralSequence.ofRegular sequence).terminalAnchoredPiece _).labels.linesLabeledBy
    ((Section15StructuralSequence.ofRegular sequence).terminalAnchoredRoots
      (equation587PreviousRootIndex (firstPiece (ell := ell)))) = _
  rw [(Section15StructuralSequence.ofRegular sequence).terminalAnchoredRoots_previous]
  exact (Section15StructuralSequence.ofRegular sequence).terminalAnchoredPreviousLines _

/-- The actual old-to-new initial vertex map through the same first-piece
selected physical lines. No arbitrary enumeration is substituted. -/
def initialLabelEquiv :
    Equation571InitialVertex (sequence.roots (equation588ZeroRootIndex ell)) ≃
      Equation571InitialVertex ((anchoredSequence sequence).roots (equation588ZeroRootIndex ell)) :=
  Section5MarkedCoordinateRelabeling.previousLabelEquiv
    (sequence.pieces (firstPiece (ell := ell))).1
    ((anchoredSequence sequence).pieces (firstPiece (ell := ell))).1.labels
    (sequence.roots (equation588ZeroRootIndex ell))
    ((anchoredSequence sequence).roots (equation588ZeroRootIndex ell))
    (sequence.previousRoot_subset_labelSet (firstPiece (ell := ell)))
    ((anchoredSequence sequence).previousRoot_subset_labelSet (firstPiece (ell := ell)))
    (initialLines sequence)

/-- The actual renamed original forest on the newly named H0. -/
def initialForest
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell))) :
    Equation571InitialForestSummand ((anchoredSequence sequence).roots (equation588ZeroRootIndex ell)) :=
  relabelForest forest (initialLabelEquiv sequence)

/-- Each new forest edge carries its original supplied boundary convention. -/
def initialBoundary
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (boundary : forest.Edge → InitialLinkBoundaryConvention) :
    (initialForest sequence forest).Edge → InitialLinkBoundaryConvention :=
  relabelBoundary forest (initialLabelEquiv sequence) boundary

/-- Actual original forest realization implies the new forest realizes the
actual anchored first piece, including its complete unordered link pairs. -/
theorem initialForest_realizes
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (realizes : forest.Realizes (sequence.pieces (equation588FirstPositiveLayer ell)).1) :
    (initialForest sequence forest).Realizes
      ((anchoredSequence sequence).pieces (equation588FirstPositiveLayer ell)).1 :=
  relabelForest_realizes (sequence.pieces (firstPiece (ell := ell))).1
    ((anchoredSequence sequence).pieces (firstPiece (ell := ell))).1.labels
    (sequence.previousRoot_subset_labelSet (firstPiece (ell := ell)))
    ((anchoredSequence sequence).previousRoot_subset_labelSet (firstPiece (ell := ell)))
    (initialLines sequence) forest realizes

/-- The complete original H0 density tensor and all original forest edge
factors agree under the SAME boundary map used by the first marked input. -/
theorem initialForestInput_terminalAnchored
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    {d : ℕ} (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (phases : LabelConfiguration d ((anchoredSequence sequence).roots (equation588ZeroRootIndex ell))) :
    initialForestInput (initialForest sequence forest) epsilon fA (initialBoundary sequence forest boundary) phases =
      initialForestInput forest epsilon fA boundary
        (boundaryCoordinates sequence (equation588ZeroRootIndex ell) phases) := by
  change initialForestInput (initialForest sequence forest) epsilon fA _ phases =
    initialForestInput forest epsilon fA boundary
      (boundaryCoordinates sequence (equation587PreviousRootIndex (firstPiece (ell := ell))) phases)
  rw [boundaryCoordinates_previous]
  exact initialForestInput_relabel forest (initialLabelEquiv sequence) epsilon fA boundary phases

private def rootIndex (n : ℕ) (bounded : n ≤ ell.1) : CumulantLayerIndex ell.1 :=
  ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le n, bounded⟩⟩

/-- The complete original mixed nested source weight agrees pointwise at
EVERY prefix with its actual anchored evaluation. Each step feeds the whole
preceding integral into its own marked input. All original deletion data,
densities, nonroot volumes and epsilon factors are retained. -/
theorem iteratedSourceWeight_terminalAnchored
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (n : ℕ) (bounded : n ≤ ell.1) :
    Section5GeometricMixedSourceWeight.iteratedSourceWeight (anchoredSequence sequence) deleted
        hd positive tau fA (initialForest sequence forest) (initialBoundary sequence forest boundary) false n bounded =
      Section5GeometricMixedSourceWeight.iteratedSourceWeight sequence deleted hd positive tau fA
        forest boundary false n bounded ∘ boundaryCoordinates sequence (rootIndex n bounded) := by
  induction n with
  | zero =>
      funext phases
      exact initialForestInput_terminalAnchored sequence forest epsilon fA boundary phases
  | succ n ih =>
      let piece : PositiveCumulantLayerIndex ell.1 := ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩
      let prior := Section5GeometricMixedSourceWeight.iteratedSourceWeight sequence deleted hd positive tau fA
        forest boundary false n (by omega)
      let factor := fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
      funext phases
      simp only [Section5GeometricMixedSourceWeight.iteratedSourceWeight, Bool.false_eq_true, ite_false,
        Function.comp_apply]
      rw [ih (by omega)]
      change Section5GeometricMixedSourceWeight.sourceStep ((anchoredSequence sequence).pieces piece).1
        (deleted piece) _ _ _ _ hd positive tau factor
        (prior ∘ boundaryCoordinates sequence (equation587PreviousRootIndex piece)) phases =
          Section5GeometricMixedSourceWeight.sourceStep (sequence.pieces piece).1 (deleted piece)
            _ _ _ _ hd positive tau factor prior
            (boundaryCoordinates sequence (equation587CurrentRootIndex piece) phases)
      rw [boundaryCoordinates_previous, boundaryCoordinates_current]
      exact sourceStep_terminalAnchored sequence piece (deleted piece) hd positive tau factor prior phases

private def terminalConfiguration
    (source : Equation587ExactRegularRepresentativeSequence parameters ell H)
    {d : ℕ} (phases : LabelConfiguration d H) :
    LabelConfiguration d (source.roots (equation587TerminalRootIndex ell)) :=
  fun label => phases ⟨label.1,
    Eq.mp (congrArg (fun carrier : Finset ℕ => label.1 ∈ carrier) source.terminalRoot_eq) label.2⟩

/-- At the SAME original terminal H the complete original and anchored
nested evaluations agree pointwise. No original source kernel, class
identification, summation restriction or vanishing assumption is used. -/
theorem terminalSourceWeight_terminalAnchored
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (boundary : forest.Edge → InitialLinkBoundaryConvention) (phases : LabelConfiguration d H) :
    Section5GeometricMixedSourceWeight.iteratedSourceWeight (anchoredSequence sequence) deleted
        hd positive tau fA (initialForest sequence forest) (initialBoundary sequence forest boundary)
        false ell.1 le_rfl (terminalConfiguration (anchoredSequence sequence) phases) =
      Section5GeometricMixedSourceWeight.iteratedSourceWeight sequence deleted hd positive tau fA
        forest boundary false ell.1 le_rfl (terminalConfiguration sequence phases) := by
  rw [iteratedSourceWeight_terminalAnchored]
  change Section5GeometricMixedSourceWeight.iteratedSourceWeight sequence deleted hd positive tau fA
    forest boundary false ell.1 le_rfl
    (boundaryCoordinates sequence (equation587TerminalRootIndex ell)
      (terminalConfiguration (anchoredSequence sequence) phases)) = _
  exact congrArg (Section5GeometricMixedSourceWeight.iteratedSourceWeight sequence deleted hd positive tau fA
    forest boundary false ell.1 le_rfl) (boundaryCoordinates_terminal sequence phases)

end
end Boltzmann.HardSphere.Section5TerminalAnchoredNestedWeight
