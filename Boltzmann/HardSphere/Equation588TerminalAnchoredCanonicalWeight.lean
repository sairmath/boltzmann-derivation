module

public import Boltzmann.HardSphere.Section5TerminalAnchoredNestedWeight
public import Boltzmann.HardSphere.Equation588CanonicalCutNestedWeight

/-!
# Canonical-cut nested weights for arbitrary original regular sources

Construct a genuine literal-forest input from terminal anchoring and use
the already-proved independent canonical-cut comparison. The original
source is not required to have either label kernel. Its literal forest and
terminal cap remain the original source conditions. This extends the
termwise comparison, without changing or evaluating the outer source sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation588TerminalAnchoredCanonicalWeight
open Classical Boltzmann.Molecule MeasureTheory
open Section5TerminalAnchoredRegularSequence Section5TerminalAnchoredCoordinates
open Section5TerminalAnchoredNestedWeight
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)

/-- A real admissible literal-forest input, with the new kernel and forest
realization DERIVED from the original source. The cap is the original H cap. -/
def anchoredInput
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (terminalCap : H.card ≤ parameters.A ell.1)
    (realizes : forest.Realizes (sequence.pieces (equation588FirstPositiveLayer ell)).1) :
    Equation588LiteralForestRepresentativeInput parameters ell H :=
  ⟨anchoredSequence sequence, initialForest sequence forest,
    anchoredSequence_inheritedLabelKernel sequence, terminalCap,
    initialForest_realizes sequence forest realizes⟩

private def rootIndex (n : ℕ) (bounded : n ≤ ell.1) : CumulantLayerIndex ell.1 :=
  ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le n, bounded⟩⟩

/-- The independent canonical-cut and arbitrary ORIGINAL source complete
nested weights agree AE at every prefix in the actual anchored boundary
chart. The original source kernel is not a premise. This uses the accepted
canonical-cut comparison and the proved pointwise terminal-anchoring law. -/
theorem ae_iteratedSourceWeight_canonicalCut
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (terminalCap : H.card ≤ parameters.A ell.1)
    (realizes : forest.Realizes (sequence.pieces (equation588FirstPositiveLayer ell)).1)
    (sourceDeleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (cutDeleted : ∀ piece, AllODeletedCMolecule
      ((equation588LiteralSourceCanonicalCut (anchoredInput sequence forest terminalCap realizes)).1.pieces piece).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (n : ℕ) (bounded : n ≤ ell.1) :
    (Section5GeometricMixedSourceWeight.iteratedSourceWeight
        (equation588LiteralSourceCanonicalCut (anchoredInput sequence forest terminalCap realizes)).1
        cutDeleted hd positive tau fA
        (equation588LiteralSourceCanonicalCut (anchoredInput sequence forest terminalCap realizes)).2.1
        (Equation588CanonicalCutNestedWeight.canonicalBoundary (anchoredInput sequence forest terminalCap realizes)
          (initialBoundary sequence forest boundary)) false n bounded ∘
      Equation588CanonicalCutNestedWeight.canonicalRootConfiguration
        (anchoredInput sequence forest terminalCap realizes) (rootIndex n bounded)) =ᵐ[volume]
      (Section5GeometricMixedSourceWeight.iteratedSourceWeight sequence sourceDeleted hd positive tau fA
        forest boundary false n bounded ∘ boundaryCoordinates sequence (rootIndex n bounded)) := by
  have canonical := Equation588CanonicalCutNestedWeight.ae_iteratedSourceWeight_canonicalCut
    (anchoredInput sequence forest terminalCap realizes) sourceDeleted cutDeleted hd positive tau fA
    (initialBoundary sequence forest boundary) n bounded
  have anchored := iteratedSourceWeight_terminalAnchored sequence sourceDeleted hd positive tau fA
    forest boundary n bounded
  exact canonical.trans (Filter.Eventually.of_forall (congrFun anchored))

private def equalCarrierCoordinates {first second : Finset ℕ} (same : first = second)
    {d : ℕ} (phases : LabelConfiguration d second) : LabelConfiguration d first :=
  fun label => phases ⟨label.1, Eq.mp (congrArg (fun carrier : Finset ℕ => label.1 ∈ carrier) same) label.2⟩

private theorem equalCarrierCoordinates_preserving {first second : Finset ℕ} (same : first = second)
    (d : ℕ) : MeasurePreserving (equalCarrierCoordinates same (d := d)) volume volume := by
  subst second
  exact MeasurePreserving.id _

/-- Read the SAME original H configuration at a sequence's terminal root
carrier; only subtype witnesses change, with all physical labels fixed. -/
def terminalConfiguration {d : ℕ} (phases : LabelConfiguration d H) :
    LabelConfiguration d (sequence.roots (equation587TerminalRootIndex ell)) :=
  equalCarrierCoordinates sequence.terminalRoot_eq phases

/-- The independent canonical terminal configuration, on the original H,
uses only the proved terminal and canonical root equalities. -/
def canonicalTerminalConfiguration
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (terminalCap : H.card ≤ parameters.A ell.1)
    (realizes : forest.Realizes (sequence.pieces (equation588FirstPositiveLayer ell)).1)
    {d : ℕ} (phases : LabelConfiguration d H) :
    LabelConfiguration d
      ((equation588LiteralSourceCanonicalCut (anchoredInput sequence forest terminalCap realizes)).1.roots
        (equation587TerminalRootIndex ell)) :=
  Equation588CanonicalCutNestedWeight.canonicalRootConfiguration
    (anchoredInput sequence forest terminalCap realizes) (equation587TerminalRootIndex ell)
      (terminalConfiguration (anchoredSequence sequence) phases)

/-- Independent canonical-cut and arbitrary original source terminal
weights agree on the ORIGINAL H product volume. The conull set is for the
supplied complete nested inputs. Neither a source-class bijection nor a
fiber coefficient, integrability, or nonzero contribution is inferred. -/
theorem ae_terminalSourceWeight_canonicalCut
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (terminalCap : H.card ≤ parameters.A ell.1)
    (realizes : forest.Realizes (sequence.pieces (equation588FirstPositiveLayer ell)).1)
    (sourceDeleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (cutDeleted : ∀ piece, AllODeletedCMolecule
      ((equation588LiteralSourceCanonicalCut (anchoredInput sequence forest terminalCap realizes)).1.pieces piece).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (boundary : forest.Edge → InitialLinkBoundaryConvention) :
    ∀ᵐ phases : LabelConfiguration d H ∂volume,
      Section5GeometricMixedSourceWeight.iteratedSourceWeight
        (equation588LiteralSourceCanonicalCut (anchoredInput sequence forest terminalCap realizes)).1
        cutDeleted hd positive tau fA
        (equation588LiteralSourceCanonicalCut (anchoredInput sequence forest terminalCap realizes)).2.1
        (Equation588CanonicalCutNestedWeight.canonicalBoundary (anchoredInput sequence forest terminalCap realizes)
          (initialBoundary sequence forest boundary)) false ell.1 le_rfl
        (canonicalTerminalConfiguration sequence forest terminalCap realizes phases) =
      Section5GeometricMixedSourceWeight.iteratedSourceWeight sequence sourceDeleted hd positive tau fA
        forest boundary false ell.1 le_rfl (terminalConfiguration sequence phases) := by
  have prefixComparison := ae_iteratedSourceWeight_canonicalCut sequence forest terminalCap realizes
    sourceDeleted cutDeleted hd positive tau fA boundary ell.1 le_rfl
  have lifted := (equalCarrierCoordinates_preserving (anchoredSequence sequence).terminalRoot_eq d).quasiMeasurePreserving.ae
    prefixComparison
  filter_upwards [lifted] with phases equal
  exact equal.trans (congrArg (Section5GeometricMixedSourceWeight.iteratedSourceWeight sequence sourceDeleted
    hd positive tau fA forest boundary false ell.1 le_rfl) (boundaryCoordinates_terminal sequence phases))

end
end Boltzmann.HardSphere.Equation588TerminalAnchoredCanonicalWeight
