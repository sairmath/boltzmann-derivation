module

public import Boltzmann.HardSphere.Equation588CanonicalCutSourceCoordinates
public import Boltzmann.HardSphere.Section5GeometricSourceAEPropagation

/-!
# Complete independent canonical-cut/source nested weights

This file transports only proved root and forest equalities. Each next
source step receives the entire preceding integral. Prior AE equality is
propagated by the original supported physical-query null-image theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation588CanonicalCutNestedWeight
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricCSourceWeight AllODeletionEndDecoration
open Section5GeometricSourceAEPropagation Equation588CanonicalCutSourceCoordinates
open scoped NNReal
noncomputable section

private def rootIndex {ell : ℕ} (n : ℕ) (bounded : n ≤ ell) : CumulantLayerIndex ell :=
  ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le n, bounded⟩⟩

private def castConfiguration {d : ℕ} {first second : Finset ℕ} (equal : first = second) :
    LabelConfiguration d first → LabelConfiguration d second :=
  cast (congrArg (LabelConfiguration d) equal)

private theorem forest_heq_of_labelPairs {first second : Finset ℕ} (same : first = second)
    (left : Equation571InitialForestSummand first) (right : Equation571InitialForestSummand second)
    (pairs : left.labelPairs = right.labelPairs) : HEq left right := by
  subst second
  have samePairs : left.pairs = right.pairs :=
    (Finset.image_injective (Sym2.map.injective Subtype.val_injective)) pairs
  cases left
  cases right
  cases samePairs
  rfl

private def transportBoundary {first second : Finset ℕ} (same : first = second)
    {left : Equation571InitialForestSummand first} {right : Equation571InitialForestSummand second}
    (forests : HEq left right) (boundary : left.Edge → InitialLinkBoundaryConvention) :
    right.Edge → InitialLinkBoundaryConvention := by
  subst second
  have equal := eq_of_heq forests
  subst right
  exact boundary

private theorem transportBoundary_heq {first second : Finset ℕ} (same : first = second)
    {left : Equation571InitialForestSummand first} {right : Equation571InitialForestSummand second}
    (forests : HEq left right) (boundary : left.Edge → InitialLinkBoundaryConvention) :
    HEq boundary (transportBoundary same forests boundary) := by
  subst second
  have equal := eq_of_heq forests
  subst right
  rfl

private theorem ae_step_freePhysicalIso {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso (freeMolecule source) (freeMolecule target))
    (first : AllODeletedCMolecule source.data) (second : AllODeletedCMolecule target.data)
    (previous Q : Finset ℕ)
    (sourceIncluded : previous ⊆ source.labels.labelSet)
    (targetIncluded : previous ⊆ target.labels.labelSet)
    (sourceRoots : source.labels.rootLabelSet source.data.layers = Q)
    (targetRoots : target.labels.rootLabelSet target.data.layers = Q)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ root : LabelConfiguration d Q ∂volume,
      ∀ (factor : PhasePoint d → ℝ) (prior : LabelConfiguration d previous → ℝ),
        Section5GeometricMixedSourceWeight.sourceStep source first previous Q sourceIncluded sourceRoots
          hd positive tau factor prior root =
        Section5GeometricMixedSourceWeight.sourceStep target second previous Q targetIncluded targetRoots
          hd positive tau factor prior root := by
  filter_upwards [Section5GeometricMixedSourceWeight.ae_sourceStep_physicalIso iso
    (freeDeleted first) (freeDeleted second) previous Q sourceIncluded targetIncluded sourceRoots targetRoots
    hd positive tau] with root good
  intro factor prior
  exact (congrFun (Section5GeometricMixedSourceWeight.sourceStep_freeMolecule source first previous Q
    sourceIncluded sourceRoots hd positive tau factor prior) root).symm.trans
      ((good factor prior).trans (congrFun (Section5GeometricMixedSourceWeight.sourceStep_freeMolecule
        target second previous Q targetIncluded targetRoots hd positive tau factor prior) root))

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private theorem ae_nested_freePhysicalIso
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (sameRoots : source.roots = target.roots)
    (iso : ∀ piece, PhysicalLabeledMoleculeIso
      (freeMolecule (source.pieces piece).1) (freeMolecule (target.pieces piece).1))
    (first : ∀ piece, AllODeletedCMolecule (source.pieces piece).1.data)
    (second : ∀ piece, AllODeletedCMolecule (target.pieces piece).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (sourceForest : Equation571InitialForestSummand (source.roots (equation588ZeroRootIndex ell)))
    (targetForest : Equation571InitialForestSummand (target.roots (equation588ZeroRootIndex ell)))
    (forests : HEq sourceForest targetForest)
    (sourceBoundary : sourceForest.Edge → InitialLinkBoundaryConvention)
    (targetBoundary : targetForest.Edge → InitialLinkBoundaryConvention)
    (boundaries : HEq sourceBoundary targetBoundary)
    (n : ℕ) (bounded : n ≤ ell.1) :
    (Section5GeometricMixedSourceWeight.iteratedSourceWeight target second hd positive tau fA targetForest
      targetBoundary false n bounded ∘ castConfiguration (congrFun sameRoots (rootIndex n bounded))) =ᵐ[volume]
    Section5GeometricMixedSourceWeight.iteratedSourceWeight source first hd positive tau fA sourceForest
      sourceBoundary false n bounded := by
  rcases source with ⟨sourceRoots, sourcePieces, sourceDescends, sourceTerminal⟩
  rcases target with ⟨targetRoots, targetPieces, targetDescends, targetTerminal⟩
  change sourceRoots = targetRoots at sameRoots
  cases sameRoots
  have forestEq := eq_of_heq forests
  subst targetForest
  have boundaryEq := eq_of_heq boundaries
  subst targetBoundary
  change Section5GeometricMixedSourceWeight.iteratedSourceWeight _ second hd positive tau fA sourceForest
      sourceBoundary false n bounded =ᵐ[volume]
    Section5GeometricMixedSourceWeight.iteratedSourceWeight _ first hd positive tau fA sourceForest
      sourceBoundary false n bounded
  induction n with
  | zero => exact Filter.EventuallyEq.rfl
  | succ n ih =>
      let piece : PositiveCumulantLayerIndex ell.1 := ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩
      let previous := sourceRoots (equation587PreviousRootIndex piece)
      let current := sourceRoots (equation587CurrentRootIndex piece)
      let firstPrior := Section5GeometricMixedSourceWeight.iteratedSourceWeight
        ⟨sourceRoots, sourcePieces, sourceDescends, sourceTerminal⟩ first hd positive tau fA sourceForest
        sourceBoundary false n (by omega)
      let secondPrior := Section5GeometricMixedSourceWeight.iteratedSourceWeight
        ⟨sourceRoots, targetPieces, targetDescends, targetTerminal⟩ second hd positive tau fA sourceForest
        sourceBoundary false n (by omega)
      have prior := ae_sourceStep_prior (targetPieces piece).1 (second piece) previous current
        (targetDescends piece).1 (definition57ExactFAtRoot_rootLabelSet_eq (targetPieces piece))
        hd positive tau secondPrior firstPrior (ih (by omega))
      have step := ae_step_freePhysicalIso (iso piece) (first piece) (second piece) previous current
        (sourceDescends piece).1 (targetDescends piece).1
        (definition57ExactFAtRoot_rootLabelSet_eq (sourcePieces piece))
        (definition57ExactFAtRoot_rootLabelSet_eq (targetPieces piece)) hd positive tau
      filter_upwards [prior, step] with root priorEq stepEq
      exact (priorEq (fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1))).trans
        (stepEq (fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)) firstPrior).symm

private theorem canonicalForest_heq
    (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    HEq input.2.1 (equation588LiteralSourceCanonicalCut input).2.1 :=
  forest_heq_of_labelPairs (congrFun (canonicalCut_roots input) (equation588ZeroRootIndex ell)).symm
    input.2.1 (equation588LiteralSourceCanonicalCut input).2.1
    (canonicalCut_forestLabelPairs input).symm

private def canonicalPieceIso
    (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    PhysicalLabeledMoleculeIso (freeMolecule (input.1.pieces piece).1)
      (freeMolecule ((equation588LiteralSourceCanonicalCut input).1.pieces piece).1) := by
  rw [equation588LiteralSourceCanonicalCut_piece]
  exact (Section5GeometricCSourceNaturality.freePhysicalIso input.1 piece input.2.2.1).symm

/-- The original root configuration on the canonical cut's PROVED equal
literal root carrier. Only subtype witnesses are transported; labels and
all phase coordinates are unchanged. -/
def canonicalRootConfiguration
    (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    {d : ℕ} (index : CumulantLayerIndex ell.1) :
    LabelConfiguration d (input.1.roots index) →
      LabelConfiguration d ((equation588LiteralSourceCanonicalCut input).1.roots index) :=
  castConfiguration (congrFun (canonicalCut_roots input) index).symm

/-- Carry the original per-edge boundary choice to the independent
canonical forest using its PROVED identical literal forest. No boundary
integrand equality or arbitrary new boundary choice is supplied. -/
def canonicalBoundary
    (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    (boundary : input.2.1.Edge → InitialLinkBoundaryConvention) :
    (equation588LiteralSourceCanonicalCut input).2.1.Edge → InitialLinkBoundaryConvention :=
  transportBoundary (congrFun (canonicalCut_roots input) (equation588ZeroRootIndex ell)).symm
    (canonicalForest_heq input) boundary

/-- The complete independently constructed canonical-cut and ORIGINAL
source nested weights agree AE at EVERY prefix on the same literal root
configuration. Both actual deletion families, the original initial L,
all fA factors, ordered prior integrals, nonroot volumes and epsilon powers
are retained. The supplied input's inherited-label kernel is used exactly;
no arbitrary source sequence is declared to satisfy it. This does not
remove different source classes or prove a weighted outer-fiber sum. -/
theorem ae_iteratedSourceWeight_canonicalCut
    (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    (sourceDeleted : ∀ piece, AllODeletedCMolecule (input.1.pieces piece).1.data)
    (cutDeleted : ∀ piece,
      AllODeletedCMolecule ((equation588LiteralSourceCanonicalCut input).1.pieces piece).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : input.2.1.Edge → InitialLinkBoundaryConvention)
    (n : ℕ) (bounded : n ≤ ell.1) :
    (Section5GeometricMixedSourceWeight.iteratedSourceWeight (equation588LiteralSourceCanonicalCut input).1
      cutDeleted hd positive tau fA (equation588LiteralSourceCanonicalCut input).2.1
      (canonicalBoundary input boundary) false n bounded ∘
        canonicalRootConfiguration input (rootIndex n bounded)) =ᵐ[volume]
      Section5GeometricMixedSourceWeight.iteratedSourceWeight input.1 sourceDeleted hd positive tau fA
        input.2.1 boundary false n bounded :=
  ae_nested_freePhysicalIso input.1 (equation588LiteralSourceCanonicalCut input).1
    (canonicalCut_roots input).symm (canonicalPieceIso input) sourceDeleted cutDeleted
    hd positive tau fA input.2.1 (equation588LiteralSourceCanonicalCut input).2.1
    (canonicalForest_heq input) boundary (canonicalBoundary input boundary)
    (transportBoundary_heq _ (canonicalForest_heq input) boundary) n bounded

end
end Boltzmann.HardSphere.Equation588CanonicalCutNestedWeight
