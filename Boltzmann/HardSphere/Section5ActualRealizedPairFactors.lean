module

public import Boltzmann.HardSphere.Section5RetainedActualPenroseOperator
public import Boltzmann.HardSphere.Section5ActualSourceErrorOperator
public import Boltzmann.HardSphere.Section5ActualFullPairExpansion

/-!
# Actual regular and error factors on the original paper-root pair image

Use the existing coefficient-one pair equivalence and the existing source
split. Its canonical retained molecule has the paper root set and is
physically isomorphic to its printed retained coordinate. Regular terms
factor through the actual retained Penrose operator; all error terms obey
the actual unsigned retained bound. The realized image is kept explicit.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (two : 2 ≤ parameters.Lambda)

abbrev ActualFullRealizedPair :=
  {pair : Definition510Equation526PhysicalPaperRootRealizedPairClass N ell s parameters s_le_N two //
    physicalPairClassIsFull pair.1}

/-- Canonical actual restriction above the pair's unique original created class. -/
def actualRealizedPairSplit (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :=
  canonicalSourceSplit (definition510Equation526PhysicalSelectedSplit two ((fullCreatedPaperPairEquiv two).symm pair).1)

theorem actualRealizedPairSplit_createdProjection (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    definition510Equation526PhysicalSplitCreatedProjection (actualRealizedPairSplit two pair) =
      ((fullCreatedPaperPairEquiv two).symm pair).1 :=
  definition510Equation526PhysicalSelectedSplit_createdProjection two _

/-- The chosen original source has exactly the paper's external root set. -/
theorem actualRealizedPairSplit_hasPaperRoots (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    Definition510Equation525PhysicalSourceHasPaperRoots (actualRealizedPairSplit two pair).source := by
  have roots := ((fullCreatedPaperPairEquiv two).symm pair).2.2
  rw [← actualRealizedPairSplit_createdProjection two pair] at roots
  change (actualRealizedPairSplit two pair).source.2.2.1.labels.rootLabelSet
    (actualRealizedPairSplit two pair).source.2.2.1.data.layers = Finset.Icc 1 s at roots
  exact (actualRealizedPairSplit two pair).trace.target_rootLabelSet_eq_base.symm.trans roots

/-- Its retained raw restriction and printed external-root coordinate
are fully physically isomorphic, preserving every original particle label. -/
def actualRealizedPairRetainedPhysicalIso (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule
      (actualRealizedPairSplit two pair).realization.retainedWithExternalRoots :=
  (actualRealizedPairSplit two pair).realization.retainedPhysicalIsoRetainedWithExternalRoots
    (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots _
      (actualRealizedPairSplit_hasPaperRoots two pair))

/-- The regular case of the actual original selection forest. -/
def actualRealizedPairIsRegular (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) : Prop :=
  (definition510RootedTruncatedPenroseData (retainedBaseOriginal (actualRealizedPairSplit two pair)) s_le_N).AllRootComponentsSmall
    parameters.Lambda (actualRealizedPairSplit two pair).source.2.1.1

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The complete original discarded C-block, before summing discarded molecules. -/
def actualRealizedPairDiscardedOperator (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  let split := actualRealizedPairSplit two pair
  phaseFiberSumReal (sourceDiscardedGeometricFlow hd positive tau split.source tau.1)
    (fun initial => sourceDiscardedForestFactor hd positive tau split.source initial * density initial) output

/-- Exact identification with the existing actual complete pair operator. -/
theorem ae_actualRealizedPairOperator_eq_source
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalFullRealizedPairOperator hd positive two tau pair density output =
          physicalSourceClassOperator hd positive two tau
            (definition510Equation525PhysicalExtensionalSourceClass (actualRealizedPairSplit two pair).source)
            density output := by
  filter_upwards [ae_physicalClassOperators_source_created (N := N) (ell := ell) (s_le_N := s_le_N)
    hd positive two tau] with output read
  intro density
  rw [read]
  have projection := actualRealizedPairSplit_createdProjection two pair
  exact congrArg (fun cls => physicalCreatedClassOperator hd positive two tau cls density output) projection.symm

/-- Every regular original pair term factors using its own actual retained
geometry, full paper weight and completely recomputed AL-prime. -/
theorem ae_actualRealizedPairOperator_eq_retained_comp_discarded
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (regular : actualRealizedPairIsRegular two pair) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalFullRealizedPairOperator hd positive two tau pair density output =
          retainedActualPenroseOperator hd positive tau (actualRealizedPairSplit two pair) regular
            (actualRealizedPairDiscardedOperator two hd positive tau pair density) output := by
  filter_upwards [ae_actualRealizedPairOperator_eq_source two hd positive tau pair,
    ae_physicalSourceClassOperator_eq_actualRetained_comp_discarded hd positive tau
      (actualRealizedPairSplit two pair) regular] with output source factor
  intro density
  exact (source density).trans (factor density)

/-- Error domination on the actual original pair operator, keeping full
chronological retained support and the complete discarded C-block. -/
theorem ae_actualRealizedPairOperator_abs_le_retained_comp_discarded
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        |physicalFullRealizedPairOperator hd positive two tau pair density output| ≤
          retainedCanonicalUnsignedOperator hd positive tau (actualRealizedPairSplit two pair)
            (actualRealizedPairDiscardedOperator two hd positive tau pair (fun initial => |density initial|)) output := by
  filter_upwards [ae_actualRealizedPairOperator_eq_source two hd positive tau pair,
    ae_physicalSourceClassOperator_abs_le_actualRetained_comp_discarded hd positive tau
      (actualRealizedPairSplit two pair)] with output source bound
  intro density
  rw [source density]
  exact bound density

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
