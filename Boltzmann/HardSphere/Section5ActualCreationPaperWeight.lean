module

public import Boltzmann.HardSphere.Section5CanonicalDeletionPaperTransport

/-!
# Actual chronological creation realizes the original complete source weight

The original input conull set works before arbitrary complete deletions.
In particular it works for the already chosen physical source boundary.
The original sign, selected interactions, and AL(F) are all retained.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- The total actual three-factor weight is one for ANY complete deletion
of the constructed target, on ONE input conull set before all constructions,
deletions and indexings. No target-dependent exceptional set is introduced. -/
theorem ae_actualCreation_paperWeight_eq_one
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
          ActualMoleculeWitness hd positive Lambda Gamma tau.1
            ((definition55CanonicalIndexedComponentFamily base).component index) initial)
        (G : Finset (Definition510PossibleOverlap base))
        (created : ActualChronologicalCreation base hd positive Lambda Gamma tau initial witnesses G)
        (deletion : AllODeletedCMolecule created.target.data)
        (indexing : Definition57ExactPaperOAtomIndexing created.oneLayer),
        (∀ overlap ∈ G, PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial) →
          paperWeight created.oneLayer
            (definition57ExactCanonicalCarrierBoundary_of_labels created.oneLayer deletion
              (definition510CreationTrace_labelBounds created.oneLayer created.trace)
              (definition510CreationTrace_labelInjective created.oneLayer created.trace))
            hd positive Lambda Gamma tau.1 initial indexing = 1 := by
  filter_upwards [ae_actualCreation_tracePaperRealizationWeight_eq_one base hd positive Lambda Gamma tau]
    with initial traceWeight
  intro witnesses G created deletion indexing interactions
  let bounds := definition510CreationTrace_labelBounds created.oneLayer created.trace
  let injective := definition510CreationTrace_labelInjective created.oneLayer created.trace
  let original := created.tracePaperTimeRealization indexing interactions
  let mapped := original.canonicalDeletionMap created.oneLayer created.trace.allODeletedCMolecule deletion
    bounds injective created.trace.target_labelSet_eq_full hd positive Lambda Gamma tau.1 initial
  have existsTimes := Nonempty.intro mapped
  rw [paperWeight, dite_eq_left existsTimes]
  let selected := Classical.choice existsTimes
  let back := selected.canonicalDeletionMap created.oneLayer deletion created.trace.allODeletedCMolecule
    bounds injective created.trace.target_labelSet_eq_full hd positive Lambda Gamma tau.1 initial
  have comparison := paperWeightAtRealization_canonicalDeletionMap created.oneLayer deletion
    created.trace.allODeletedCMolecule bounds injective created.trace.target_labelSet_eq_full
    hd positive Lambda Gamma tau.1 initial selected
  exact comparison.symm.trans (traceWeight witnesses G created indexing back)

/-- The created ORIGINAL physical source has exactly the complete original
Penrose forest weight. Its canonical deletion is the existing independently
chosen one; forest sign and every AL(F) factor are unchanged. -/
theorem ae_actualCreation_physicalSourceWeight_eq_forestWeight
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (base : Definition510Equation525PhysicalBase N ell parameters)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth) :
    let original := definition510Equation525PhysicalUnderlyingBase base
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount original)) →
          ActualMoleculeWitness hd positive parameters.Lambda parameters.Gamma tau.1
            ((definition55CanonicalIndexedComponentFamily original).component index) initial)
        (forest : Definition510SelectionForest original s_le_N parameters.Lambda)
        (created : ActualChronologicalCreation original hd positive parameters.Lambda parameters.Gamma
          tau initial witnesses forest.1),
        (∀ overlap ∈ forest.1, PossibleOverlapInteraction original hd positive
          parameters.Lambda parameters.Gamma tau.1 overlap initial) →
          physicalSourceWeight hd positive two tau.1 (created.physicalSource base forest) initial =
            actualPenroseForestWeight original hd positive parameters.Lambda parameters.Gamma
              tau s_le_N two forest initial := by
  dsimp only
  let original := definition510Equation525PhysicalUnderlyingBase base
  filter_upwards [ae_actualCreation_paperWeight_eq_one original hd positive parameters.Lambda parameters.Gamma tau]
    with initial paper
  intro witnesses forest created interactions
  let source := created.physicalSource base forest
  let target := definition510Equation525PhysicalForget source
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  have weight : paperWeight (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
      boundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma tau.1 initial
      (definition510PhysicalCreatedPaperOAtomIndexing two target) = 1 := by
    change paperWeight _ (definition510PhysicalCreatedCanonicalCarrierBoundary target).toExactBoundary
      _ _ _ _ _ _ _ = 1
    rw [definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels target
      (definition510CreationTrace_labelBounds created.oneLayer created.trace)]
    exact paper witnesses forest.1 created boundary.clusters.globalDeletion
      (definition510PhysicalCreatedPaperOAtomIndexing two target) interactions
  have components : actualCanonicalComponentIndicatorProduct original hd positive
      parameters.Lambda parameters.Gamma tau initial = 1 := by
    apply Finset.prod_eq_one
    intro index _
    exact ite_eq_left ⟨witnesses index⟩
  have selected : (∏ overlap ∈ forest.1, definition57PropositionIndicator
      (PossibleOverlapInteraction original hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial)) = 1 := by
    apply Finset.prod_eq_one
    intro overlap member
    exact (definition57PropositionIndicator_eq_one_iff _).mpr (interactions overlap member)
  change (-1 : ℝ) ^ forest.1.card *
      paperWeight (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target) boundary.toExactBoundary
        hd positive parameters.Lambda parameters.Gamma tau.1 initial
        (definition510PhysicalCreatedPaperOAtomIndexing two target) *
      allowedNoninteractionMultiplier original hd positive parameters.Lambda parameters.Gamma tau.1
        s_le_N two forest initial = _
  rw [weight, actualPenroseForestWeight, components, selected, mul_one, one_mul]

/-- Every nonzero ORIGINAL complete forest term constructs an original
physical source with exactly that weight, on one physical-input conull set
before all forests. The actual target, trace, chronology and regular state
are produced, not assumed as a realization premise. -/
theorem ae_nonzeroPenroseForest_representedByPhysicalSource
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (base : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth) :
    let original := definition510Equation525PhysicalUnderlyingBase base.1
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ forest : Definition510SelectionForest original s_le_N parameters.Lambda,
        actualPenroseForestWeight original hd positive parameters.Lambda parameters.Gamma
          tau s_le_N two forest initial ≠ 0 →
        ∃ (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount original)) →
            ActualMoleculeWitness hd positive parameters.Lambda parameters.Gamma tau.1
              ((definition55CanonicalIndexedComponentFamily original).component index) initial)
          (created : ActualChronologicalCreation original hd positive parameters.Lambda parameters.Gamma
            tau initial witnesses forest.1),
          physicalSourceWeight hd positive two tau.1 (created.physicalSource base.1 forest) initial =
            actualPenroseForestWeight original hd positive parameters.Lambda parameters.Gamma
              tau s_le_N two forest initial := by
  dsimp only
  filter_upwards [ae_nonzeroPenroseForest_actualCreation base hd positive tau s_le_N two,
    ae_actualCreation_physicalSourceWeight_eq_forestWeight base.1 hd positive two tau]
    with initial constructs weights
  intro forest supported
  obtain ⟨witnesses, ⟨created⟩⟩ := constructs forest supported
  exact ⟨witnesses, created, weights witnesses forest created
    (actualPenroseForestWeight_ne_zero_support _ hd positive tau s_le_N two forest supported).2⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
