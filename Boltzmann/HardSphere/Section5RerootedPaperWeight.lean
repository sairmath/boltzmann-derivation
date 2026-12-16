module

public import Boltzmann.HardSphere.Section5RerootedPaperRealization
public import Boltzmann.HardSphere.Section5CanonicalDeletionPaperTransport

/-!
# Complete actual paper weights under deletion choice and fixed rerooting

The existing AE uniqueness of paper contact times identifies the total
weight with every actual realization. Apply the exact time-preserving maps
already constructed, retaining all three factors and the original order.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- The total three-factor paper weight is AE independent of the complete
deletion used for canonical reconstruction, on the same physical input. -/
theorem ae_canonicalDeletion_paperWeight_eq
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (firstDeletion secondDeletion : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (injective : Function.Injective M.molecule.labels)
    (fullLabels : M.molecule.labels.labelSet = Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (indexing : Definition57ExactPaperOAtomIndexing M) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paperWeight M (definition57ExactCanonicalCarrierBoundary_of_labels M firstDeletion bounds injective)
          hd positive Lambda Gamma tau initial indexing =
        paperWeight M (definition57ExactCanonicalCarrierBoundary_of_labels M secondDeletion bounds injective)
          hd positive Lambda Gamma tau initial indexing := by
  let first := definition57ExactCanonicalCarrierBoundary_of_labels M firstDeletion bounds injective
  let second := definition57ExactCanonicalCarrierBoundary_of_labels M secondDeletion bounds injective
  filter_upwards [ae_paperWeight_eq_atRealization M first hd positive Lambda Gamma tau indexing,
    ae_paperWeight_eq_atRealization M second hd positive Lambda Gamma tau indexing] with initial firstRead secondRead
  by_cases existsTimes : Nonempty (PaperOverlapTimeRealization M first hd positive Lambda Gamma tau initial indexing)
  · obtain ⟨times⟩ := existsTimes
    rw [firstRead times, secondRead (times.canonicalDeletionMap M firstDeletion secondDeletion bounds injective
      fullLabels hd positive Lambda Gamma tau initial)]
    exact (paperWeightAtRealization_canonicalDeletionMap M firstDeletion secondDeletion bounds injective
      fullLabels hd positive Lambda Gamma tau initial times).symm
  · have noSecond : ¬ Nonempty (PaperOverlapTimeRealization M second hd positive Lambda Gamma tau initial indexing) := by
      rintro ⟨times⟩
      exact existsTimes ⟨times.canonicalDeletionMap M secondDeletion firstDeletion bounds injective
        fullLabels hd positive Lambda Gamma tau initial⟩
    have firstZero : paperWeight M first hd positive Lambda Gamma tau initial indexing = 0 :=
      dite_eq_right existsTimes
    have secondZero : paperWeight M second hd positive Lambda Gamma tau initial indexing = 0 :=
      dite_eq_right noSecond
    exact firstZero.trans secondZero.symm

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (M : Definition57OneLayerMolecule ell)
  {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
  (trace : Definition510CreationTrace base G schedule M.molecule) (roots : Finset ℕ)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
  (tau : PositiveLayerWidth)

/-- The original full three-factor weight is unchanged at the transported
time realization: both pair products are one and every O time is retained. -/
theorem paperWeightAtRealization_rerootTrace
    {initial : Definition51FullConfiguration d N}
    {firstIndex : Definition57ExactPaperOAtomIndexing M}
    (secondIndex : Definition57ExactPaperOAtomIndexing (oneLayerReroot M roots))
    (times : PaperOverlapTimeRealization M (definition510CreationTrace_carrierBoundary M trace)
      hd positive Lambda Gamma tau.1 initial firstIndex) :
    paperWeightAtRealization (oneLayerReroot M roots)
        (definition510CreationTrace_carrierBoundary (oneLayerReroot M roots) (trace.reroot roots))
        hd positive Lambda Gamma tau.1
        (times.rerootTrace base M trace roots hd positive Lambda Gamma tau.1 initial secondIndex) =
      paperWeightAtRealization M (definition510CreationTrace_carrierBoundary M trace)
        hd positive Lambda Gamma tau.1 times := by
  let mapped := times.rerootTrace base M trace roots hd positive Lambda Gamma tau.1 initial secondIndex
  have firstPairs : (∏ pair, definition57PropositionIndicator
      (JoinedPairInteractionEvent M (definition510CreationTrace_carrierBoundary M trace)
        hd positive Lambda Gamma tau.1 initial pair)) = 1 := by
    apply Finset.prod_eq_one
    intro pair _
    exact (definition57PropositionIndicator_eq_one_iff _).mpr (times.pairEvent pair)
  have secondPairs : (∏ pair, definition57PropositionIndicator
      (JoinedPairInteractionEvent (oneLayerReroot M roots)
        (definition510CreationTrace_carrierBoundary (oneLayerReroot M roots) (trace.reroot roots))
        hd positive Lambda Gamma tau.1 initial pair)) = 1 := by
    apply Finset.prod_eq_one
    intro pair _
    exact (definition57PropositionIndicator_eq_one_iff _).mpr (mapped.pairEvent pair)
  unfold paperWeightAtRealization
  rw [firstPairs, secondPairs, creationTrace_reroot_clusterSupport base M trace roots hd positive Lambda Gamma initial tau]
  rfl

/-- Fixed rerooting preserves the actual total paper weight on one original
input conull set, for arbitrary genuine indexings on the two root markings. -/
theorem ae_creationTrace_reroot_paperWeight_eq
    (firstIndex : Definition57ExactPaperOAtomIndexing M)
    (secondIndex : Definition57ExactPaperOAtomIndexing (oneLayerReroot M roots)) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paperWeight (oneLayerReroot M roots)
          (definition510CreationTrace_carrierBoundary (oneLayerReroot M roots) (trace.reroot roots))
          hd positive Lambda Gamma tau.1 initial secondIndex =
        paperWeight M (definition510CreationTrace_carrierBoundary M trace)
          hd positive Lambda Gamma tau.1 initial firstIndex := by
  let firstBoundary := definition510CreationTrace_carrierBoundary M trace
  let secondBoundary := definition510CreationTrace_carrierBoundary (oneLayerReroot M roots) (trace.reroot roots)
  filter_upwards [ae_paperWeight_eq_atRealization M firstBoundary hd positive Lambda Gamma tau.1 firstIndex,
    ae_paperWeight_eq_atRealization (oneLayerReroot M roots) secondBoundary hd positive Lambda Gamma tau.1 secondIndex]
    with initial firstRead secondRead
  by_cases existsTimes : Nonempty (PaperOverlapTimeRealization M firstBoundary hd positive Lambda Gamma tau.1 initial firstIndex)
  · obtain ⟨times⟩ := existsTimes
    rw [firstRead times, secondRead (times.rerootTrace base M trace roots hd positive Lambda Gamma tau.1 initial secondIndex)]
    exact paperWeightAtRealization_rerootTrace base M trace roots hd positive Lambda Gamma tau secondIndex times
  · have noSecond : ¬ Nonempty (PaperOverlapTimeRealization (oneLayerReroot M roots) secondBoundary
        hd positive Lambda Gamma tau.1 initial secondIndex) := by
      rintro ⟨times⟩
      exact existsTimes ⟨times.unrootTrace base M trace roots hd positive Lambda Gamma tau.1 initial firstIndex⟩
    have firstZero : paperWeight M firstBoundary hd positive Lambda Gamma tau.1 initial firstIndex = 0 :=
      dite_eq_right existsTimes
    have secondZero : paperWeight (oneLayerReroot M roots) secondBoundary
        hd positive Lambda Gamma tau.1 initial secondIndex = 0 := dite_eq_right noSecond
    exact secondZero.trans firstZero.symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
