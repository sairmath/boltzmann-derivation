module

public import Boltzmann.HardSphere.Section5MarkedActualTerminal
public import Boltzmann.HardSphere.Section5MarkedActualOrderedContacts
public import Boltzmann.HardSphere.Section5CanonicalUpdatePhysical
public import Boltzmann.HardSphere.Definition514LabeledAssociatedTransportFactorization

/-!
# Complete actual marked weights on the original raw operator

Combine the proved PAPER, O-sign and original AL-prime products without
discarding any factor. The genuine physical update and both null-image
laws transport the identity to every original raw fiber, on one output
conull set before all densities. This is the actual regular retained term
needed by the original error recurrence; it does not restrict the broad
error carrier or assert the separate local-operator composition.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) Hprev)

/-- The original regular retained molecule with its actual paper root markers. -/
abbrev markedActualRootedOneLayer := definition514ExactFAtRootOneLayerMolecule (retained split small)

private def rootedIso : PhysicalLabeledMoleculeIso
    (retainedCanonicalOneLayer split).molecule (markedActualRootedOneLayer split small).molecule :=
  (canonicalSourceSplit split).realization.retainedPhysicalIsoRetainedWithExternalRoots
    (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots _ roots)

/-- Its complete deletion is transported from the original retained deletion. -/
def markedActualRootedDeletion : AllODeletedCMolecule (markedActualRootedOneLayer split small).molecule.data :=
  let moved := AllODeletion.transportSourceIso (rootedIso split small roots).symm.dataIso
    (retainedCanonicalDeletion split).deletion
  ⟨moved.transportedTarget, moved.transported⟩

include roots in
/-- The retained root presentation keeps the same original physical labels. -/
theorem markedActualRootedBounds (line : (markedActualRootedOneLayer split small).molecule.data.incidence.Line) :
    (markedActualRootedOneLayer split small).molecule.labels line ∈ Finset.Icc 1 N := by
  rw [← (rootedIso split small roots).symm.label_map line]
  exact retainedCanonical_labelBounds split _

private abbrev wholeBoundary := definition57ExactCanonicalCarrierBoundary_of_labels
  (markedActualRootedOneLayer split small) (markedActualRootedDeletion split small roots)
  (markedActualRootedBounds split small roots) (markedActualRootedOneLayer split small).molecule.labels.injective

private abbrev wholeIndex := definition57ExactPaperOAtomIndexing_of_forest
  (markedActualRootedOneLayer split small) (retained split small).2.1.2.2.2.2.2

include roots in
/-- Literal physical bounds for every original marked component, including the residual. -/
theorem markedActualComponentBounds (part : Part split small Hprev)
    (line : (definition514ActualComponentOneLayerMolecule (retained split small) Hprev part).molecule.data.incidence.Line) :
    (definition514ActualComponentOneLayerMolecule (retained split small) Hprev part).molecule.labels line ∈ Finset.Icc 1 N := by
  cases part with
  | none =>
    exact restrictedActual_labelBounds (markedActualRootedOneLayer split small)
      (definition514ActualComponentSet (retained split small) Hprev none)
      (markedActualRootedBounds split small roots) line
  | some root =>
    exact restrictedActual_labelBounds (markedActualRootedOneLayer split small)
      (definition514ActualComponentSet (retained split small) Hprev (some root))
      (markedActualRootedBounds split small roots) line

private abbrev componentBoundary (part : Part split small Hprev) :=
  definition57ExactCanonicalCarrierBoundary_of_labels
    (definition514ActualComponentOneLayerMolecule (retained split small) Hprev part)
    (markedActualDeletion split small Hprev roots part) (markedActualComponentBounds split small Hprev roots part)
    (definition514ActualComponentOneLayerMolecule (retained split small) Hprev part).molecule.labels.injective

private abbrev componentIndex (part : Part split small Hprev) :=
  definition57ExactPaperOAtomIndexing_of_forest
    (definition514ActualComponentOneLayerMolecule (retained split small) Hprev part)
    ((definition514ActualComponentRestriction (retained split small) Hprev part).deletedClusterGraph_isForest_of_source
      (retained split small).2.1.2.2.2.2.2)

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private def componentPaperWeight (part : Part split small Hprev)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  paperWeight (definition514ActualComponentOneLayerMolecule (retained split small) Hprev part)
    (componentBoundary split small Hprev roots part) hd positive parameters.Lambda parameters.Gamma tau.1
    initial (componentIndex split small Hprev part)

/-- Each actual marked slot carries its own sign, full PAPER and recomputed AL-prime. -/
def markedActualComponentSignedWeight (part : Part split small Hprev)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  overlapAtomSign (definition514ActualComponentOneLayerMolecule (retained split small) Hprev part).molecule.data *
    componentPaperWeight split small Hprev roots hd positive tau part initial *
    markedActualAllowedMultiplier (canonicalSourceSplit split) small Hprev hd positive tau.1 initial part

private theorem ae_rootedPaper_product :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paperWeight (markedActualRootedOneLayer split small) (wholeBoundary split small roots)
          hd positive parameters.Lambda parameters.Gamma tau.1 initial (wholeIndex split small) =
        ∏ part : Part split small Hprev,
          componentPaperWeight split small Hprev roots hd positive tau part initial :=
  ae_markedActualPaperWeight_eq_componentProduct (retained split small) Hprev
    (markedActualRootedDeletion split small roots) (markedActualRootedBounds split small roots)
    (markedActualDeletion split small Hprev roots) hd positive tau.1 (wholeIndex split small)

private theorem ae_retainedPaper_product :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paperWeight (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
          hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex split) =
        ∏ part : Part split small Hprev,
          componentPaperWeight split small Hprev roots hd positive tau part initial := by
  have presentation := ae_canonicalPhysical_paperWeight_eq hd positive parameters.Lambda parameters.Gamma tau.1
    (retainedCanonicalDeletion split) (markedActualRootedDeletion split small roots)
    (retainedCanonical_labelBounds split) (markedActualRootedBounds split small roots)
    (rootedIso split small roots) (retainedCanonicalIndex split) (wholeIndex split small)
  have parts := ae_rootedPaper_product split small Hprev roots hd positive tau
  filter_upwards [presentation, parts] with initial presented partitioned
  exact presented.trans partitioned

include roots in
private theorem retainedSign_product :
    overlapAtomSign (retainedCanonicalOneLayer split).molecule.data =
      ∏ part : Part split small Hprev,
        overlapAtomSign (definition514ActualComponentOneLayerMolecule (retained split small) Hprev part).molecule.data := by
  have signs := definition514_overlapAtomSign_eq_componentParts_prod (retained split small) Hprev
  have signRead := overlapAtomSign_eq_of_moleculeDataIso (rootedIso split small roots).dataIso
  exact signRead.symm.trans signs

private theorem markedAllowed_product (initial : Definition51FullConfiguration d N) :
    (∏ part : Part split small Hprev,
      markedActualAllowedMultiplier (canonicalSourceSplit split) small Hprev hd positive tau.1 initial part) =
    ∏ overlap ∈ definition510PenroseAllowedPrime (retainedBaseOriginal split) s_le_N
      parameters.Lambda split.two_le_Lambda split.source.2.1,
      possibleOverlapNoninteractionFactor (retainedBaseOriginal split) hd positive
        parameters.Lambda parameters.Gamma tau.1 overlap initial := by
  have original := prod_markedActualAllowedMultiplier_eq_original
    (canonicalSourceSplit split) small Hprev hd positive tau.1 initial
  refine Eq.trans ?_ original
  apply Finset.prod_congr
  · ext part
    simp only [Finset.mem_univ]
  · intro part _
    rfl

/-- The complete original signed retained multiplier is the product of
the actual marked multipliers, with no missing residual or AL-prime factor. -/
theorem ae_retainedSignedWeight_eq_markedProduct :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      retainedCanonicalSignedWeight hd positive tau split initial =
        ∏ part : Part split small Hprev,
          markedActualComponentSignedWeight split small Hprev roots hd positive tau part initial := by
  filter_upwards [ae_retainedPaper_product split small Hprev roots hd positive tau] with initial papers
  have combined := congrArg₂ (fun (a b : ℝ) => a * b)
    (congrArg₂ (fun (a b : ℝ) => a * b) (retainedSign_product split small Hprev roots) papers)
    (markedAllowed_product split small Hprev hd positive tau initial).symm
  change retainedCanonicalSignedWeight hd positive tau split initial = _ at combined
  refine combined.trans ?_
  simp only [markedActualComponentSignedWeight, Finset.prod_mul_distrib]

/-- The original retained raw operator uses the same actual marked complete
product on its rooted geometric update, on one output set for all densities. -/
theorem ae_sourceRetainedOperator_eq_markedWeightedUpdate :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal (sourceRetainedGeometricFlow hd positive tau split.source tau.1)
          (fun initial => sourceRetainedOrderedFactor hd positive tau split initial * density initial) output =
        phaseFiberSumReal (canonicalGeometricUpdate (markedActualRootedOneLayer split small)
          (markedActualRootedDeletion split small roots) (markedActualRootedBounds split small roots) hd positive tau tau.1)
          (fun initial => (∏ part : Part split small Hprev,
            markedActualComponentSignedWeight split small Hprev roots hd positive tau part initial) * density initial) output := by
  have compared := ae_canonicalWeightedOperator_physical
    (retainedCanonicalDeletion split) (markedActualRootedDeletion split small roots)
    (retainedCanonical_labelBounds split) (markedActualRootedBounds split small roots)
    (rootedIso split small roots) hd positive tau (retainedCanonicalSignedWeight hd positive tau split)
    (fun initial => ∏ part : Part split small Hprev,
      markedActualComponentSignedWeight split small Hprev roots hd positive tau part initial)
    (ae_retainedSignedWeight_eq_markedProduct split small Hprev roots hd positive tau)
  filter_upwards [ae_sourceRetainedOperator_eq_canonical hd positive tau split, compared]
    with output original marked
  intro density
  exact (original density).trans (marked density)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
