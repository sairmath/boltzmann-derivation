module

public import Boltzmann.HardSphere.Section5CanonicalOperatorRelabel
public import Boltzmann.HardSphere.Section5TopologicalAllowedRelabel
public import Boltzmann.HardSphere.Section5RetainedActualPenroseOperator

/-!
# The complete actual retained Penrose operator under nonroot relabeling

The original retained geometric update and complete paper weight are
relabelled on their own physical particle subset. Every original AL-prime
factor is recomputed on the relabelled full base and its actual selected
forest. No weight, factor or raw-fiber covariance is supplied as a premise.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (sigma : Equiv.Perm ℕ) (admissible : Definition537AmbientNormalizationPermutation N s sigma)
  (preserving : Definition510RootedComponentLabelOrderPreserving
    (sigma := sigma) (retainedBaseOriginal split) s_le_N split.source.2.1.1)

/-- The complete own retained weight after the original admissible action,
with independently recomputed original AL-prime and unchanged O parity. -/
def relabeledRetainedPenroseWeight (initial : Definition51FullConfiguration d N) : ℝ :=
  let M := retainedCanonicalOneLayer split
  let renamed := canonicalRelabeledOneLayer M sigma
  overlapAtomSign renamed.molecule.data *
    paperWeight renamed
      (canonicalRelabeledBoundary M sigma admissible (retainedCanonicalDeletion split)
        (retainedCanonical_labelBounds split))
      hd positive parameters.Lambda parameters.Gamma tau.1 initial
      (canonicalRelabeledIndex M sigma (retainedCanonicalIndex split)) *
    ∏ overlap ∈ definition510PenroseAllowedPrime
      (definition537RelabelFullOneLayerCMolecule admissible (retainedBaseOriginal split)) s_le_N
      parameters.Lambda split.two_le_Lambda
      (definition510RelabelRegularSelectionForest (retainedBaseOriginal split) s_le_N admissible
        split.two_le_Lambda split.source.2.1 small preserving),
      possibleOverlapNoninteractionFactor
        (definition537RelabelFullOneLayerCMolecule admissible (retainedBaseOriginal split))
        hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial

/-- All three paper factors, O parity and the full original AL-prime product
are covariant on one original physical-input conull set. -/
theorem ae_retainedActualPenroseWeight_relabel :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      retainedActualPenroseWeight hd positive tau split small
          (fun label => initial (admissible.toParticleLabelPerm label)) =
        relabeledRetainedPenroseWeight hd positive tau split small sigma admissible preserving initial := by
  filter_upwards [ae_canonicalRelabeled_paperWeight_eq (retainedCanonicalOneLayer split) sigma admissible
    (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive
    parameters.Lambda parameters.Gamma (retainedCanonicalIndex split) tau.1,
    ae_allowedPrimeNoninteractionProduct_relabel_regular hd positive parameters.Lambda parameters.Gamma split.two_le_Lambda]
    with initial paper allowed
  rw [retainedActualPenroseWeight_eq_canonical]
  unfold retainedCanonicalSignedWeight relabeledRetainedPenroseWeight
  rw [paper, allowed s ell s_le_N sigma admissible (retainedBaseOriginal split) split.source.2.1 small preserving tau.1]
  rfl

/-- One physical-output conull set before every signed density gives the
complete actual retained Penrose operator's original nonroot covariance. -/
theorem ae_retainedActualPenroseOperator_relabel :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        retainedActualPenroseOperator hd positive tau split small density
            (fun label => output (admissible.toParticleLabelPerm label)) =
          phaseFiberSumReal
            (canonicalGeometricUpdate (canonicalRelabeledOneLayer (retainedCanonicalOneLayer split) sigma)
              (retainedCanonicalDeletion split)
              (canonicalRelabeled_labelBounds (retainedCanonicalOneLayer split) sigma admissible
                (retainedCanonical_labelBounds split)) hd positive tau tau.1)
            (fun initial => relabeledRetainedPenroseWeight hd positive tau split small sigma admissible preserving initial *
              density (fun label => initial (admissible.toParticleLabelPerm label))) output :=
  ae_canonicalWeightedOperator_relabel (retainedCanonicalOneLayer split) sigma admissible
    (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive tau
    (retainedActualPenroseWeight hd positive tau split small)
    (relabeledRetainedPenroseWeight hd positive tau split small sigma admissible preserving)
    (ae_retainedActualPenroseWeight_relabel hd positive tau split small sigma admissible preserving)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
