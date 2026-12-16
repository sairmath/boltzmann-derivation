module

public import Boltzmann.HardSphere.Section5CanonicalClusterProductReduction
public import Boltzmann.HardSphere.ExactPenroseEquation510TotalPaperIndicator

/-!
# The literal total paper support produces the original mixed reduction

The existing total paper multiplier supplies its actual cluster witnesses
and its selected original O-time realization and order. On the previously
proved single physical-input AE set these produce a complete reduction of
the SAME actual cluster product to the ORIGINAL mixed molecule. No certified
full-union trajectory, flow equality or support comparison is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- Nonzero literal PAPER weight supplies every actual cluster reduction
and an original paper-time realization satisfying its literal order factor. -/
theorem definition57ExactTotalPaperIndicatorProduct_support
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (initial : Definition51FullConfiguration d N)
    (indexing : Definition57ExactPaperOAtomIndexing M)
    (supported : definition57ExactTotalPaperIndicatorProduct
      truncated M boundary initial indexing ≠ 0) :
    ∃ times : Definition57ExactPaperOverlapTimeRealization truncated M boundary initial indexing,
      (∀ cluster : Definition57ExactCluster M.molecule,
        Definition53TruncatedMoleculeEvent truncated (boundary.clusters.molecule cluster) initial) ∧
      Definition57ExactPaperOverlapOrderEvent times := by
  by_cases realized : Nonempty (Definition57ExactPaperOverlapTimeRealization
      truncated M boundary initial indexing)
  · let times := Classical.choice realized
    have productNonzero : definition57ExactPaperIndicatorProductAtRealization
        truncated M boundary times ≠ 0 := by
      simpa only [definition57ExactTotalPaperIndicatorProduct, dite_eq_left realized] using supported
    refine ⟨times, ?_, ?_⟩
    · intro cluster
      by_contra absent
      have factorZero : (∏ current : Definition57ExactCluster M.molecule,
          definition53TruncatedMoleculeIndicator truncated
            (boundary.clusters.molecule current) initial) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ cluster)
        exact (definition53TruncatedMoleculeIndicator_eq_zero_iff
          truncated (boundary.clusters.molecule cluster) initial).2 absent
      exact productNonzero (by
        simp only [definition57ExactPaperIndicatorProductAtRealization, factorZero, zero_mul])
    · by_contra absent
      have factorZero := (definition57PropositionIndicator_eq_zero_iff _).2 absent
      exact productNonzero (by
        simp only [definition57ExactPaperIndicatorProductAtRealization, factorZero, mul_zero])
  · exact False.elim (supported (by
      simp only [definition57ExactTotalPaperIndicatorProduct, dite_eq_right realized]))

/-- On one original physical-input AE set, the EXISTING literal total
paper multiplier implies an actual original mixed reduction of the SAME
cluster-product trajectory, with every original particle label retained. -/
theorem ae_definition57CanonicalPaperSupport_associatedReduction
    {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (globalDeletion : AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ line : M.molecule.data.incidence.Line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (hd : 2 ≤ d) (hepsilon : 0 < epsilon) (htau : 0 < tau) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
      M globalDeletion labelBounds labelInjective
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ indexing : Definition57ExactPaperOAtomIndexing M,
        definition57ExactTotalPaperIndicatorProduct truncated M boundary initial indexing ≠ 0 →
        ∃ reduction : AssociatedTopologicalReduction M.molecule.data epsilon
            (definition57PhysicalClusterProductTrajectory M boundary truncated initial) tau,
          ∀ edge : M.molecule.data.incidence.Edge,
            (reduction.segmentPieceEquiv (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.particle =
              Identity.equivFin (M.molecule.data.incidence.lineOfEdge edge) := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
    M globalDeletion labelBounds labelInjective
  filter_upwards [ae_definition57CanonicalClusterProduct_associatedReduction
    M globalDeletion labelBounds labelInjective truncated hd hepsilon htau] with initial reduced
  intro indexing supported
  obtain ⟨times, clusters, order⟩ := definition57ExactTotalPaperIndicatorProduct_support
    truncated M boundary initial indexing supported
  let witnesses := fun cluster => Classical.choice (clusters cluster)
  obtain ⟨reduction, particles, _, _⟩ := reduced witnesses indexing times order
  exact ⟨reduction, particles⟩

end
end Boltzmann.HardSphere
