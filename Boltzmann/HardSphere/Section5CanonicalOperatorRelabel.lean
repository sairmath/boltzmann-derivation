module

public import Boltzmann.HardSphere.Section5CanonicalRelabelPaperWeight

/-!
# Actual raw geometric operators under ambient relabeling

The exact geometric-update covariance gives a bijection of all raw fibers.
The proved forward null-image law removes the weight exceptional set from
all target fibers at once. The output conull set precedes every density.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The physical configuration permutation with its literal pullback reader. -/
def particleRelabelEquiv {d N : ℕ} (sigma : Equiv.Perm (Definition46ParticleLabel N)) :
    Definition51FullConfiguration d N ≃ Definition51FullConfiguration d N where
  toFun initial label := initial (sigma label)
  invFun initial label := initial (sigma.symm label)
  left_inv initial := by funext label; exact congrArg initial (sigma.apply_symm_apply label)
  right_inv initial := by funext label; exact congrArg initial (sigma.symm_apply_apply label)

variable {N ell s : ℕ} (M : Definition57OneLayerMolecule ell) (sigma : Equiv.Perm ℕ)
  (admissible : Definition537AmbientNormalizationPermutation N s sigma)
  (deleted : AllODeletedCMolecule M.molecule.data)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

local notation "renamed" => canonicalRelabeledOneLayer M sigma

/-- On one output conull set before all densities, the genuine raw weighted
operators commute with ambient relabeling whenever their input weights do. -/
theorem ae_canonicalWeightedOperator_relabel
    (firstWeight secondWeight : Definition51FullConfiguration d N → ℝ)
    (weights : ∀ᵐ initial ∂volume,
      firstWeight (fun label => initial (admissible.toParticleLabelPerm label)) = secondWeight initial) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1)
            (fun initial => firstWeight initial * density initial)
            (fun label => output (admissible.toParticleLabelPerm label)) =
          phaseFiberSumReal (canonicalGeometricUpdate renamed deleted
            (canonicalRelabeled_labelBounds M sigma admissible bounds) hd positive tau tau.1)
            (fun initial => secondWeight initial * density (fun label => initial (admissible.toParticleLabelPerm label)))
            output := by
  let P := particleRelabelEquiv (d := d) admissible.toParticleLabelPerm
  let firstFlow := canonicalGeometricUpdate M deleted bounds hd positive tau tau.1
  let secondFlow := canonicalGeometricUpdate renamed deleted
    (canonicalRelabeled_labelBounds M sigma admissible bounds) hd positive tau tau.1
  have flows (initial) : firstFlow (P initial) = P (secondFlow initial) := by
    funext label
    exact (canonicalGeometricUpdate_relabel M sigma admissible bounds deleted hd positive tau tau.1 initial label).symm
  let bad := {initial | firstWeight (P initial) ≠ secondWeight initial}
  have null : volume bad = 0 := ae_iff.mp weights
  have imageNull := canonicalGeometricUpdate_null_image renamed deleted
    (canonicalRelabeled_labelBounds M sigma admissible bounds) hd positive tau tau.1 bad null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output avoids
  intro density
  have fibers (initial) : secondFlow initial = output ↔ firstFlow (P initial) = P output := by
    rw [flows]
    exact P.injective.eq_iff.symm
  let equivalence : {initial // secondFlow initial = output} ≃
      {initial // firstFlow initial = P output} := Equiv.subtypeEquiv P fibers
  have reindex := equivalence.tsum_eq (fun initial => firstWeight initial.1 * density initial.1)
  change (∑' initial : {initial // firstFlow initial = P output}, firstWeight initial.1 * density initial.1) = _
  rw [← reindex]
  apply tsum_congr
  intro initial
  have same : firstWeight (P initial.1) = secondWeight initial.1 := by
    by_contra different
    exact avoids ⟨initial.1, different, initial.2⟩
  exact congrArg (fun weight => weight * density (P initial.1)) same

/-- The unsigned operator with the molecule's complete actual paper weight
has the exact original input/output relabeling, without a covariance premise. -/
theorem ae_canonicalPaperOperator_relabel (Lambda Gamma : ℕ) (indexing : Definition57ExactPaperOAtomIndexing M) :
    let firstBoundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
    let secondBoundary := definition57ExactCanonicalCarrierBoundary_of_labels renamed deleted
      (canonicalRelabeled_labelBounds M sigma admissible bounds) (canonicalRelabeledOneLayer M sigma).molecule.labels.injective
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1)
            (fun initial => paperWeight M firstBoundary hd positive Lambda Gamma tau.1 initial indexing * density initial)
            (fun label => output (admissible.toParticleLabelPerm label)) =
          phaseFiberSumReal (canonicalGeometricUpdate renamed deleted
            (canonicalRelabeled_labelBounds M sigma admissible bounds) hd positive tau tau.1)
            (fun initial => paperWeight renamed secondBoundary hd positive Lambda Gamma tau.1 initial (canonicalRelabeledIndex M sigma indexing) *
              density (fun label => initial (admissible.toParticleLabelPerm label))) output := by
  exact ae_canonicalWeightedOperator_relabel M sigma admissible deleted bounds hd positive tau _ _
    (ae_canonicalRelabeled_paperWeight_eq M sigma admissible deleted bounds hd positive Lambda Gamma indexing tau.1)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
