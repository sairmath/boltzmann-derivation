import Boltzmann.HardSphere.Definition529ActualComponentClusterEvent
import Boltzmann.HardSphere.Definition514AssociatedAtomCarrierGluing

/-!
# Actual component-cluster partition and cluster-factor product

The dependent union of the actual residual and single-root deleted-cluster
carriers is equivalent to the ORIGINAL retained deleted-cluster carrier.
The map is exactly the proved component-restriction cluster decoder.
Injectivity uses unique complete-component ownership, and surjectivity uses
the exhaustive original component partition. No cluster is counted twice
and no cluster is removed, including clusters containing atom-free lines.

The complete original cluster-indicator product is therefore the product
of the ACTUAL local reconstructed-cluster indicators, evaluated under the
SAME truncated dynamics at the SAME ambient initial configuration.
Factorwise event equality is proved before the product is reindexed.

This addresses only the cluster factor of (5.10). Joined pair interactions,
the certified order factor, independent local prescribed flows and the
operator factorization (5.14)/(5.59) are not asserted here.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped BigOperators

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)

/-- The exact dependent union of actual component clusters is the original
retained cluster carrier, via the existing literal cluster decoders. -/
def retainedActualComponentClusterFamilyEquiv :
    (Σ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
      Definition57ExactCluster (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part).molecule) ≃
      Definition57ExactCluster realization.retained.molecule :=
  Equiv.ofBijective
    (fun entry => (realization.retainedActualComponentClusterEquiv
      Hprev entry.1 entry.2).1)
    ⟨by
      rintro ⟨first, firstCluster⟩ ⟨second, secondCluster⟩ heq
      change (realization.retainedActualComponentClusterEquiv Hprev first firstCluster).1 =
        (realization.retainedActualComponentClusterEquiv Hprev second secondCluster).1 at heq
      have hpart : first = second :=
        definition514ActualComponentSet_owner_unique realization.retainedExactFAtRoot Hprev
          (realization.retainedActualComponentClusterEquiv Hprev first firstCluster).2
          (by
            rw [heq]
            exact (realization.retainedActualComponentClusterEquiv
              Hprev second secondCluster).2)
      subst second
      have hcluster := (realization.retainedActualComponentClusterEquiv Hprev first).injective
        (Subtype.ext heq)
      cases hcluster
      rfl,
    by
      intro cluster
      obtain ⟨part, howner⟩ :=
        definition514ActualComponentSet_owner_exists realization.retainedExactFAtRoot Hprev
          (definition57ExactComponentOfCluster realization.retained.molecule cluster)
      refine ⟨⟨part, (realization.retainedActualComponentClusterEquiv Hprev part).symm
        ⟨cluster, howner⟩⟩, ?_⟩
      exact congrArg Subtype.val
        ((realization.retainedActualComponentClusterEquiv Hprev part).apply_symm_apply
          ⟨cluster, howner⟩)⟩

/-- The family equivalence is exactly the pre-existing component cluster
decoder, not an arbitrary enumeration or a cardinality identification. -/
@[simp]
theorem retainedActualComponentClusterFamilyEquiv_apply
    (entry : Σ part : Option
        (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
      Definition57ExactCluster (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part).molecule) :
    realization.retainedActualComponentClusterFamilyEquiv Hprev entry =
      (realization.retainedActualComponentClusterEquiv Hprev entry.1 entry.2).1 :=
  rfl

/-- Exact finite-product reindexing over the actual cluster partition,
retaining each original factor and including an empty residual carrier. -/
theorem retainedActualComponentClusterFamily_product
    (factor : Definition57ExactCluster realization.retained.molecule → ℝ) :
    (∏ cluster, factor cluster) =
      ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        ∏ cluster : Definition57ExactCluster (definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part).molecule,
          factor (realization.retainedActualComponentClusterEquiv Hprev part cluster).1 := by
  have hproduct := (realization.retainedActualComponentClusterFamilyEquiv Hprev).prod_comp factor
  rw [Fintype.prod_sigma] at hproduct
  simpa only [retainedActualComponentClusterFamilyEquiv_apply] using hproduct.symm

/-- The entire original cluster-indicator factor of (5.10) is the product
of the actual local reconstructed-cluster indicators. Both sides use the
same supplied truncated dynamics and the same full initial configuration. -/
theorem retainedActualComponentClusterIndicator_product
    (z0 : Definition51FullConfiguration d N) :
    (∏ cluster : Definition57ExactCluster realization.retained.molecule,
      definition53TruncatedMoleculeIndicator realization.truncated
        (realization.equation510Boundary.clusters.molecule cluster) z0) =
      ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        ∏ cluster : Definition57ExactCluster (definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part).molecule,
          definition53TruncatedMoleculeIndicator realization.truncated
            ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
              cluster) z0 := by
  rw [realization.retainedActualComponentClusterFamily_product Hprev]
  apply Finset.prod_congr rfl
  intro part _
  apply Finset.prod_congr rfl
  intro cluster _
  exact (realization.retainedActualComponentCluster_truncatedMoleculeIndicator_eq
    Hprev part cluster z0).symm

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
