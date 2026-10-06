module

public import Boltzmann.HardSphere.Definition514AssociatedAtomCarrierGluing
public import Boltzmann.HardSphere.Definition529AllowedPrimePairSupportLocality

/-!
# Actual Definition-5.14 ownership of the equation-(5.29) allowed-prime indices

The retained boundary already supplies an exact regular F-molecule with the
literal root set `[s]`. We expose that same molecule to the canonical
Definition-5.14 decomposition for an arbitrary previous-label set. The owner
of an original `AL'(F)` index is read from its actual first deleted segment;
the stored complete-component identity places the second segment, and both
entire reconstructed cluster supports, in the same canonical slot.

Physical supports below remain subsets of the original one-based carrier
`[N]`. They are not replaced by normalized coordinates on the retained
line-count carrier. The final equivalence partitions the ORIGINAL allowed-
prime indices, retaining their selected-forest and source-edge ancestry.
It does not identify an owner fiber with `AL'` for a new local forest or
construct any local equation-(5.29) boundary. No factorization of the full
truncated indicator, overlap-order factor, or equation (5.59) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

noncomputable section

private theorem exactClusterEdge_component_eq_segmentOwner
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (endpoint : Definition57ExactClusterEdge M) :
    definition57ExactComponentOfCluster M.molecule endpoint.1 =
      M.molecule.data.incidence.deletedClusterToMoleculeComponent
        (M.molecule.data.incidence.deletedClusterOfCSkeletonEdge
          endpoint.2.1) := by
  obtain ⟨edge, hmem, hcluster⟩ := endpoint.2.2
  change M.molecule.data.incidence.deletedClusterOfEdge edge = endpoint.1
    at hcluster
  have howner := M.molecule.data.incidence
    |>.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
      endpoint.2.1 hmem
  exact congrArg M.molecule.data.incidence.deletedClusterToMoleculeComponent
    (hcluster.symm.trans howner)

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)

/-- The already certified retained molecule, on exactly its stored root set.
Only the predicate wrapper changes; the complete molecule is unchanged. -/
def retainedExactFAtRoot :
    Definition57ExactFAtRoot ⟨Lambda, Gamma⟩ ell (Finset.Icc 1 s) :=
  ⟨realization.retained.molecule,
    (definition57ExactIsFRepresentativeAtRoot_Icc_iff
      ⟨Lambda, Gamma⟩ ell s realization.retained.molecule).mpr
        realization.retained_isF⟩

/-- The arbitrary-root wrapper retains the exact original molecule. -/
@[simp]
theorem retainedExactFAtRoot_molecule :
    realization.retainedExactFAtRoot.1 = realization.retained.molecule :=
  rfl

variable (Hprev : Finset ℕ)

/-- The canonical Definition-5.14 owner read from the actual first deleted
segment of an original allowed-prime index. -/
def allowedPrimeComponentPart
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F) :
    Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev) :=
  definition514AmbientSegmentPart realization.retainedExactFAtRoot Hprev
    (realization.allowedPrimePair index).first.2.1

/-- Both cluster owners of the actual allowed-prime pair lie in its one
canonical slot. The second inclusion uses the supplied boundary's exact
complete-component identity, not an independently chosen local forest. -/
theorem allowedPrime_clusterOwners_mem_component
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F) :
    definition57ExactComponentOfCluster realization.retained.molecule
        (realization.allowedPrimePair index).first.1 ∈
      definition514ActualComponentSet realization.retainedExactFAtRoot Hprev
        (realization.allowedPrimeComponentPart Hprev index) ∧
    definition57ExactComponentOfCluster realization.retained.molecule
        (realization.allowedPrimePair index).second.1 ∈
      definition514ActualComponentSet realization.retainedExactFAtRoot Hprev
        (realization.allowedPrimeComponentPart Hprev index) := by
  have hfirst := (definition514AmbientSegmentPart_eq_iff_retained
    realization.retainedExactFAtRoot Hprev
      (realization.allowedPrimeComponentPart Hprev index)
      (realization.allowedPrimePair index).first.2.1).mp rfl
  change realization.retained.molecule.data.incidence.deletedClusterToMoleculeComponent
    (realization.retained.molecule.data.incidence.deletedClusterOfCSkeletonEdge
      (realization.allowedPrimePair index).first.2.1) ∈
      definition514ActualComponentSet realization.retainedExactFAtRoot Hprev
        (realization.allowedPrimeComponentPart Hprev index) at hfirst
  rw [← exactClusterEdge_component_eq_segmentOwner realization.retained
    (realization.allowedPrimePair index).first] at hfirst
  refine ⟨hfirst, ?_⟩
  rw [← (realization.allowedPrimePair index).component_eq]
  exact hfirst

/-- Membership of the first cluster owner characterizes the same unique
canonical slot, independently of which endpoint was used to read it. -/
theorem allowedPrimeComponentPart_eq_iff
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F)
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    realization.allowedPrimeComponentPart Hprev index = part ↔
      definition57ExactComponentOfCluster realization.retained.molecule
          (realization.allowedPrimePair index).first.1 ∈
        definition514ActualComponentSet realization.retainedExactFAtRoot
          Hprev part := by
  constructor
  · intro hpart
    rw [← hpart]
    exact (realization.allowedPrime_clusterOwners_mem_component Hprev index).1
  · intro howner
    exact definition514ActualComponentSet_owner_unique
      realization.retainedExactFAtRoot Hprev
      (realization.allowedPrime_clusterOwners_mem_component Hprev index).1 howner

/-- The second actual deleted segment has exactly the same recovered tag. -/
theorem allowedPrime_secondSegmentPart_eq
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F) :
    definition514AmbientSegmentPart realization.retainedExactFAtRoot Hprev
        (realization.allowedPrimePair index).second.2.1 =
      realization.allowedPrimeComponentPart Hprev index := by
  apply (definition514AmbientSegmentPart_eq_iff_retained
    realization.retainedExactFAtRoot Hprev _ _).mpr
  change realization.retained.molecule.data.incidence.deletedClusterToMoleculeComponent
    (realization.retained.molecule.data.incidence.deletedClusterOfCSkeletonEdge
      (realization.allowedPrimePair index).second.2.1) ∈
      definition514ActualComponentSet realization.retainedExactFAtRoot Hprev
        (realization.allowedPrimeComponentPart Hprev index)
  rw [← exactClusterEdge_component_eq_segmentOwner realization.retained
    (realization.allowedPrimePair index).second]
  exact (realization.allowedPrime_clusterOwners_mem_component Hprev index).2

/-- A canonical component's actual inherited particle support on the
ORIGINAL physical carrier `[N]`, through the retained boundary's chart. -/
def retainedComponentParticleSubset
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    Definition51ParticleSubset N :=
  Finset.univ.image (fun line =>
    (realization.equation510Boundary.ambient.lineLabelEquiv
      (definition514ComponentLineEmbedding realization.retainedExactFAtRoot
        Hprev part line)).1)

/-- A reconstructed exact cluster is wholly supported on its actual
Definition-5.14 slot; this follows from the genuine cluster line equivalence
and canonical complete-component restriction. -/
theorem clusterParticleSet_subset_retainedComponent
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (cluster : Definition57ExactCluster realization.retained.molecule)
    (howner : definition57ExactComponentOfCluster
      realization.retained.molecule cluster ∈
        definition514ActualComponentSet realization.retainedExactFAtRoot
          Hprev part) :
    (realization.equation510Boundary.clusters.molecule cluster).particleSet ⊆
      realization.retainedComponentParticleSubset Hprev part := by
  intro label hlabel
  let reconstructed := realization.equation510Boundary.clusters.molecule cluster
  let reconstructedLine : reconstructed.data.incidence.Line :=
    reconstructed.lineLabelEquiv.symm ⟨label, hlabel⟩
  let moleculeLine : realization.retained.molecule.data.incidence.Line :=
    ((realization.equation510Boundary.clusters.realizes cluster).lineEquiv
      reconstructedLine).1
  have hcluster : definition57ExactClusterOfLine
      realization.retained.molecule moleculeLine = cluster :=
    ((realization.equation510Boundary.clusters.realizes cluster).lineEquiv
      reconstructedLine).2
  have hlineOwner : definition57ExactComponentOfLine
      realization.retained.molecule moleculeLine ∈
        definition514ActualComponentSet realization.retainedExactFAtRoot
          Hprev part := by
    rw [← definition57ExactComponentOfCluster_clusterOfLine,
      hcluster]
    exact howner
  have hsupport : moleculeLine ∈ definition514ComponentLineSupport
      realization.retainedExactFAtRoot Hprev part := by
    apply (definition514ComponentLine_mem_support_iff_retained
      realization.retainedExactFAtRoot Hprev part moleculeLine).mpr
    exact (realization.retained.molecule.data.mem_linesInMoleculeComponents_iff
      realization.retained.molecule.wellFormed.lineEndWellFormed _ _).mpr
        hlineOwner
  obtain ⟨localLine, hlocalLine⟩ := hsupport
  have hreconstructed :
      (reconstructed.particleLabel reconstructedLine).1 = label.1 := by
    change (reconstructed.lineLabelEquiv reconstructedLine).1.1 = label.1
    rw [show reconstructed.lineLabelEquiv reconstructedLine =
        (⟨label, hlabel⟩ : Definition51SubsetLabel reconstructed.particleSet) by
      exact reconstructed.lineLabelEquiv.apply_symm_apply _]
  have hambient :
      (realization.equation510Boundary.ambient.lineLabelEquiv
        moleculeLine).1.1 = label.1 := by
    calc
      _ = realization.retained.molecule.labels moleculeLine :=
        realization.equation510Boundary.ambient.label_eq moleculeLine
      _ = (reconstructed.particleLabel reconstructedLine).1 :=
        (realization.equation510Boundary.clusters.realizes cluster).label_eq
          reconstructedLine |>.symm
      _ = label.1 := hreconstructed
  apply Finset.mem_image.mpr
  refine ⟨localLine, Finset.mem_univ _, ?_⟩
  rw [hlocalLine]
  exact Subtype.ext hambient

/-- The union of the two original reconstructed cluster supports is
contained in the same actual physical component support. -/
theorem allowedPrime_pairSupport_subset_retainedComponent
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F) :
    (realization.equation510Boundary.clusters.molecule
        (realization.allowedPrimePair index).first.1).particleSet ∪
      (realization.equation510Boundary.clusters.molecule
        (realization.allowedPrimePair index).second.1).particleSet ⊆
      realization.retainedComponentParticleSubset Hprev
        (realization.allowedPrimeComponentPart Hprev index) := by
  exact Finset.union_subset
    (realization.clusterParticleSet_subset_retainedComponent Hprev _ _
      (realization.allowedPrime_clusterOwners_mem_component Hprev index).1)
    (realization.clusterParticleSet_subset_retainedComponent Hprev _ _
      (realization.allowedPrime_clusterOwners_mem_component Hprev index).2)

/-- The original allowed-prime factor depends only on its canonical
component's physical coordinates. This uses the proved pair-support
locality and adds no dynamical or factorwise compatibility assumption. -/
theorem retainedAllowedPrimeAmbientFactor_dependsOnly_component
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F) :
    Definition51FunctionDependsOnlyOn
      (realization.retainedComponentParticleSubset Hprev
        (realization.allowedPrimeComponentPart Hprev index))
      (realization.retainedAllowedPrimeAmbientFactor index) :=
  definition51FunctionDependsOnlyOn_mono
    (realization.allowedPrime_pairSupport_subset_retainedComponent Hprev index)
    (realization.retainedAllowedPrimeAmbientFactor index)
    (realization.retainedAllowedPrimeAmbientFactor_dependsOnly_pairSupport index)

/-- Exact partition of the ORIGINAL selected-forest allowed-prime carrier
by its actual canonical owners. No fiber is relabeled as a local `AL'`. -/
def allowedPrimeComponentFiberEquiv :
    (Σ part : Option
        (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
      {index : Definition510AllowedPrimeIndex
        base s_le_N Lambda two_le_Lambda F //
          realization.allowedPrimeComponentPart Hprev index = part}) ≃
      Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F :=
  Equiv.sigmaFiberEquiv (realization.allowedPrimeComponentPart Hprev)

/-- The partition decoder is literally the original allowed-prime index,
so all selected-forest membership and source-edge equations are preserved. -/
@[simp]
theorem allowedPrimeComponentFiberEquiv_apply
    (entry : Σ part : Option
        (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
      {index : Definition510AllowedPrimeIndex
        base s_le_N Lambda two_le_Lambda F //
          realization.allowedPrimeComponentPart Hprev index = part}) :
    realization.allowedPrimeComponentFiberEquiv Hprev entry = entry.2.1 :=
  rfl

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
